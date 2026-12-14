//! Silent-no-op checks on emitted ensures clauses.

use super::*;

/// Body call of a `__vcheck_assume_*` wrapper, to catch ensures that compare against that same call.
pub fn extract_wrapper_body_call(target: &ContractTarget) -> Option<TokenStream2> {
    let block = match target {
        ContractTarget::FreeFn { item_fn, .. } => &item_fn.block,
        ContractTarget::Method { method, .. } => &method.block,
    };
    let stmts = &block.stmts;
    if stmts.len() != 1 {
        return None;
    }
    let expr = match &stmts[0] {
        verus_syn::Stmt::Expr(e, _) => e,
        _ => return None,
    };
    let mut cur = expr;
    while let Expr::Paren(p) = cur {
        cur = p.expr.as_ref();
    }
    // skip `.clone()`/`.cloned()` tails the synthesizer adds for owned returns
    while let Expr::MethodCall(mc) = cur {
        cur = mc.receiver.as_ref();
        while let Expr::Paren(p) = cur {
            cur = p.expr.as_ref();
        }
    }
    if matches!(cur, Expr::Call(_)) {
        Some(quote! { #cur })
    } else {
        None
    }
}

pub fn audit_rewritten_ensures(
    src_expr: &Expr,
    rewritten: &TokenStream2,
    wrapper_body_call: Option<&TokenStream2>,
) -> Result<(), Error> {
    let s = rewritten.to_string();
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return Err(Error::new_spanned(
            src_expr,
            "verus_spec_check: this ensures clause lowered to an empty assertion. \
             The harness would compile and run, but no runtime check would fire. \
             This is the fingerprint of a silent-no-op bug in the engine; \
             please report it (with the source of the surrounding contract).",
        ));
    }
    if trimmed == "true" || trimmed == "false" {
        return Err(Error::new_spanned(
            src_expr,
            format!(
                "verus_spec_check: this ensures clause lowered to the bare boolean \
                 literal `{trimmed}`. The harness would always {} regardless of \
                 the sampled inputs, so the runtime check is vacuous. If the \
                 contract was meant to be unconditional, write it differently \
                 (e.g. by referencing the return value); otherwise this is \
                 a silent-no-op bug in the engine.",
                if trimmed == "true" { "pass" } else { "fail" }
            ),
        ));
    }

    if let Ok(parsed) = verus_syn::parse2::<Expr>(rewritten.clone()) {
        if let Some((lhs, rhs, op)) = top_level_eq_or_ne(&parsed) {
            let l_tokens = normalize_for_tautology_check(lhs);
            let r_tokens = normalize_for_tautology_check(rhs);
            let l = l_tokens.to_string();
            let r = r_tokens.to_string();
            if l == r {
                return Err(Error::new_spanned(
                    src_expr,
                    format!(
                        "verus_spec_check: this ensures clause lowered to a tautological \
                         `{op}` whose left and right sides are syntactically \
                         identical (`{l}`). The runtime check would {} for every \
                         sampled input, so the test isn't actually checking the \
                         spec against the implementation. This usually means a \
                         spec call (e.g. `u8_specs::wrapping_add(x, y)`) was \
                         lowered to the same intrinsic that the wrapper body \
                         calls. Inline the spec body directly instead.",
                        if op == "==" {
                            "always pass"
                        } else {
                            "always fail"
                        }
                    ),
                ));
            }
            // `__vcheck_ret` is bound to the wrapper body, so comparing to it is vacuous
            if let Some(body_call) = wrapper_body_call {
                let body_s = body_call.to_string();
                let is_vcheck_ret = l == "__vcheck_ret" || r == "__vcheck_ret";
                let other = if l == "__vcheck_ret" { &r } else { &l };
                if is_vcheck_ret && other == &body_s {
                    return Err(Error::new_spanned(
                        src_expr,
                        format!(
                            "verus_spec_check: this ensures clause lowered to \
                             `__vcheck_ret {op} {other}`, where the right-hand \
                             side is syntactically identical to the body of \
                             the synthesized wrapper that produces \
                             `__vcheck_ret`. The runtime check would {} for \
                             every sampled input. This is the wrapper-tautology \
                             shape that hid the `wrapping_<add|sub|mul>` \
                             family of VCHECKs for a long time. Inline the \
                             spec body in the engine rather \
                             than redirecting to the same intrinsic the \
                             wrapper calls.",
                            if op == "==" {
                                "always pass"
                            } else {
                                "always fail"
                            }
                        ),
                    ));
                }
            }
        }
    }

    Ok(())
}

pub fn top_level_eq_or_ne(e: &Expr) -> Option<(&Expr, &Expr, &'static str)> {
    let mut cur = e;
    while let Expr::Paren(p) = cur {
        cur = p.expr.as_ref();
    }
    if let Expr::Binary(b) = cur {
        let op = match &b.op {
            verus_syn::BinOp::Eq(_) => "==",
            verus_syn::BinOp::Ne(_) => "!=",
            _ => return None,
        };
        return Some((b.left.as_ref(), b.right.as_ref(), op));
    }
    None
}

pub fn normalize_for_tautology_check(e: &Expr) -> TokenStream2 {
    let mut cur = e;
    while let Expr::Paren(p) = cur {
        cur = p.expr.as_ref();
    }
    quote! { #cur }
}
