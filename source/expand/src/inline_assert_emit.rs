use super::*;

/// Inline-assert harnesses: path-form via a panicking checker fn, forall-form standalone.
pub fn emit_inline_assert_block(classified: &Classified) -> Result<TokenStream2, Error> {
    if classified.inline_assert_targets.is_empty() {
        return Ok(quote! {});
    }

    let mut checker_fns: Vec<TokenStream2> = Vec::new();
    let mut harnesses: Vec<TokenStream2> = Vec::new();

    for ctx in &classified.inline_assert_targets {
        match &ctx.target.kind {
            crate::vcheck_assert::InlineAssertKind::Path { .. } => {
                // No enclosing target means the fn isn't `#[vcheck]`-able.
                let enclosing = match &ctx.enclosing {
                    Some(e) => e,
                    None => {
                        return Err(Error::new(
                            proc_macro2::Span::call_site(),
                            format!(
                                "verus_spec_check: `#[vcheck]` on inline assert at {}:{} \
                                 requires the enclosing fn `{}` to be `#[vcheck]`-able. \
                                 Add `#[vcheck]` to the fn (and ensure its params are \
                                 sample-able) so the harness can drive it.",
                                ctx.target.enclosing_fn_label,
                                ctx.target.line,
                                ctx.target.enclosing_fn_label,
                            ),
                        ));
                    }
                };

                let (checker_fn_ident, test_fn_ident, checker_ts) =
                    emit_inline_assert_checker_fn(enclosing, &ctx.target)?;
                checker_fns.push(checker_ts);

                let mut counter = 0u64;
                let harness = emit_harness_with_flavor(
                    enclosing,
                    &classified.spec_fn_names,
                    &classified.user_type_names,
                    &classified.when_used_as_spec_redirect,
                    &mut counter,
                    HarnessFlavor::InlineAssertChecker {
                        checker_fn: checker_fn_ident,
                        test_name: test_fn_ident,
                    },
                )?;
                harnesses.push(harness.harness_tokens);
            }
            crate::vcheck_assert::InlineAssertKind::Forall { .. } => {
                let harness = emit_inline_assert_forall_harness(
                    &ctx.target,
                    &classified.spec_fn_names,
                    &classified.user_type_names,
                )?;
                harnesses.push(harness);
            }
        }
    }

    Ok(quote! {
        #(#checker_fns)*
        #(#harnesses)*
    })
}

/// Enclosing fn body with only the targeted assert made panicking; other asserts erase to no-ops.
pub fn emit_inline_assert_checker_fn(
    enclosing: &ContractTarget,
    target: &crate::vcheck_assert::InlineAssertTarget,
) -> Result<(Ident, Ident, TokenStream2), Error> {
    let line = target.line;
    let idx = target.assert_idx;
    let encfn_label = sanitize_label(&target.enclosing_fn_label);

    let checker_fn_ident: Ident = format_ident!("__vcheck_assert_{}_{}", idx, encfn_label);
    let test_fn_ident: Ident = format_ident!("__vcheck_assert_{}_at_line{}", encfn_label, line);

    let panic_msg = format!(
        "verus_spec_check: inline assert at {}:{} (#[vcheck] marker {}) failed",
        target.enclosing_fn_label, line, idx
    );

    let mut body = match enclosing {
        ContractTarget::FreeFn { item_fn, .. } => (*item_fn.block).clone(),
        ContractTarget::Method { method, .. } => method.block.clone(),
    };

    // Match by line: the cloned body may or may not still carry `#[vcheck]`.
    let applied = crate::vcheck_assert::rewrite_path_assert_at_line(&mut body, line, idx, &panic_msg);
    if !applied {
        return Err(Error::new(
            proc_macro2::Span::call_site(),
            format!(
                "verus_spec_check: internal: failed to rewrite inline assert at {}:{} \
                 (idx={}). Likely a discovery/rewrite ordering mismatch.",
                target.enclosing_fn_label, line, idx
            ),
        ));
    }

    let fn_ts = match enclosing {
        ContractTarget::FreeFn { item_fn, .. } => {
            emit_mutant_fn_freefn(item_fn, &checker_fn_ident, &body)
        }
        ContractTarget::Method {
            self_ty, method, ..
        } => emit_mutant_fn_method(self_ty, method, &checker_fn_ident, &body),
    };

    Ok((checker_fn_ident, test_fn_ident, fn_ts))
}

pub fn sanitize_label(s: &str) -> String {
    s.replace("::", "_")
}

/// Standalone proptest `#[test]` for `assert forall |x: T| P(x) [implies Q(x)]`.
pub fn emit_inline_assert_forall_harness(
    target: &crate::vcheck_assert::InlineAssertTarget,
    _spec_fn_names: &HashSet<String>,
    user_type_names: &HashSet<String>,
) -> Result<TokenStream2, Error> {
    let (binders, predicate, implies) = match &target.kind {
        crate::vcheck_assert::InlineAssertKind::Forall {
            binders,
            predicate,
            implies,
        } => (binders, predicate, implies),
        _ => unreachable!(),
    };

    let line = target.line;
    let encfn_label = sanitize_label(&target.enclosing_fn_label);
    let test_fn_ident: Ident = format_ident!("__vcheck_assert_forall_{}_at_line{}", encfn_label, line);

    let mut strategy_exprs: Vec<TokenStream2> = Vec::new();
    let mut binder_idents: Vec<Ident> = Vec::new();
    let mut binder_types: Vec<TokenStream2> = Vec::new();
    for (ident, ty) in binders {
        let _shape = classify_param_type(ty, user_type_names).map_err(|e| {
            Error::new_spanned(
                ty,
                format!(
                    "verus_spec_check: `#[vcheck] assert forall` binder `{}: {}` has an \
                     unsupported type. {}",
                    ident,
                    quote::quote!(#ty),
                    e
                ),
            )
        })?;
        strategy_exprs.push(quote! {
            ::verus_spec_check::vcheck_strategy::<#ty>()
        });
        binder_idents.push(ident.clone());
        binder_types.push(quote! { #ty });
    }

    let test_failure_msg = format!(
        "verus_spec_check: assert forall failed at {}:{}",
        target.enclosing_fn_label, line
    );

    let body = match implies {
        Some(consequent) => quote! {
            // False antecedent discards rather than fails.
            if !{ #predicate } {
                return Err(::verus_spec_check::proptest::test_runner::TestCaseError::reject(
                    "antecedent rejected"
                ));
            }
            if !{ #consequent } {
                return Err(::verus_spec_check::proptest::test_runner::TestCaseError::fail(
                    #test_failure_msg
                ));
            }
            Ok(())
        },
        None => quote! {
            if !{ #predicate } {
                return Err(::verus_spec_check::proptest::test_runner::TestCaseError::fail(
                    #test_failure_msg
                ));
            }
            Ok(())
        },
    };

    Ok(quote! {
        #[test]
        #[allow(non_snake_case, unused_variables, unused_mut, dead_code)]
        fn #test_fn_ident() {
            use ::verus_spec_check::proptest::strategy::Strategy;
            use ::verus_spec_check::proptest::test_runner::{Config, TestCaseError, TestRunner};
            let cfg = Config {
                max_global_rejects: 1_000_000,
                ..Config::default()
            };
            let mut runner = TestRunner::new(cfg);
            let strategy = ( #( (#strategy_exprs) ,)* );
            let result = runner.run(&strategy, |( #( #binder_idents , )* )| {
                #body
            });
            if let Err(e) = result {
                ::std::panic!("verus_spec_check: assert forall produced a counterexample: {:?}", e);
            }
        }
    })
}
