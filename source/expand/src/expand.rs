use super::*;

pub static UNIQUE_ID: AtomicU64 = AtomicU64::new(0);

pub fn fresh_mod_name() -> Ident {
    let id = UNIQUE_ID.fetch_add(1, Ordering::Relaxed);
    Ident::new(&format!("__verus_spec_check_{}", id), Span::call_site())
}

pub fn expand(input: TokenStream, verified: bool) -> TokenStream {
    let parsed: VcheckItems = match verus_syn::parse2::<VcheckItems>(input) {
        Ok(v) => v,
        Err(e) => return e.to_compile_error(),
    };
    let classified = classify(parsed.0);

    // Fail the build rather than silently emit no harness (vacuous green).
    if !classified.contract_errors.is_empty() {
        let mut out = TokenStream2::new();
        for err in &classified.contract_errors {
            out.extend(err.to_compile_error());
        }
        return out;
    }

    // Harnesses may produce synthetic spec fns the engine input needs.
    let mut clause_counter: u64 = 0;
    let mut harnesses_tokens: Vec<TokenStream2> = Vec::new();
    let mut synthetic_spec_fns: Vec<TokenStream2> = Vec::new();
    for target in &classified.contract_targets {
        // Inline-assert context only; that harness fires via `emit_inline_assert_block`.
        if target.config().skip_regular_harness {
            continue;
        }
        let out = match emit_harness(
            target,
            &classified.spec_fn_names,
            &classified.user_type_names,
            &classified.when_used_as_spec_redirect,
            &mut clause_counter,
        ) {
            Ok(h) => h,
            Err(err) => return err.to_compile_error().into(),
        };
        harnesses_tokens.push(out.harness_tokens);
        synthetic_spec_fns.extend(out.synthetic_spec_fns);
    }

    let engine_items_ts = {
        let items = &classified.engine_items;
        quote! {
            #(#items)*
            #(#synthetic_spec_fns)*
        }
    };

    let v = crate::syntax::Vstd(Span::call_site());
    let engine_block: TokenStream2 = if verified {
        quote! {
            #[allow(unused_imports)]
            use #v::contrib::exec_spec::*;
            #v::contrib::exec_spec::exec_spec_verified! { #engine_items_ts }
        }
    } else {
        quote! {
            #[allow(unused_imports)]
            use #v::contrib::exec_spec::*;
            #v::contrib::exec_spec::exec_spec_unverified! { #engine_items_ts }
        }
    };

    let passthrough_block = {
        let items = &classified.passthrough_items;
        quote! {
            #v::prelude::verus! {
                #(#items)*
            }
        }
    };

    // Bolero impl paths only resolve when a bolero or cov_fuzz target enables the `bolero` feature.
    let wants_bolero = classified
        .contract_targets
        .iter()
        .any(|t| matches!(t.config().backend, crate::vcheck_attr::VcheckBackend::Bolero))
        || !classified.cov_fuzz_targets.is_empty();

    let strategy_impls: Result<Vec<TokenStream2>, Error> = classified
        .user_types
        .iter()
        .map(|ut| {
            let base = match ut {
                UserType::Struct(s) => emit_struct_support(s, &classified.user_type_names)?,
                UserType::Enum(e) => emit_enum_support(e, &classified.user_type_names)?,
            };
            let bolero = if wants_bolero {
                match ut {
                    UserType::Struct(s) => {
                        emit_struct_bolero_impls(s, &classified.user_type_names)?
                    }
                    UserType::Enum(e) => emit_enum_bolero_impls(e, &classified.user_type_names)?,
                }
            } else {
                quote! {}
            };
            Ok(quote! { #base #bolero })
        })
        .collect();
    let strategy_block = match strategy_impls {
        Ok(impls) => {
            if impls.is_empty() {
                quote! {}
            } else {
                quote! {
                    #(#impls)*
                }
            }
        }
        Err(err) => return err.to_compile_error().into(),
    };

    let external_companions = {
        let mut out = TokenStream2::new();
        for body in &classified.external_provide_bodies {
            match crate::external_vcheck_provide::emit_companions(body.clone()) {
                Ok(ts) => out.extend(ts),
                Err(err) => return err.to_compile_error().into(),
            }
        }
        out
    };

    // One module so harnesses can call the generated converters and strategies directly.
    let mod_name = fresh_mod_name();

    let cov_mutate_block: TokenStream2 = match emit_cov_mutate_block(&classified) {
        Ok(ts) => ts,
        Err(e) => return e.to_compile_error().into(),
    };

    let cov_fuzz_block: TokenStream2 = match emit_cov_fuzz_block(&classified) {
        Ok(ts) => ts,
        Err(e) => return e.to_compile_error().into(),
    };

    // Kani report is gated off under engine cfgs: the kani side build must not respawn itself,
    // and cargo-bolero target discovery must not trigger a proof run.
    let kani_report_block: TokenStream2 = {
        let names: Vec<String> = classified
            .contract_targets
            .iter()
            .filter(|t| !t.config().skip_regular_harness)
            .filter(|t| matches!(t.config().bolero_mode, Some(crate::vcheck_attr::VcheckBoleroMode::Kani)))
            .map(vcheck_harness_name)
            .collect();
        if names.is_empty() {
            quote! {}
        } else {
            quote! {
                #[test]
                #[allow(unexpected_cfgs)]
                #[cfg_attr(miri, ignore)]
                fn __vcheck_kani_report() {
                    #[cfg(not(any(
                        fuzzing_libfuzzer,
                        fuzzing_afl,
                        fuzzing_honggfuzz,
                        fuzzing_random,
                        kani
                    )))]
                    {
                        ::verus_spec_check::kani_orch::run_kani_report(
                            env!("CARGO_MANIFEST_DIR"),
                            &[#(#names),*],
                        );
                    }
                }
            }
        }
    };

    let inline_assert_block: TokenStream2 = match emit_inline_assert_block(&classified) {
        Ok(ts) => ts,
        Err(e) => return e.to_compile_error().into(),
    };

    let test_mod = if harnesses_tokens.is_empty()
        && classified.user_types.is_empty()
        && classified.cov_mutate_targets.is_empty()
        && classified.cov_fuzz_targets.is_empty()
        && classified.inline_assert_targets.is_empty()
    {
        quote! {}
    } else {
        quote! {
            #[cfg(test)]
            #[allow(non_snake_case)]
            #[allow(unused_imports)]
            #[allow(dead_code)]
            mod #mod_name {
                use super::*;
                use ::verus_spec_check::proptest::prelude::*;
                // Method calls in rewritten contracts need the exec_spec traits in scope.
                use ::verus_spec_check_vstd_ext::*;
                // BTree* companions live in the runtime crate since vstd's `DeepView for BTree*` is ghost-gated.
                use ::verus_spec_check::{VcheckBTreeMapExec, VcheckBTreeSetExec};
                #strategy_block
                #external_companions
                #(#harnesses_tokens)*
                #cov_mutate_block
                #cov_fuzz_block
                #kani_report_block
                #inline_assert_block
            }
        }
    };

    maybe_print_expansion(&mod_name, &test_mod);

    let combined = quote! {
        #engine_block
        #passthrough_block
        #test_mod
    };

    combined.into()
}

/// Prints the generated test module to stderr when `VERUS_SPEC_CHECK_PRINT_EXPANSION` is set (not `0`).
/// Runs at expansion time, so a fresh compile is needed to see output.
fn maybe_print_expansion(mod_name: &Ident, test_mod: &TokenStream2) {
    if test_mod.is_empty() {
        return;
    }
    match std::env::var_os("VERUS_SPEC_CHECK_PRINT_EXPANSION") {
        None => return,
        Some(v) if v == "0" => return,
        Some(_) => {}
    }
    // The crate being compiled, not this proc-macro crate.
    let pkg = std::env::var("CARGO_PKG_NAME").unwrap_or_else(|_| "unknown".to_string());
    eprintln!(
        "// ==== verus-spec-check expansion: {pkg}.{mod_name} ====\n{}\
         // ==== end {pkg}.{mod_name} ====",
        crate::render::pretty_tokens(test_mod)
    );
}
