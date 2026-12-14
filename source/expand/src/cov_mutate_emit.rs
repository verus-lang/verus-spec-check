use super::*;

/// Emits per-site mutant fns and runners, target metadata, and one `__vcheck_mutation_report` test.
pub fn emit_cov_mutate_block(classified: &Classified) -> Result<TokenStream2, Error> {
    if classified.cov_mutate_targets.is_empty() {
        return Ok(quote! {});
    }

    /// Keeps compile time bounded.
    const PER_FN_MAX_MUTANTS: usize = 30;

    let mut mutant_fn_decls: Vec<TokenStream2> = Vec::new();
    let mut mutant_runner_decls: Vec<TokenStream2> = Vec::new();
    let mut target_decls: Vec<TokenStream2> = Vec::new();

    for target in &classified.cov_mutate_targets {
        // Skipped targets still appear in the report.
        if target.skip {
            target_decls.push(emit_target_decl(target, &[]));
            continue;
        }

        // Signature context lets type-gated operators (ABS, UOI) fire only on matching params.
        let (body, sig) = match &target.body_source {
            CovMutateBodySource::FreeFn(item_fn) => (item_fn.block.as_ref().clone(), &item_fn.sig),
            CovMutateBodySource::Method { method, .. } => (method.block.clone(), &method.sig),
        };
        let mutator_ctx = crate::vcheck_mutator::MutatorContext::from_signature(sig);
        let (sites, _hit_cap) = crate::vcheck_mutator::enumerate_mutation_sites_with_context(
            &body,
            PER_FN_MAX_MUTANTS,
            &mutator_ctx,
        );

        let mut per_fn_mutant_consts: Vec<TokenStream2> = Vec::new();

        for site in &sites {
            let fn_ident_str = &target.fn_ident;
            let mutant_fn_ident: Ident =
                format_ident!("__vcheck_mutant_{}_{}", site.idx, fn_ident_str);
            let runner_ident: Ident =
                format_ident!("__vcheck_mutant_run_{}_{}", site.idx, fn_ident_str);

            let mutant_fn_ts = match &target.body_source {
                CovMutateBodySource::FreeFn(item_fn) => {
                    emit_mutant_fn_freefn(item_fn, &mutant_fn_ident, &site.mutated_body)
                }
                CovMutateBodySource::Method { self_ty, method } => {
                    emit_mutant_fn_method(self_ty, method, &mutant_fn_ident, &site.mutated_body)
                }
            };
            mutant_fn_decls.push(mutant_fn_ts);

            // Contract target is the original fn so requires/ensures are correct; calls route to the mutant.
            let contract_target = match &target.body_source {
                CovMutateBodySource::FreeFn(item_fn) => {
                    ContractTarget::FreeFn {
                        item_fn: item_fn.clone(),
                        config: TargetConfig::default(),
                    }
                }
                CovMutateBodySource::Method { self_ty, method } => ContractTarget::Method {
                    self_ty: self_ty.clone(),
                    method: method.clone(),
                    config: TargetConfig::default(),
                },
            };
            let mut counter = 0u64;
            let runner = emit_harness_with_flavor(
                &contract_target,
                &classified.spec_fn_names,
                &classified.user_type_names,
                &classified.when_used_as_spec_redirect,
                &mut counter,
                HarnessFlavor::MutantRunner {
                    runner_name: runner_ident.clone(),
                    mutant_call_fn: mutant_fn_ident.clone(),
                },
            )?;
            for synth in runner.synthetic_spec_fns {
                mutant_runner_decls.push(synth);
            }
            mutant_runner_decls.push(runner.harness_tokens);

            let line_num = site.line as u64;
            let desc_str = site.description.clone();
            let idx_num = site.idx;
            let mutant_const = quote! {
                ::verus_spec_check::cov_mutate::VcheckCovMutant {
                    idx: #idx_num as u32,
                    line: #line_num as u32,
                    description: #desc_str,
                    run: #runner_ident,
                }
            };
            per_fn_mutant_consts.push(mutant_const);
        }

        target_decls.push(emit_target_decl(target, &per_fn_mutant_consts));
    }

    let n = target_decls.len();
    Ok(quote! {
        #(#mutant_fn_decls)*

        #(#mutant_runner_decls)*

        const __VCHECK_COV_MUTATE_TARGETS:
            [::verus_spec_check::cov_mutate::VcheckCovMutateTarget; #n] = [
            #(#target_decls),*
        ];

        // Skipped under Miri: the per-mutant loop takes minutes interpreted.
        #[test]
        #[cfg_attr(miri, ignore)]
        #[allow(non_snake_case)]
        fn __vcheck_mutation_report() {
            ::verus_spec_check::cov_mutate::run_mutation_report(
                env!("CARGO_MANIFEST_DIR"),
                &__VCHECK_COV_MUTATE_TARGETS,
            );
        }
    })
}

pub fn emit_target_decl(target: &CovMutateTarget, mutant_consts: &[TokenStream2]) -> TokenStream2 {
    let fn_name = &target.fn_name;
    let threshold_expr: TokenStream2 = match target.threshold {
        Some(n) => {
            let n = n as u8;
            quote! { ::std::option::Option::Some(#n) }
        }
        None => quote! { ::std::option::Option::None },
    };
    let skip = target.skip;
    quote! {
        ::verus_spec_check::cov_mutate::VcheckCovMutateTarget {
            fn_name: #fn_name,
            file: file!(),
            mutants: &[ #(#mutant_consts),* ],
            threshold: #threshold_expr,
            skip: #skip,
        }
    }
}

pub fn emit_mutant_fn_freefn(
    item_fn: &verus_syn::ItemFn,
    mutant_fn_ident: &Ident,
    mutated_body: &verus_syn::Block,
) -> TokenStream2 {
    let sig = strip_verus_sig_for_mutant(&item_fn.sig);
    let attrs: Vec<&verus_syn::Attribute> = item_fn
        .attrs
        .iter()
        .filter(|a| !attr_belongs_to_verus(a))
        .collect();
    quote! {
        #(#attrs)*
        #[allow(unused_variables, unused_mut, dead_code, non_snake_case)]
        pub(super) fn #mutant_fn_ident #sig
            #mutated_body
    }
}

/// Lowers a method to a free fn whose receiver becomes the `self_value` param.
pub fn emit_mutant_fn_method(
    self_ty: &Ident,
    method: &verus_syn::ImplItemFn,
    mutant_fn_ident: &Ident,
    mutated_body: &verus_syn::Block,
) -> TokenStream2 {
    let mut body = mutated_body.clone();
    let synth_self = Ident::new("self_value", proc_macro2::Span::call_site());
    {
        struct R<'a> {
            replacement: &'a Ident,
        }
        impl<'a> VisitMut for R<'a> {
            fn visit_expr_path_mut(&mut self, p: &mut ExprPath) {
                for seg in p.path.segments.iter_mut() {
                    if seg.ident == "self" {
                        seg.ident = self.replacement.clone();
                    }
                }
                verus_syn::visit_mut::visit_expr_path_mut(self, p);
            }
        }
        let mut r = R {
            replacement: &synth_self,
        };
        for stmt in body.stmts.iter_mut() {
            match stmt {
                verus_syn::Stmt::Local(local) => {
                    if let Some(init) = &mut local.init {
                        r.visit_expr_mut(&mut init.expr);
                    }
                }
                verus_syn::Stmt::Expr(e, _) => r.visit_expr_mut(e),
                _ => {}
            }
        }
    }

    let sig = strip_verus_sig_for_mutant_method(&method.sig, self_ty, &synth_self);
    let attrs: Vec<&verus_syn::Attribute> = method
        .attrs
        .iter()
        .filter(|a| !attr_belongs_to_verus(a))
        .collect();
    quote! {
        #(#attrs)*
        #[allow(unused_variables, unused_mut, dead_code, non_snake_case)]
        pub(super) fn #mutant_fn_ident #sig
            #body
    }
}

/// Attributes to drop from mutants, which carry no contract or mode.
pub fn attr_belongs_to_verus(attr: &verus_syn::Attribute) -> bool {
    let path = attr.path();
    if path.leading_colon.is_some() {
        return false;
    }
    let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    let segs: Vec<&str> = segs.iter().map(|s| s.as_str()).collect();
    matches!(
        &segs[..],
        ["vcheck"]
            | ["contrib", "vcheck"]
            | ["vstd", "contrib", "vcheck"]
            | ["vcheck_cov_mutate"]
            | ["contrib", "vcheck_cov_mutate"]
            | ["vstd", "contrib", "vcheck_cov_mutate"]
            | ["vcheck_cov_fuzz"]
            | ["contrib", "vcheck_cov_fuzz"]
            | ["vstd", "contrib", "vcheck_cov_fuzz"]
            | ["vcheck_provide"]
            | ["contrib", "vcheck_provide"]
            | ["vstd", "contrib", "vcheck_provide"]
            | ["verifier", _]
            | ["verus", ..]
            | ["verus_spec"]
    )
}

/// Original signature minus named returns, contract clauses, and mode keywords.
pub fn strip_verus_sig_for_mutant(orig: &verus_syn::Signature) -> TokenStream2 {
    let generics = &orig.generics;
    let inputs: Vec<TokenStream2> = orig
        .inputs
        .iter()
        .map(|arg| match &arg.kind {
            FnArgKind::Receiver(_r) => {
                // Unreachable for free fns.
                quote! {}
            }
            FnArgKind::Typed(pt) => {
                let pat = &pt.pat;
                let ty = &pt.ty;
                quote! { #pat: #ty }
            }
        })
        .collect();
    let ret_ty: TokenStream2 = match &orig.output {
        ReturnType::Default => quote! {},
        ReturnType::Type(_, _, _, ty) => quote! { -> #ty },
    };
    let where_clause: TokenStream2 = match &generics.where_clause {
        Some(wc) => quote! { #wc },
        None => quote! {},
    };
    quote! { #generics ( #(#inputs),* ) #ret_ty #where_clause }
}

pub fn strip_verus_sig_for_mutant_method(
    orig: &verus_syn::Signature,
    self_ty: &Ident,
    self_replacement: &Ident,
) -> TokenStream2 {
    let generics = &orig.generics;
    let mut inputs: Vec<TokenStream2> = Vec::new();
    for arg in &orig.inputs {
        match &arg.kind {
            FnArgKind::Receiver(r) => {
                let self_param: TokenStream2 = if r.reference.is_some() {
                    if r.mutability.is_some() {
                        quote! { #self_replacement: &mut #self_ty }
                    } else {
                        quote! { #self_replacement: &#self_ty }
                    }
                } else {
                    quote! { #self_replacement: #self_ty }
                };
                inputs.push(self_param);
            }
            FnArgKind::Typed(pt) => {
                let pat = &pt.pat;
                let ty = &pt.ty;
                inputs.push(quote! { #pat: #ty });
            }
        }
    }
    let ret_ty: TokenStream2 = match &orig.output {
        ReturnType::Default => quote! {},
        ReturnType::Type(_, _, _, ty) => quote! { -> #ty },
    };
    let where_clause: TokenStream2 = match &generics.where_clause {
        Some(wc) => quote! { #wc },
        None => quote! {},
    };
    quote! { #generics ( #(#inputs),* ) #ret_ty #where_clause }
}
