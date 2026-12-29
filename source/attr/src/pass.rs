use super::*;

/// Returns true if it rewrote `items`.
pub fn vcheck_provide_preprocess(items: &mut Vec<Item>) -> bool {
    // Harnesses need alloc/std; in no-std/core builds just strip the markers.
    let kind = crate::vstd_kind::vstd_kind();
    let is_no_alloc_std_build = matches!(
        kind,
        crate::vstd_kind::VstdKind::NoVstd
            | crate::vstd_kind::VstdKind::IsCore
            | crate::vstd_kind::VstdKind::ImportedViaCore
    );
    if is_no_alloc_std_build {
        let mut any = false;
        for item in items.iter_mut() {
            if item_has_attr(item, "vcheck_provide") || item_has_attr(item, "vcheck") {
                strip_attr_item(item, "vcheck_provide");
                strip_attr_item(item, "vcheck");
                any = true;
            }
            if item_has_attr(item, "vcheck_axiom") {
                strip_attr_item(item, "vcheck_axiom");
                any = true;
            }
            if let Item::Impl(im) = item {
                for ii in &mut im.items {
                    if let ImplItem::Fn(f) = ii {
                        if impl_fn_has_attr(f, "vcheck") || impl_fn_has_attr(f, "vcheck_provide") {
                            strip_attr_impl_fn(f, "vcheck");
                            strip_attr_impl_fn(f, "vcheck_provide");
                            any = true;
                        }
                    }
                }
            }
        }
        return any;
    }

    let mut any_marker = false;
    for item in items.iter() {
        if item_has_attr(item, "vcheck_provide")
            || item_has_attr(item, "vcheck")
            || item_has_attr(item, "vcheck_axiom")
        {
            any_marker = true;
        }
        if external_provide_names(item).is_some() {
            any_marker = true;
        }
        if let Item::Impl(im) = item {
            for ii in &im.items {
                if let ImplItem::Fn(f) = ii {
                    if impl_fn_has_attr(f, "vcheck") || impl_fn_has_attr(f, "vcheck_provide") {
                        any_marker = true;
                    }
                    // inline `#[vcheck] assert` needs its enclosing fn folded
                    if crate::vcheck_assert::block_has_vcheck_inline_assert(&f.block) {
                        any_marker = true;
                    }
                }
            }
        }
        if let Item::Fn(f) = item {
            if crate::vcheck_assert::block_has_vcheck_inline_assert(&f.block) {
                any_marker = true;
            }
        }
    }
    if !any_marker {
        return false;
    }

    // Marked assume_specifications get exec wrappers; the original stays so verification is unchanged.
    let mut synthesized_wrappers: Vec<Item> = Vec::new();
    for item in items.iter_mut() {
        if let Item::AssumeSpecification(asp) = item {
            if asp
                .attrs
                .iter()
                .any(|a| attr_is(a, "vcheck") || attr_is(a, "vcheck_provide"))
            {
                // One wrapper per `#[vcheck]` instantiation; only the first keeps `vcheck_cov_fuzz` to avoid double-counting.
                let vcheck_attrs: Vec<verus_syn::Attribute> = asp
                    .attrs
                    .iter()
                    .filter(|a| attr_is(a, "vcheck"))
                    .cloned()
                    .collect();
                let non_vcheck_attrs: Vec<verus_syn::Attribute> = asp
                    .attrs
                    .iter()
                    .filter(|a| !attr_is(a, "vcheck"))
                    .cloned()
                    .collect();
                if vcheck_attrs.len() > 1 {
                    for (i, vcheck_attr) in vcheck_attrs.iter().enumerate() {
                        let mut variant = asp.clone();
                        variant.attrs = if i == 0 {
                            let mut v = non_vcheck_attrs.clone();
                            v.insert(0, vcheck_attr.clone());
                            v
                        } else {
                            let mut v: Vec<verus_syn::Attribute> = non_vcheck_attrs
                                .iter()
                                .filter(|a| !attr_is(a, "vcheck_cov_fuzz"))
                                .cloned()
                                .collect();
                            v.insert(0, vcheck_attr.clone());
                            v
                        };
                        if let Some(mut synthesized) =
                            synthesize_vcheck_wrapper_from_assume_spec(&variant)
                        {
                            if i > 0 {
                                synthesized.sig.ident = quote::format_ident!(
                                    "{}_v{}",
                                    synthesized.sig.ident,
                                    i + 1
                                );
                            }
                            synthesized_wrappers.push(Item::Fn(synthesized));
                        }
                    }
                } else {
                    let asp_copy = asp.clone();
                    if let Some(synthesized) = synthesize_vcheck_wrapper_from_assume_spec(&asp_copy) {
                        synthesized_wrappers.push(Item::Fn(synthesized));
                    }
                }
                asp.attrs
                    .retain(|a| !attr_is(a, "vcheck") && !attr_is(a, "vcheck_provide"));
            }
        }
        // Generic exec fn: wrap instead of monomorphizing in place, which would break generic callers.
        if let Item::Fn(f) = item {
            let has_subst = f.attrs.iter().any(|a| attr_is(a, "vcheck"))
                && item_marker_subst(item, "vcheck").map_or(false, |s| !s.is_empty());
            if has_subst {
                if let Item::Fn(f) = item {
                    if let Some(synthesized) = synthesize_vcheck_wrapper_from_generic_exec_fn(f) {
                        synthesized_wrappers.push(Item::Fn(synthesized));
                        f.attrs.retain(|a| !attr_is(a, "vcheck"));
                    }
                }
            }
        }
        if let Item::Fn(f) = item {
            if f.attrs.iter().any(|a| attr_is(a, "vcheck_axiom")) {
                let f_copy = f.clone();
                if let Some(synthesized) = synthesize_vcheck_wrapper_from_proof_fn(&f_copy) {
                    synthesized_wrappers.push(Item::Fn(synthesized));
                }
                f.attrs.retain(|a| !attr_is(a, "vcheck_axiom"));
            }
        }
    }
    items.extend(synthesized_wrappers);

    // Marked trait impls: rewrite to inherent if Self allows, else lift marked methods to free fns.
    {
        // computed first to avoid aliasing borrows during mutation
        let marker_at: Vec<bool> = items
            .iter()
            .map(|item| {
                let item_marker = item_has_attr(item, "vcheck_provide") || item_has_attr(item, "vcheck");
                let method_marker = match item {
                    Item::Impl(im) => im.items.iter().any(|ii| match ii {
                        ImplItem::Fn(f) => {
                            impl_fn_has_attr(f, "vcheck") || impl_fn_has_attr(f, "vcheck_provide")
                        }
                        _ => false,
                    }),
                    _ => false,
                };
                item_marker || method_marker
            })
            .collect();
        let mut replacements: Vec<(usize, Vec<Item>)> = Vec::new();
        for (i, item) in items.iter().enumerate() {
            if !marker_at[i] {
                continue;
            }
            if let Item::Impl(im) = item {
                if im.trait_.is_some() {
                    if self_ty_supports_inherent_impl(im.self_ty.as_ref()) {
                        continue;
                    }
                    // original impl is kept so direct callers still resolve
                    let trait_prefix = im
                        .trait_
                        .as_ref()
                        .and_then(|(_, path, _)| path.segments.last().map(|s| s.ident.to_string()))
                        .unwrap_or_else(|| "_".to_string());
                    let mut lifted: Vec<Item> = Vec::new();
                    for ii in &im.items {
                        if let ImplItem::Fn(f) = ii {
                            if !impl_fn_has_attr(f, "vcheck") && !impl_fn_has_attr(f, "vcheck_provide") {
                                continue;
                            }
                            if let Some(new_fn) = lift_trait_method_to_free_fn(
                                &im.generics,
                                im.self_ty.as_ref(),
                                &trait_prefix,
                                f,
                            ) {
                                lifted.push(Item::Fn(new_fn));
                            }
                            // unliftable methods surface later as missing-fn errors
                        }
                    }
                    replacements.push((i, lifted));
                }
            }
        }
        for (i, item) in items.iter_mut().enumerate() {
            if !marker_at[i] {
                continue;
            }
            if replacements.iter().any(|(j, _)| *j == i) {
                continue;
            }
            if let Item::Impl(im) = item {
                if im.trait_.is_some() {
                    rewrite_trait_impl_to_inherent(im);
                }
            }
        }
        // highest index first so splicing doesn't shift pending positions
        replacements.sort_by(|a, b| b.0.cmp(&a.0));
        for (i, lifted) in replacements {
            // markers moved to the lifted fns; avoid a second harness
            if let Item::Impl(im) = &mut items[i] {
                for ii in &mut im.items {
                    if let ImplItem::Fn(f) = ii {
                        strip_attr_impl_fn(f, "vcheck");
                        strip_attr_impl_fn(f, "vcheck_provide");
                    }
                }
            }
            items.splice(i + 1..i + 1, lifted);
        }
    }

    let mut placement_errors: Vec<TokenStream2> = Vec::new();
    for item in items.iter() {
        if item_has_attr(item, "vcheck_provide") {
            if let Some(kind) = vcheck_provide_unsupported_item_kind(item) {
                let span = item_attr_span(item, "vcheck_provide")
                    .unwrap_or_else(proc_macro2::Span::call_site);
                let msg = format!(
                    "verus_spec_check: `#[vcheck_provide]` was placed on {kind}, but it can only be \
applied to:\n\
\u{20} - a `struct` or `enum` definition (folds the type and its inherent impls into the engine);\n\
\u{20} - a free `spec fn` definition (folds just that spec fn);\n\
\u{20} - a method inside a non-generic inherent `impl Type {{ ... }}` block (folds the surrounding impl).\n\
\n\
Move `#[vcheck_provide]` to the top of the relevant `struct`/`enum`, free `spec fn`, \
or impl method instead.",
                    kind = kind
                );
                placement_errors.push(quote::quote_spanned! { span =>
                    const _: () = { compile_error!(#msg); };
                });
            }
        }
        let _ = item;
    }
    if !placement_errors.is_empty() {
        let mut error_items: Vec<Item> = Vec::new();
        for ts in placement_errors {
            if let Ok(item) = verus_syn::parse2::<Item>(ts) {
                error_items.push(item);
            }
        }
        // strip markers so rustc sees only our diagnostics
        let mut sanitized = std::mem::take(items);
        for item in &mut sanitized {
            strip_attr_item(item, "vcheck_provide");
            convert_vcheck_to_sentinel_item(item);
            strip_attr_item(item, "vcheck_cov_mutate");
            strip_attr_item(item, "vcheck_cov_fuzz");
            if let Item::Impl(im) = item {
                for ii in &mut im.items {
                    if let ImplItem::Fn(f) = ii {
                        convert_vcheck_to_sentinel_impl_fn(f);
                        strip_attr_impl_fn(f, "vcheck_cov_mutate");
                        strip_attr_impl_fn(f, "vcheck_cov_fuzz");
                        strip_attr_impl_fn(f, "vcheck_provide");
                    }
                }
            }
        }
        error_items.extend(sanitized);
        *items = error_items;
        return true;
    }

    let index = build_index(items);

    let mut engine_idxs: HashSet<usize> = HashSet::new();
    let mut explicit_substs: HashMap<usize, Subst> = HashMap::new();
    // folded only for an inline assert, so no regular `vcheck_<fn>` harness
    let mut inline_assert_only_idxs: HashSet<usize> = HashSet::new();
    let mut inline_assert_only_impl_methods: HashSet<(usize, usize)> = HashSet::new();
    let mut seed_idents: HashSet<String> = HashSet::new();
    let mut generic_seeds: Vec<(String, Vec<Type>, Subst)> = Vec::new();
    let mut vcheck_free_calls: HashSet<String> = HashSet::new();
    let mut externally_provided: HashSet<String> = HashSet::new();
    let mut explicit_provided_types: HashSet<String> = HashSet::new();

    for (i, item) in items.iter().enumerate() {
        if let Some(names) = external_provide_names(item) {
            engine_idxs.insert(i);
            for n in names {
                externally_provided.insert(n);
            }
        }
        if item_has_attr(item, "vcheck_provide") {
            engine_idxs.insert(i);
            if let Some(s) = item_marker_subst(item, "vcheck_provide") {
                explicit_substs.insert(i, s);
            }
            if let Some(n) = type_def_name(item) {
                explicit_provided_types.insert(n.to_string());
            }
            if let Item::Fn(f) = item {
                collect_sig_idents(&f.sig, &mut seed_idents);
                if matches!(f.sig.mode, FnMode::Spec(..)) {
                    collect_block_idents(&f.block, &mut seed_idents);
                }
            }
        }
        if item_has_attr(item, "vcheck") {
            if let Item::Fn(f) = item {
                engine_idxs.insert(i);
                let vcheck_subst = item_marker_subst(item, "vcheck").unwrap_or_default();
                if !vcheck_subst.is_empty() {
                    explicit_substs.insert(i, vcheck_subst.clone());
                }
                collect_contract_idents(&f.sig, &mut seed_idents);
                collect_free_call_names(&f.sig, &mut vcheck_free_calls);
                let mut typed = Vec::<(String, Vec<Type>)>::new();
                collect_contract_typed_refs(&f.sig, &mut typed);
                for (n, a) in typed {
                    generic_seeds.push((n, a, vcheck_subst.clone()));
                }
            }
        }
        // inline-assert harnesses need the enclosing fn as a `ContractTarget`
        if let Item::Fn(f) = item {
            if !engine_idxs.contains(&i)
                && !matches!(f.sig.mode, FnMode::Spec(..))
                && crate::vcheck_assert::block_has_vcheck_inline_assert(&f.block)
            {
                engine_idxs.insert(i);
                inline_assert_only_idxs.insert(i);
                collect_contract_idents(&f.sig, &mut seed_idents);
                collect_free_call_names(&f.sig, &mut vcheck_free_calls);
                let mut typed = Vec::<(String, Vec<Type>)>::new();
                collect_contract_typed_refs(&f.sig, &mut typed);
                for (n, a) in typed {
                    generic_seeds.push((n, a, Subst::default()));
                }
            }
        }
        // a marked method folds its whole impl block and Self type
        if let Item::Impl(im) = item {
            let mut impl_has_marker = false;
            let impl_attr_subst =
                item_marker_subst(item, "vcheck").or_else(|| item_marker_subst(item, "vcheck_provide"));
            let mut method_subst: Option<Subst> = None;
            for (mi, ii) in im.items.iter().enumerate() {
                if let ImplItem::Fn(f) = ii {
                    if impl_fn_has_attr(f, "vcheck") {
                        impl_has_marker = true;
                        if method_subst.is_none() {
                            method_subst = impl_fn_marker_subst(f, "vcheck");
                        }
                        collect_contract_idents(&f.sig, &mut seed_idents);
                        collect_free_call_names(&f.sig, &mut vcheck_free_calls);
                        let mut typed = Vec::<(String, Vec<Type>)>::new();
                        collect_contract_typed_refs(&f.sig, &mut typed);
                        let s_for_seed = impl_fn_marker_subst(f, "vcheck")
                            .or_else(|| impl_attr_subst.clone())
                            .unwrap_or_default();
                        for (n, a) in typed {
                            generic_seeds.push((n, a, s_for_seed.clone()));
                        }
                    }
                    if impl_fn_has_attr(f, "vcheck_provide") {
                        impl_has_marker = true;
                        if method_subst.is_none() {
                            method_subst = impl_fn_marker_subst(f, "vcheck_provide");
                        }
                        collect_sig_idents(&f.sig, &mut seed_idents);
                        if matches!(f.sig.mode, FnMode::Spec(..)) {
                            collect_block_idents(&f.block, &mut seed_idents);
                        }
                        if let Some(self_name) = inherent_impl_self_name(item) {
                            explicit_provided_types.insert(self_name.to_string());
                        }
                    }
                    if !impl_fn_has_attr(f, "vcheck")
                        && !impl_fn_has_attr(f, "vcheck_provide")
                        && !matches!(f.sig.mode, FnMode::Spec(..))
                        && crate::vcheck_assert::block_has_vcheck_inline_assert(&f.block)
                    {
                        impl_has_marker = true;
                        inline_assert_only_impl_methods.insert((i, mi));
                        collect_contract_idents(&f.sig, &mut seed_idents);
                        collect_free_call_names(&f.sig, &mut vcheck_free_calls);
                        let mut typed = Vec::<(String, Vec<Type>)>::new();
                        collect_contract_typed_refs(&f.sig, &mut typed);
                        let s_for_seed = impl_attr_subst.clone().unwrap_or_default();
                        for (n, a) in typed {
                            generic_seeds.push((n, a, s_for_seed.clone()));
                        }
                    }
                }
            }
            if impl_has_marker {
                engine_idxs.insert(i);
                if let Some(s) = impl_attr_subst.clone().or(method_subst) {
                    explicit_substs.insert(i, s);
                }
                if let Some(self_name) = inherent_impl_self_name(item) {
                    seed_idents.insert(self_name.to_string());
                    let s_for_seed = explicit_substs.get(&i).cloned().unwrap_or_default();
                    let self_args: Vec<Type> = if let Item::Impl(im) = item {
                        if let Type::Path(tp) = im.self_ty.as_ref() {
                            if tp.qself.is_none() && tp.path.segments.len() == 1 {
                                path_seg_type_args(&tp.path.segments[0].arguments)
                            } else {
                                Vec::new()
                            }
                        } else {
                            Vec::new()
                        }
                    } else {
                        Vec::new()
                    };
                    generic_seeds.push((self_name.to_string(), self_args, s_for_seed));
                }
            }
        }
    }

    // Out-of-block free spec fns have no exec companion; error before the engine emits a broken call.
    let unresolved: Vec<String> = vcheck_free_calls
        .iter()
        .filter(|name| {
            !index.free_fns.contains_key(*name)
                && !is_builtin_free_spec_fn(name)
                && !externally_provided.contains(*name)
                && !is_resource_native_ident(name)
        })
        .cloned()
        .collect();
    if !unresolved.is_empty() {
        let use_index = build_use_index(items);
        let mut names: Vec<String> = unresolved;
        names.sort();
        let mut error_items: Vec<Item> = Vec::new();
        for name in &names {
            let inferred = infer_path_for(name, &use_index);
            let msg = unresolved_spec_fn_message(name, &inferred);
            let err_tokens: TokenStream2 = quote! {
                const _: () = { compile_error!(#msg); };
            };
            if let Ok(item) = verus_syn::parse2::<Item>(err_tokens) {
                error_items.push(item);
            }
        }
        // Only diagnostics: keeping the fn would add cascading resolution errors.
        *items = error_items;
        return true;
    }

    for ty in &explicit_provided_types {
        if let Some(impl_idxs) = index.type_impls.get(ty) {
            for &ix in impl_idxs {
                engine_idxs.insert(ix);
            }
        }
    }

    let closure = compute_closure(seed_idents, &externally_provided, items, &index);
    engine_idxs.extend(closure);

    let generic_closure =
        compute_closure_with_substs(generic_seeds, &externally_provided, items, &index);
    for &idx in generic_closure.chosen.keys() {
        engine_idxs.insert(idx);
    }
    // Priority: explicit marker subst, then inherited callsite subst, then empty.
    let mut item_substs: HashMap<usize, Subst> = HashMap::new();
    let mut item_subst_conflicts: Vec<InstantiationConflict> = generic_closure.conflicts;
    for (idx, generic_subst) in generic_closure.chosen {
        if let Some(explicit) = explicit_substs.get(&idx) {
            if !generic_subst.is_empty() && !explicit.agrees_with(&generic_subst) {
                let name = item_display_name(&items[idx]);
                item_subst_conflicts.push(InstantiationConflict {
                    item_idx: idx,
                    item_name: name,
                    first: explicit.clone(),
                    second: generic_subst,
                });
                item_substs.insert(idx, explicit.clone());
            } else {
                item_substs.insert(idx, explicit.clone());
            }
        } else {
            item_substs.insert(idx, generic_subst);
        }
    }
    for &idx in &engine_idxs {
        if !item_substs.contains_key(&idx) {
            if let Some(explicit) = explicit_substs.get(&idx) {
                item_substs.insert(idx, explicit.clone());
            } else {
                item_substs.insert(idx, Subst::default());
            }
        }
    }

    if !item_subst_conflicts.is_empty() {
        let mut error_items: Vec<Item> = Vec::new();
        for c in &item_subst_conflicts {
            let span = items
                .get(c.item_idx)
                .map(|it| {
                    item_attr_span(it, "vcheck_provide")
                        .or_else(|| item_attr_span(it, "vcheck"))
                        .unwrap_or_else(proc_macro2::Span::call_site)
                })
                .unwrap_or_else(proc_macro2::Span::call_site);
            let msg = format!(
                "verus_spec_check: `{name}` is reached by `#[vcheck]` callsites with conflicting \
instantiations:\n\
\u{20} - first: {{ {first} }}\n\
\u{20} - second: {{ {second} }}\n\
\n\
Property-based testing currently emits one engine block per provider, so a single \
provider can't be folded under two different concrete instantiations. Either:\n\
\u{20} - factor the conflicting `#[vcheck]` callsites into separate Verus blocks/files, or\n\
\u{20} - duplicate the provider with explicit `#[vcheck_provide(...)]` markers that fix \
the instantiation locally.",
                name = c.item_name,
                first = c.first.render(),
                second = c.second.render(),
            );
            error_items.push(
                verus_syn::parse2::<Item>(quote::quote_spanned! { span =>
                    const _: () = { compile_error!(#msg); };
                })
                .expect("conflict diagnostic must parse"),
            );
        }
        let mut sanitized = std::mem::take(items);
        for item in &mut sanitized {
            strip_attr_item(item, "vcheck_provide");
            convert_vcheck_to_sentinel_item(item);
            strip_attr_item(item, "vcheck_cov_mutate");
            strip_attr_item(item, "vcheck_cov_fuzz");
            if let Item::Impl(im) = item {
                for ii in &mut im.items {
                    if let ImplItem::Fn(f) = ii {
                        convert_vcheck_to_sentinel_impl_fn(f);
                        strip_attr_impl_fn(f, "vcheck_cov_mutate");
                        strip_attr_impl_fn(f, "vcheck_cov_fuzz");
                        strip_attr_impl_fn(f, "vcheck_provide");
                    }
                }
            }
        }
        error_items.extend(sanitized);
        *items = error_items;
        return true;
    }

    let mut unbound_errors: Vec<TokenStream2> = Vec::new();
    for &idx in &engine_idxs {
        let params = match index.type_params_by_idx.get(&idx) {
            Some(p) if !p.is_empty() => p.clone(),
            _ => continue,
        };
        let subst = item_substs.get(&idx).cloned().unwrap_or_default();
        let unbound_types: Vec<&Ident> = params
            .iter()
            .filter(|p| !subst.map.contains_key(&p.to_string()))
            .collect();
        let const_params = item_const_params(&items[idx]);
        let unbound_consts: Vec<&Ident> = const_params
            .iter()
            .filter(|p| !subst.consts.contains_key(&p.to_string()))
            .collect();
        if unbound_types.is_empty() && unbound_consts.is_empty() {
            continue;
        }
        let item = &items[idx];
        let name = item_display_name(item);
        let span = item_attr_span(item, "vcheck_provide")
            .or_else(|| item_attr_span(item, "vcheck"))
            .or_else(|| {
                if let Item::Impl(im) = item {
                    for ii in &im.items {
                        if let ImplItem::Fn(f) = ii {
                            if let Some(s) = impl_fn_attr_span(f, "vcheck") {
                                return Some(s);
                            }
                            if let Some(s) = impl_fn_attr_span(f, "vcheck_provide") {
                                return Some(s);
                            }
                        }
                    }
                }
                None
            })
            .unwrap_or_else(proc_macro2::Span::call_site);
        let unbound_str = unbound_types
            .iter()
            .map(|i| i.to_string())
            .chain(unbound_consts.iter().map(|i| format!("const {}", i)))
            .collect::<Vec<_>>()
            .join(", ");
        let suggestion = unbound_types
            .iter()
            .map(|i| {
                let t = suggest_default_type(i, &[]);
                format!("{} = {}", i, quote!(#t))
            })
            .chain(unbound_consts.iter().map(|i| format!("{} = 4", i)))
            .collect::<Vec<_>>()
            .join(", ");
        let attr_kind = if item_has_attr(item, "vcheck_provide") {
            "vcheck_provide"
        } else if item_has_attr(item, "vcheck") {
            "vcheck"
        } else {
            "vcheck"
        };
        let msg = format!(
            "verus_spec_check: `{name}` is generic in <{unbound}> but no concrete instantiation \
was found.\n\
\n\
Property-based testing needs concrete types to sample. Either:\n\
\u{20} - put `#[{attr_kind}({suggestion})]` on this item to fix an instantiation \
explicitly, or\n\
\u{20} - attach a `#[vcheck]` to a (non-generic, or already-instantiated) function whose \
contract reaches `{name}`, and the instantiation will be inherited automatically.",
            name = name,
            unbound = unbound_str,
            attr_kind = attr_kind,
            suggestion = suggestion,
        );
        unbound_errors.push(quote::quote_spanned! { span =>
            const _: () = { compile_error!(#msg); };
        });
    }
    if !unbound_errors.is_empty() {
        let mut error_items: Vec<Item> = Vec::new();
        for ts in unbound_errors {
            if let Ok(item) = verus_syn::parse2::<Item>(ts) {
                error_items.push(item);
            }
        }
        let mut sanitized = std::mem::take(items);
        for item in &mut sanitized {
            strip_attr_item(item, "vcheck_provide");
            convert_vcheck_to_sentinel_item(item);
            strip_attr_item(item, "vcheck_cov_mutate");
            strip_attr_item(item, "vcheck_cov_fuzz");
            if let Item::Impl(im) = item {
                for ii in &mut im.items {
                    if let ImplItem::Fn(f) = ii {
                        convert_vcheck_to_sentinel_impl_fn(f);
                        strip_attr_impl_fn(f, "vcheck_cov_mutate");
                        strip_attr_impl_fn(f, "vcheck_cov_fuzz");
                        strip_attr_impl_fn(f, "vcheck_provide");
                    }
                }
            }
        }
        error_items.extend(sanitized);
        *items = error_items;
        return true;
    }

    // Body-less spec fns can't be lowered; error here instead of a confusing exec_spec error.
    let mut uninterp_errors: Vec<TokenStream2> = Vec::new();
    for &idx in &engine_idxs {
        let item = &items[idx];
        match item {
            // `#[vcheck_view]` lowers to the user's `realize` fn, so no body is needed
            Item::Fn(f)
                if is_uninterp_spec_fn(f) && !f.attrs.iter().any(|a| attr_is(a, "vcheck_view")) =>
            {
                let span = f.sig.ident.span();
                let name = f.sig.ident.to_string();
                let msg = uninterp_spec_message(&name);
                uninterp_errors.push(quote::quote_spanned! { span =>
                    const _: () = { compile_error!(#msg); };
                });
            }
            Item::Impl(im) => {
                // routed carriers' uninterp methods map to runtime exec models
                let routed_carrier = inherent_impl_self_name(item)
                    .map(|n| matches!(n.to_string().as_str(), "Multiset" | "Map" | "Set" | "Seq"))
                    .unwrap_or(false);
                if routed_carrier {
                    continue;
                }
                for ii in &im.items {
                    if let ImplItem::Fn(f) = ii {
                        if impl_fn_is_uninterp_spec(f) {
                            let span = f.sig.ident.span();
                            let owner = inherent_impl_self_name(item)
                                .map(|n| n.to_string())
                                .unwrap_or_else(|| "?".to_string());
                            let qualified = format!("{}::{}", owner, f.sig.ident);
                            let msg = uninterp_spec_message(&qualified);
                            uninterp_errors.push(quote::quote_spanned! { span =>
                                const _: () = { compile_error!(#msg); };
                            });
                        }
                    }
                }
            }
            _ => {}
        }
    }
    if !uninterp_errors.is_empty() {
        let mut error_items: Vec<Item> = Vec::new();
        for ts in uninterp_errors {
            if let Ok(item) = verus_syn::parse2::<Item>(ts) {
                error_items.push(item);
            }
        }
        let mut sanitized = std::mem::take(items);
        for item in &mut sanitized {
            strip_attr_item(item, "vcheck_provide");
            convert_vcheck_to_sentinel_item(item);
            strip_attr_item(item, "vcheck_cov_mutate");
            strip_attr_item(item, "vcheck_cov_fuzz");
            if let Item::Impl(im) = item {
                for ii in &mut im.items {
                    if let ImplItem::Fn(f) = ii {
                        convert_vcheck_to_sentinel_impl_fn(f);
                        strip_attr_impl_fn(f, "vcheck_cov_mutate");
                        strip_attr_impl_fn(f, "vcheck_cov_fuzz");
                        strip_attr_impl_fn(f, "vcheck_provide");
                    }
                }
            }
        }
        error_items.extend(sanitized);
        *items = error_items;
        return true;
    }

    let mut engine_items: Vec<Item> = Vec::new();
    let mut remaining: Vec<Item> = Vec::new();
    let mut stripped_type_names: HashSet<String> = HashSet::new();
    for (i, item) in items.iter().enumerate() {
        if engine_idxs.contains(&i) {
            if let Some(s) = item_substs.get(&i) {
                if !s.is_empty() {
                    if let Some(name) = type_def_name(item) {
                        stripped_type_names.insert(name.to_string());
                    }
                }
            }
        }
    }
    for (i, mut item) in items.drain(..).enumerate() {
        if engine_idxs.contains(&i) {
            // sentinels must be stamped before `#[vcheck]` is stripped
            stamp_miri_mode_sentinel_item(&mut item);
            stamp_backend_sentinel_item(&mut item);
            stamp_bolero_mode_sentinel_item(&mut item);
            stamp_kani_options_sentinel_item(&mut item);
            if inline_assert_only_idxs.contains(&i) {
                stamp_skip_regular_harness_on_attrs(item_attrs_mut(&mut item));
            }
            strip_attr_item(&mut item, "vcheck_provide");
            convert_vcheck_to_sentinel_item(&mut item);
            if let Item::Impl(im) = &mut item {
                for (mi, ii) in im.items.iter_mut().enumerate() {
                    if let ImplItem::Fn(f) = ii {
                        stamp_miri_mode_sentinel_impl_fn(f);
                        stamp_backend_sentinel_impl_fn(f);
                        stamp_bolero_mode_sentinel_impl_fn(f);
                        stamp_kani_options_sentinel_impl_fn(f);
                        if inline_assert_only_impl_methods.contains(&(i, mi)) {
                            stamp_skip_regular_harness_on_attrs(Some(&mut f.attrs));
                        }
                        convert_vcheck_to_sentinel_impl_fn(f);
                        strip_attr_impl_fn(f, "vcheck_provide");
                        // keep `vcheck_cov_*`: classify reads then strips them
                    }
                }
            }
            if let Some(s) = item_substs.get(&i) {
                if !s.is_empty() {
                    substitute_item(&mut item, s);
                }
            }
            strip_type_args_for_names(&mut item, &stripped_type_names);
            engine_items.push(item);
        } else {
            // stray markers on unfolded items must not reach rustc
            strip_attr_item(&mut item, "vcheck_provide");
            strip_attr_item(&mut item, "vcheck");
            if let Item::Impl(im) = &mut item {
                for ii in &mut im.items {
                    if let ImplItem::Fn(f) = ii {
                        convert_vcheck_to_sentinel_impl_fn(f);
                        strip_attr_impl_fn(f, "vcheck_cov_mutate");
                        strip_attr_impl_fn(f, "vcheck_cov_fuzz");
                        strip_attr_impl_fn(f, "vcheck_provide");
                    }
                }
            }
            remaining.push(item);
        }
    }

    if engine_items.is_empty() {
        *items = remaining;
        return true;
    }
    // `::verus_spec_check` path (not vstd) so this works against stock vstd
    let macro_call: TokenStream2 = quote! {
        ::verus_spec_check::verus_spec_check_unverified! {
            #(#engine_items)*
        }
    };
    let macro_item: Item =
        verus_syn::parse2(macro_call).expect("vcheck: synthesized macro item must parse");
    remaining.push(macro_item);

    *items = remaining;
    true
}
