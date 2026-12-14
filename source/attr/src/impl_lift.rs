use super::*;

/// Scope-agnostic token rewrite (needed since `let self = ..` is illegal); safe because `self` is a strict keyword.
fn replace_self_tokens(
    ts: proc_macro2::TokenStream,
    replacement: &Ident,
) -> proc_macro2::TokenStream {
    use proc_macro2::{Group, TokenTree};
    ts.into_iter()
        .map(|tt| match tt {
            TokenTree::Ident(ident) if ident == "self" => {
                TokenTree::Ident(Ident::new(&replacement.to_string(), ident.span()))
            }
            TokenTree::Group(g) => {
                let mut new_g =
                    Group::new(g.delimiter(), replace_self_tokens(g.stream(), replacement));
                new_g.set_span(g.span());
                TokenTree::Group(new_g)
            }
            other => other,
        })
        .collect()
}

/// Trait impl to inherent impl; methods become `Trait_method` so traits don't collide.
pub fn rewrite_trait_impl_to_inherent(im: &mut verus_syn::ItemImpl) {
    let trait_prefix = match &im.trait_ {
        Some((_, path, _)) => path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_else(|| "_".to_string()),
        None => return,
    };
    im.trait_ = None;
    for ii in &mut im.items {
        if let ImplItem::Fn(f) = ii {
            let new_name = format_ident!("{}_{}", trait_prefix, f.sig.ident);
            f.sig.ident = new_name;
        }
    }
}

/// Structural check only: caller must still confirm the type is in-block.
pub fn self_ty_supports_inherent_impl(ty: &Type) -> bool {
    match ty {
        Type::Path(tp) => {
            if tp.qself.is_some() {
                return false;
            }
            if tp.path.leading_colon.is_some() {
                return false;
            }
            if tp.path.segments.is_empty() {
                return false;
            }
            // multi-segment paths are treated as external
            if tp.path.segments.len() > 1 {
                let head = tp.path.segments[0].ident.to_string();
                if matches!(head.as_str(), "core" | "std" | "alloc") {
                    return false;
                }
                return false;
            }
            let name = tp.path.segments[0].ident.to_string();
            !matches!(
                name.as_str(),
                "u8" | "u16"
                    | "u32"
                    | "u64"
                    | "u128"
                    | "usize"
                    | "i8"
                    | "i16"
                    | "i32"
                    | "i64"
                    | "i128"
                    | "isize"
                    | "f32"
                    | "f64"
                    | "bool"
                    | "char"
                    | "str"
                    // orphan rule
                    | "String"
                    | "Vec"
                    | "Option"
                    | "Result"
                    | "HashMap"
                    | "HashSet"
            )
        }
        _ => false,
    }
}

/// Lifts a trait method to a free fn `<Trait>_<method>(__vcheck_self, ..)` when Self can't host an inherent impl.
pub fn lift_trait_method_to_free_fn(
    impl_generics: &verus_syn::Generics,
    self_ty: &Type,
    trait_prefix: &str,
    method: &verus_syn::ImplItemFn,
) -> Option<verus_syn::ItemFn> {
    use verus_syn::token::Paren;
    use verus_syn::{FnArg, FnArgKind, FnMode, ModeExec, Pat, PatType, Token};
    let synth_self_name: Ident = Ident::new("__vcheck_self", proc_macro2::Span::call_site());

    let mut new_sig = method.sig.clone();
    new_sig.ident = format_ident!("{}_{}", trait_prefix, new_sig.ident);
    let mut new_inputs: verus_syn::punctuated::Punctuated<FnArg, Token![,]> =
        verus_syn::punctuated::Punctuated::new();
    for arg in new_sig.inputs.iter() {
        match &arg.kind {
            FnArgKind::Receiver(rcv) => {
                let recv_ty: Type = if let Some((_amp, lt)) = &rcv.reference {
                    // keep explicit lifetimes, else rustc wants one when the return borrows `self`
                    match (lt, rcv.mutability.is_some()) {
                        (Some(lt), true) => verus_syn::parse_quote! { &#lt mut #self_ty },
                        (Some(lt), false) => verus_syn::parse_quote! { &#lt #self_ty },
                        (None, true) => verus_syn::parse_quote! { &mut #self_ty },
                        (None, false) => verus_syn::parse_quote! { &#self_ty },
                    }
                } else {
                    self_ty.clone()
                };
                let pat: Pat = verus_syn::parse_quote! { #synth_self_name };
                new_inputs.push(FnArg {
                    kind: FnArgKind::Typed(PatType {
                        attrs: Vec::new(),
                        pat: Box::new(pat),
                        colon_token: Token![:](rcv.self_token.span),
                        ty: Box::new(recv_ty),
                    }),
                    tracked: None,
                });
            }
            FnArgKind::Typed(_) => {
                new_inputs.push(arg.clone());
            }
        }
    }
    new_sig.inputs = new_inputs;

    // `Self` is illegal in a free fn; substitute the impl's full self type.
    struct ReplaceSelfType<'a> {
        self_ty: &'a Type,
    }
    impl verus_syn::visit_mut::VisitMut for ReplaceSelfType<'_> {
        fn visit_type_mut(&mut self, ty: &mut Type) {
            let is_bare_self = matches!(
                ty,
                Type::Path(tp)
                    if tp.qself.is_none()
                        && tp.path.leading_colon.is_none()
                        && tp.path.segments.len() == 1
                        && tp.path.segments[0].ident == "Self"
            );
            if is_bare_self {
                *ty = self.self_ty.clone();
                return;
            }
            verus_syn::visit_mut::visit_type_mut(self, ty);
        }
    }
    let mut replace_self_type = ReplaceSelfType { self_ty };
    verus_syn::visit_mut::VisitMut::visit_signature_mut(&mut replace_self_type, &mut new_sig);

    let mut merged_generics = impl_generics.clone();
    for p in new_sig.generics.params.iter() {
        merged_generics.params.push(p.clone());
    }
    if let Some(wc) = &new_sig.generics.where_clause {
        match &mut merged_generics.where_clause {
            Some(existing) => {
                for pred in wc.predicates.iter() {
                    existing.predicates.push(pred.clone());
                }
            }
            None => {
                merged_generics.where_clause = Some(wc.clone());
            }
        }
    }
    new_sig.generics = merged_generics;

    new_sig.fn_token = Token![fn](proc_macro2::Span::call_site());
    if !matches!(new_sig.mode, FnMode::Exec(..)) {
        new_sig.mode = FnMode::Exec(ModeExec {
            exec_token: Token![exec](proc_macro2::Span::call_site()),
        });
    }

    let block = &method.block;
    let body_tokens = replace_self_tokens(quote! { #block }, &synth_self_name);
    let new_block: verus_syn::Block = match verus_syn::parse2(body_tokens) {
        Ok(b) => b,
        Err(_) => return None,
    };

    fn rewrite_specification_self(spec: &mut verus_syn::Specification, replacement: &Ident) {
        for e in spec.exprs.iter_mut() {
            let toks = quote! { #e };
            let rewritten = replace_self_tokens(toks, replacement);
            if let Ok(new_e) = verus_syn::parse2::<Expr>(rewritten) {
                *e = new_e;
            }
        }
    }
    if let Some(req) = &mut new_sig.spec.requires {
        rewrite_specification_self(&mut req.exprs, &synth_self_name);
    }
    if let Some(ens) = &mut new_sig.spec.ensures {
        rewrite_specification_self(&mut ens.exprs, &synth_self_name);
    }
    if let Some(ret) = &mut new_sig.spec.returns {
        rewrite_specification_self(&mut ret.exprs, &synth_self_name);
    }

    let mut new_attrs = method.attrs.clone();
    let has_external_body = new_attrs.iter().any(|a| {
        let p = a.path();
        p.segments.len() == 2
            && p.segments[0].ident == "verifier"
            && p.segments[1].ident == "external_body"
    });
    if !has_external_body {
        let ext: Attribute = verus_syn::parse_quote! { #[verifier::external_body] };
        new_attrs.push(ext);
    }
    // mangled `<Trait>_<method>` names are not snake case
    let allow_naming: Attribute = verus_syn::parse_quote! { #[allow(non_snake_case)] };
    new_attrs.push(allow_naming);
    let _ = Paren::default();
    Some(verus_syn::ItemFn {
        attrs: new_attrs,
        vis: method.vis.clone(),
        sig: new_sig,
        block: Box::new(new_block),
        semi_token: None,
    })
}
