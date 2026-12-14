//! Trusted exec twins for spec fns defined outside the current `verus!` block; test-only, never verified.

use proc_macro2::TokenStream as TokenStream2;
use quote::quote;
use verus_syn::parse::{Parse, ParseStream};
use verus_syn::{Error, FnArgKind, Ident, ItemFn, ReturnType};

pub struct ExternalProvide {
    pub fns: Vec<ItemFn>,
}

impl Parse for ExternalProvide {
    fn parse(input: ParseStream) -> verus_syn::parse::Result<ExternalProvide> {
        let mut fns = Vec::new();
        while !input.is_empty() {
            fns.push(input.parse::<ItemFn>()?);
        }
        Ok(ExternalProvide { fns })
    }
}

/// Names that the `#[vcheck]` pass treats as resolved, harness-renamable spec fns.
pub fn provided_names(tokens: TokenStream2) -> Vec<String> {
    match verus_syn::parse2::<ExternalProvide>(tokens) {
        Ok(p) => p.fns.iter().map(|f| f.sig.ident.to_string()).collect(),
        Err(_) => Vec::new(),
    }
}

/// Mirrors the engine's in-block companion types so harness calls type-check either way.
fn emit_one(f: &ItemFn) -> Result<TokenStream2, Error> {
    if let Some(recv) = f.sig.inputs.iter().find_map(|p| match &p.kind {
        FnArgKind::Receiver(r) => Some(r),
        _ => None,
    }) {
        return Err(Error::new_spanned(
            recv,
            "external_vcheck_provide! supports only free functions (no `self` receiver); \
             a method on an external type should be provided as a free fn taking the \
             receiver explicitly",
        ));
    }

    let spec_name = &f.sig.ident;
    let exec_name = Ident::new(&format!("exec_{spec_name}"), spec_name.span());

    // `__vcheck_int` ops are euclidean, matching Verus `int` semantics.
    fn is_int_nat(ty: &verus_syn::Type) -> bool {
        if let verus_syn::Type::Path(tp) = ty {
            if tp.qself.is_none() && tp.path.segments.len() == 1 {
                let n = tp.path.segments[0].ident.to_string();
                return n == "int" || n == "nat";
            }
        }
        false
    }

    let mut params: Vec<TokenStream2> = Vec::new();
    // Accept `IntoSpecInt` since call sites may pass stripped `as int` primitives.
    let mut int_param_lifts: Vec<TokenStream2> = Vec::new();
    for input in &f.sig.inputs {
        if let FnArgKind::Typed(pt) = &input.kind {
            let pat = &pt.pat;
            if is_int_nat(&pt.ty) {
                params.push(quote! { #pat: impl ::verus_spec_check::__vcheck_int::IntoSpecInt });
                int_param_lifts.push(quote! {
                    let #pat: ::verus_spec_check::SpecInt = ::verus_spec_check::__vcheck_int::lift(#pat);
                });
                continue;
            }
            let ty = &pt.ty;
            params.push(quote! { #pat: ::verus_spec_check_vstd_ext::exec_spec_type!(ref #ty) });
        }
    }

    let ret = match &f.sig.output {
        ReturnType::Default => quote! { () },
        ReturnType::Type(_, _, _, ty) => {
            if is_int_nat(ty) {
                quote! { ::verus_spec_check::SpecInt }
            } else {
                quote! { ::verus_spec_check_vstd_ext::exec_spec_type!(#ty) }
            }
        }
    };

    let body = &f.block;

    Ok(quote! {
        #[allow(dead_code)]
        #[allow(unused_variables)]
        fn #exec_name(#(#params),*) -> #ret {
            #(#int_param_lifts)*
            #body
        }
    })
}

/// Lets the contract rewriter route uses of these results through `__vcheck_int`.
pub fn int_returning_names(tokens: TokenStream2) -> Vec<String> {
    fn is_int_nat(ty: &verus_syn::Type) -> bool {
        if let verus_syn::Type::Path(tp) = ty {
            if tp.qself.is_none() && tp.path.segments.len() == 1 {
                let n = tp.path.segments[0].ident.to_string();
                return n == "int" || n == "nat";
            }
        }
        false
    }
    match verus_syn::parse2::<ExternalProvide>(tokens) {
        Ok(p) => p
            .fns
            .iter()
            .filter(|f| match &f.sig.output {
                ReturnType::Type(_, _, _, ty) => is_int_nat(ty),
                ReturnType::Default => false,
            })
            .map(|f| f.sig.ident.to_string())
            .collect(),
        Err(_) => Vec::new(),
    }
}

/// Output goes inside the `#[cfg(test)]` harness module, so no `super::` is needed.
pub fn emit_companions(tokens: TokenStream2) -> Result<TokenStream2, Error> {
    let parsed = verus_syn::parse2::<ExternalProvide>(tokens)?;
    let mut out = TokenStream2::new();
    for f in &parsed.fns {
        out.extend(emit_one(f)?);
    }
    Ok(out)
}
