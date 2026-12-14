//! `#[vcheck_view]` / `VcheckConcretize` registry
//!
//! A `#[vcheck_view]`-marked `uninterp spec fn view(x: &T) -> nat/int` declares
//! that `T` is an opaque type with a developer-supplied `VcheckConcretize` impl.
//! The engine samples `T` by injecting a sampled `<T as VcheckConcretize>::Sample`
//! and evaluates `view(x)` via `<T>::vcheck_realize(x)`. The registry is populated
//! per-expansion by scanning the folded block; proc-macro expansion is single-
//! threaded per invocation, so a thread-local avoids threading a second set
//! through the ~40 `classify_*` call sites.

use super::*;

/// Recipe from `#[vcheck_view(..)]`; stored as strings so the thread-local holds no `Span`s.
#[derive(Clone)]
pub struct ConcretizeInfo {
    pub sample: String,
    /// `None` defaults to `<Opaque as From<Sample>>::from`.
    pub inject: Option<String>,
    /// `None` defaults to `__vcheck_int::from_display`.
    pub realize: Option<String>,
}

impl ConcretizeInfo {
    pub fn inject_expr(&self, subject: &Ident) -> Expr {
        match &self.inject {
            Some(s) => parse_concretize_path(s),
            None => {
                let sample = parse_concretize_type(&self.sample);
                verus_syn::parse_quote! {
                    <#subject as ::core::convert::From<#sample>>::from
                }
            }
        }
    }

    fn realize_expr(&self) -> Expr {
        match &self.realize {
            Some(s) => parse_concretize_path(s),
            None => verus_syn::parse_quote! { ::verus_spec_check::__vcheck_int::from_display },
        }
    }
}

thread_local! {
    static VIEW_FNS: std::cell::RefCell<HashMap<String, String>> =
        std::cell::RefCell::new(HashMap::new());
    static CONCRETIZE_TYPES: std::cell::RefCell<HashMap<String, ConcretizeInfo>> =
        std::cell::RefCell::new(HashMap::new());
}

pub fn reset_concretize_registry() {
    VIEW_FNS.with(|v| v.borrow_mut().clear());
    CONCRETIZE_TYPES.with(|c| c.borrow_mut().clear());
    INT_RETURNING_PROVIDED.with(|s| s.borrow_mut().clear());
}

thread_local! {
    /// `external_vcheck_provide!` twins returning `int`/`nat`, whose companions return `SpecInt`.
    static INT_RETURNING_PROVIDED: std::cell::RefCell<std::collections::HashSet<String>> =
        std::cell::RefCell::new(std::collections::HashSet::new());
}

pub fn register_int_returning_provided(name: String) {
    INT_RETURNING_PROVIDED.with(|s| {
        s.borrow_mut().insert(name);
    });
}

pub fn int_returning_provided_registry() -> std::collections::HashSet<String> {
    INT_RETURNING_PROVIDED.with(|s| s.borrow().clone())
}

pub fn register_view_fn(view_name: String, subject_type: String, info: ConcretizeInfo) {
    VIEW_FNS.with(|v| {
        v.borrow_mut().insert(view_name, subject_type.clone());
    });
    CONCRETIZE_TYPES.with(|c| {
        c.borrow_mut().insert(subject_type, info);
    });
}

pub fn is_view_fn(name: &str) -> bool {
    VIEW_FNS.with(|v| v.borrow().contains_key(name))
}

pub fn is_concretize_type(name: &str) -> bool {
    CONCRETIZE_TYPES.with(|c| c.borrow().contains_key(name))
}

pub fn concretize_info(type_name: &str) -> Option<ConcretizeInfo> {
    CONCRETIZE_TYPES.with(|c| c.borrow().get(type_name).cloned())
}

pub fn view_realize_expr(view_name: &str) -> Option<Expr> {
    let subject = VIEW_FNS.with(|v| v.borrow().get(view_name).cloned())?;
    concretize_info(&subject).map(|i| i.realize_expr())
}

pub fn parse_concretize_type(s: &str) -> Type {
    verus_syn::parse_str::<Type>(s).unwrap_or_else(|_| verus_syn::parse_quote! { () })
}

pub fn parse_concretize_path(s: &str) -> Expr {
    verus_syn::parse_str::<Expr>(s).unwrap_or_else(|_| verus_syn::parse_quote! { compile_error!() })
}

pub fn attr_is_ident(attr: &verus_syn::Attribute, name: &str) -> bool {
    attr.path().segments.len() == 1 && attr.path().segments[0].ident == name
}

pub fn view_fn_subject_type(sig: &verus_syn::Signature) -> Option<String> {
    let first = sig.inputs.iter().next()?;
    let ty: &Type = match &first.kind {
        FnArgKind::Typed(pt) => pt.ty.as_ref(),
        FnArgKind::Receiver(_) => return None,
    };
    let inner: &Type = match ty {
        Type::Reference(r) => r.elem.as_ref(),
        other => other,
    };
    if let Type::Path(tp) = inner {
        if tp.qself.is_none() {
            return tp.path.segments.last().map(|s| s.ident.to_string());
        }
    }
    None
}

pub fn parse_vcheck_view_attr(attr: &verus_syn::Attribute) -> Option<ConcretizeInfo> {
    use verus_syn::punctuated::Punctuated;
    use verus_syn::{Expr as SynExpr, ExprAssign, Token};
    let list = match &attr.meta {
        verus_syn::Meta::List(l) => l,
        _ => return None,
    };
    let assigns: Punctuated<SynExpr, Token![,]> =
        list.parse_args_with(Punctuated::parse_terminated).ok()?;
    let (mut sample, mut inject, mut realize) = (None, None, None);
    for a in assigns {
        if let SynExpr::Assign(ExprAssign { left, right, .. }) = a {
            let key = match left.as_ref() {
                SynExpr::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
                _ => None,
            }?;
            // Quoted values allow types that do not parse as expressions.
            let val = match right.as_ref() {
                SynExpr::Lit(l) => {
                    if let verus_syn::Lit::Str(s) = &l.lit {
                        s.value()
                    } else {
                        quote! { #right }.to_string().replace(' ', "")
                    }
                }
                _ => quote! { #right }.to_string().replace(' ', ""),
            };
            match key.as_str() {
                "sample" => sample = Some(val),
                "inject" => inject = Some(val),
                "realize" => realize = Some(val),
                _ => {}
            }
        }
    }
    Some(ConcretizeInfo {
        sample: sample?,
        inject,
        realize,
    })
}
