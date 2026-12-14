//! Stable facade over the vcheck engine crates, so Verus's contrib pipeline
//! can drive the folding pass without depending on a proc-macro crate.

use proc_macro2::TokenStream;

pub use verus_spec_check_expand::pretty_tokens;
pub use verus_spec_check_syntax::vstd_kind;

/// Whole-block folding pass invoked from Verus's `contrib_preprocess_items`.
pub fn vcheck_provide_preprocess(items: &mut Vec<verus_syn::Item>) {
    verus_spec_check_attr::vcheck_provide_preprocess(items);
}

pub fn expand_verus_spec_check(input: TokenStream, verified: bool) -> TokenStream {
    verus_spec_check_expand::expand(input, verified)
}

/// Diagnostic for `external_vcheck_provide!` used outside `verus!{}`.
pub fn compile_error_external_vcheck_provide() -> TokenStream {
    let msg = "external_vcheck_provide! must be used inside a `verus! { ... }` block, \
               alongside the `#[vcheck]` function whose contract references the provided \
               spec fn(s); it is consumed by the #[vcheck] preprocessing pass and has no \
               effect on its own";
    quote::quote! { compile_error!(#msg); }
}
