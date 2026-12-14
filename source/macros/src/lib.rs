//! Proc-macro face of the engine; split out because proc-macro crates cannot export plain fns. Attributes are pass-through markers consumed by Verus's preprocessing.

use proc_macro::TokenStream;

#[proc_macro]
pub fn verus_spec_check_unverified(input: TokenStream) -> TokenStream {
    verus_spec_check_engine::expand_verus_spec_check(input.into(), /*verified=*/ false).into()
}

#[proc_macro]
pub fn verus_spec_check_verified(input: TokenStream) -> TokenStream {
    verus_spec_check_engine::expand_verus_spec_check(input.into(), /*verified=*/ true).into()
}

#[proc_macro]
pub fn external_vcheck_provide(_input: TokenStream) -> TokenStream {
    verus_spec_check_engine::compile_error_external_vcheck_provide().into()
}

#[proc_macro_attribute]
pub fn vcheck(_args: TokenStream, input: TokenStream) -> TokenStream {
    input
}

#[proc_macro_attribute]
pub fn vcheck_provide(_args: TokenStream, input: TokenStream) -> TokenStream {
    input
}

/// Marks an `uninterp spec fn view(x: &T)` as the executable view of an opaque `T: VcheckConcretize`.
#[proc_macro_attribute]
pub fn vcheck_view(_args: TokenStream, input: TokenStream) -> TokenStream {
    input
}

#[proc_macro_attribute]
pub fn vcheck_cov_mutate(_args: TokenStream, input: TokenStream) -> TokenStream {
    input
}

#[proc_macro_attribute]
pub fn vcheck_cov_fuzz(_args: TokenStream, input: TokenStream) -> TokenStream {
    input
}
