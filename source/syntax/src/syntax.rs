//! `Vstd` resolver forked from Verus `builtin_macros/src/syntax.rs`.

use proc_macro2::Span;
use proc_macro2::TokenStream;
use quote::quote_spanned;
use quote::ToTokens;

use crate::vstd_kind::{vstd_kind, VstdKind};

/// Token-level placeholder that resolves to `vstd`'s path prefix.
pub struct Vstd(pub Span);

impl ToTokens for Vstd {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        // NoVstd is an error, but emit `::vstd` and let rustc complain.
        let toks = match vstd_kind() {
            VstdKind::IsVstd => quote_spanned! { self.0 => crate },
            VstdKind::NoVstd => quote_spanned! { self.0 => ::vstd },
            VstdKind::Imported => quote_spanned! { self.0 => ::vstd },
            VstdKind::IsCore => quote_spanned! { self.0 => crate::vstd },
            VstdKind::ImportedViaCore => quote_spanned! { self.0 => ::core::vstd },
        };
        tokens.extend(toks);
    }
}

/// `quote!{}` wrapper binding the given ident to the resolved `vstd` prefix (forked from Verus).
#[macro_export]
macro_rules! quote_vstd {
    ($b:ident => $($tt:tt)*) => {
        {
            let sp = ::proc_macro2::Span::call_site();
            let $b = $crate::syntax::Vstd(sp);
            ::quote::quote!{ $($tt)* }
        }
    }
}
