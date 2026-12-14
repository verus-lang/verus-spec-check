//! `#[vcheck_provide]` / `#[vcheck]` preprocessing, run as a whole-`Vec<Item>` pass so it sees siblings in one `verus!` block.
//! Out-of-block dependencies are referenced by trait; a missing `#[vcheck_provide]` surfaces as an `on_unimplemented` error.

use proc_macro2::TokenStream as TokenStream2;
use quote::{format_ident, quote};
use std::collections::{HashMap, HashSet};
use verus_syn::spanned::Spanned;
use verus_syn::visit::Visit;
use verus_syn::visit_mut::VisitMut;
use verus_syn::{
    Attribute, Expr, ExprPath, FnMode, GenericArgument, GenericParam, Generics, Ident, ImplItem,
    Item, ItemFn, Meta, PathArguments, Type, UseTree,
};

// Aliases so module bodies' `crate::<name>::*` paths resolve
use verus_spec_check_assert as vcheck_assert;
use verus_spec_check_external_provide as external_vcheck_provide;
use verus_spec_check_syntax::vstd_kind;

mod attr_helpers;
mod closure;
mod config;
mod impl_lift;
mod index;
mod pass;
mod refs;
mod subst;
mod wrapper_synth;

pub use attr_helpers::*;
pub use closure::*;
pub use config::*;
pub use impl_lift::*;
pub use index::*;
pub use pass::*;
pub use refs::*;
pub use subst::*;
pub use wrapper_synth::*;
