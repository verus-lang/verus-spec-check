//! Implementation of `verus_spec_check_unverified!` and `verus_spec_check_verified!`.
//!
//! Given spec fns, user types, and exec fns with `requires`/`ensures`, emits:
//!
//! 1. A `verus! { ... }` block with the user's items unchanged, so Verus still verifies them.
//! 2. An `exec_spec_unverified!`/`_verified!` engine block compiling each reachable spec fn and
//!    user type into its `Exec*` counterpart, plus synthetic spec fns lifted from inline
//!    `forall`/`exists`. User types with exec-only fields (exec records) skip it and model themselves.
//! 3. `VcheckStrategy` (and, for bolero, `VcheckGen`) impls sampling each user type.
//! 4. A `#[cfg(test)] mod __verus_spec_check_<id>` with one harness per contract-bearing exec fn:
//!    sample params, `prop_assume!` the requires, call the fn, `prop_assert!` the ensures.

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};

use proc_macro2::{Span, TokenStream as TokenStream2};
type TokenStream = proc_macro2::TokenStream;
use quote::{format_ident, quote, quote_spanned};
use verus_syn::parse::{Parse, ParseStream};
use verus_syn::visit::Visit;
use verus_syn::visit_mut::VisitMut;
use verus_syn::{
    Error, Expr, ExprCall, ExprMethodCall, ExprPath, ExprUnary, Fields, FnArgKind, FnMode,
    GenericArgument, Ident, Item, ItemEnum, ItemFn, ItemImpl, ItemStruct, Pat, PatType,
    PathArguments, ReturnType, Type, UnOp,
};

// Aliases keep `crate::<name>::*` paths resolving after the split from `verus_spec_check_engine`.
use verus_spec_check_assert as vcheck_assert;
use verus_spec_check_attr as vcheck_attr;
use verus_spec_check_external_provide as external_vcheck_provide;
use verus_spec_check_instrument as vcheck_instrument;
use verus_spec_check_mutator as vcheck_mutator;
use verus_spec_check_syntax::syntax;

mod audit;
mod bolero_emit;
mod classify;
mod concretize;
mod contract_rewriter;
mod cov_fuzz_emit;
mod cov_mutate_emit;
mod exec_record;
mod expand;
mod expr_utils;
mod harness_emit;
mod inline_assert_emit;
mod inline_quant;
mod param_shape;
mod render;
mod resource;
mod strategy_emit;

pub use audit::*;
pub use bolero_emit::*;
pub use classify::*;
pub use concretize::*;
pub use contract_rewriter::*;
pub use cov_fuzz_emit::*;
pub use cov_mutate_emit::*;
pub use exec_record::*;
pub use expand::*;
pub use expr_utils::*;
pub use harness_emit::*;
pub use inline_assert_emit::*;
pub use inline_quant::*;
pub use param_shape::*;
pub use render::*;
pub use resource::*;
pub use strategy_emit::*;
