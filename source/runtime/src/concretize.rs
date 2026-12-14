//! `VcheckConcretize`: developer-supplied bridge for specs over opaque types with `uninterp` views.
//! The engine samples `Sample`, injects it, runs the op, and rewrites the view fn to `vcheck_realize`.

use crate::spec_int::SpecInt;

pub trait VcheckConcretize: Sized {
    /// Backend generator bound is enforced at the emitted call site to keep this trait backend-agnostic.
    type Sample: Clone + core::fmt::Debug;

    fn vcheck_inject(sample: Self::Sample) -> Self;

    /// Executable meaning of the `#[vcheck_view]` spec fn, unbounded so contract arithmetic cannot overflow.
    fn vcheck_realize(&self) -> SpecInt;
}
