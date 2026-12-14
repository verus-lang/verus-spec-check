//! Sampled predicate family for higher-order contracts (`call_requires` / `call_ensures`).
//! Stateful kinds lower `call_ensures` to trace membership and expose specs that over-assume determinism.

use std::cell::RefCell;
use std::fmt::Debug;
use std::hash::Hash;

use proptest::collection::hash_set;
use proptest::prelude::*;
use proptest::strategy::BoxedStrategy;

use crate::{VcheckStrategy, DEFAULT_COLLECTION_MAX};

#[derive(Clone, Debug)]
pub enum PredKind<T> {
    Membership {
        set: std::collections::HashSet<T>,
    /// `true` means "NOT in set".
        negate: bool,
    },
    /// True for the first `budget` calls; nondeterministic in effect, legal under `Fn`.
    Budget { budget: usize },
}

#[derive(Debug)]
pub struct VcheckPred<T> {
    kind: PredKind<T>,
    calls: RefCell<usize>,
    trace: RefCell<Vec<(T, bool)>>,
}

impl<T: Clone> Clone for VcheckPred<T> {
    fn clone(&self) -> Self {
        // Fresh state; harnesses clone once before any calls.
        VcheckPred {
            kind: self.kind.clone(),
            calls: RefCell::new(0),
            trace: RefCell::new(Vec::new()),
        }
    }
}

impl<T: Eq + Hash + Clone> VcheckPred<T> {
    pub fn new(kind: PredKind<T>) -> Self {
        VcheckPred {
            kind,
            calls: RefCell::new(0),
            trace: RefCell::new(Vec::new()),
        }
    }

    pub fn is_pure(&self) -> bool {
        matches!(self.kind, PredKind::Membership { .. })
    }

    /// For stateful kinds this peeks the next call's decision; use [`Self::models`] for contracts.
    pub fn eval(&self, x: &T) -> bool {
        match &self.kind {
            PredKind::Membership { set, negate } => set.contains(x) ^ negate,
            PredKind::Budget { budget } => *self.calls.borrow() < *budget,
        }
    }

    pub fn call(&self, x: &T) -> bool {
        let r = match &self.kind {
            PredKind::Membership { set, negate } => set.contains(x) ^ negate,
            PredKind::Budget { budget } => {
                let mut c = self.calls.borrow_mut();
                *c += 1;
                *c <= *budget
            }
        };
        self.trace.borrow_mut().push((x.clone(), r));
        r
    }

    /// Stateful kinds use trace membership: a positive `call_ensures` fact can only come from an actual call.
    pub fn models(&self, x: &T, ret: bool) -> bool {
        match &self.kind {
            PredKind::Membership { .. } => ret == self.eval(x),
            PredKind::Budget { .. } => self
                .trace
                .borrow()
                .iter()
                .any(|(tx, tr)| tx == x && *tr == ret),
        }
    }

    /// The sampled family is total.
    pub fn requires(&self, _x: &T) -> bool {
        true
    }
}

impl<T> VcheckPred<T>
where
    T: VcheckStrategy + Eq + Hash + Clone + Debug + 'static,
    <T as VcheckStrategy>::Strategy: 'static,
{
    fn kind_strategy() -> BoxedStrategy<PredKind<T>> {
        prop_oneof![
            3 => (
                hash_set(T::vcheck_strategy(), 0..DEFAULT_COLLECTION_MAX),
                any::<bool>()
            )
                .prop_map(|(set, negate)| PredKind::Membership { set, negate }),
            // Small budgets so state flips mid-iteration.
            2 => (0usize..8).prop_map(|budget| PredKind::Budget { budget }),
        ]
        .boxed()
    }
}

impl<T> VcheckStrategy for VcheckPred<T>
where
    T: VcheckStrategy + Eq + Hash + Clone + Debug + 'static,
    <T as VcheckStrategy>::Strategy: 'static,
{
    type Strategy = BoxedStrategy<VcheckPred<T>>;
    fn vcheck_strategy() -> Self::Strategy {
        Self::kind_strategy().prop_map(VcheckPred::new).boxed()
    }
}

impl<A, B> VcheckStrategy for (A, B)
where
    A: VcheckStrategy + Debug + 'static,
    B: VcheckStrategy + Debug + 'static,
    <A as VcheckStrategy>::Strategy: 'static,
    <B as VcheckStrategy>::Strategy: 'static,
{
    type Strategy = BoxedStrategy<(A, B)>;
    fn vcheck_strategy() -> Self::Strategy {
        (A::vcheck_strategy(), B::vcheck_strategy()).boxed()
    }
}
