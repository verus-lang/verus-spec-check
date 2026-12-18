//! Runtime support for the vcheck macro-generated harnesses.
//! Intentionally minimal: should only depend on vcheck crates.

use std::collections::{HashMap, HashSet};
use std::fmt::Debug;
use std::hash::Hash;

use proptest::collection::{hash_map, hash_set, vec};
use proptest::prelude::any;
use proptest::strategy::{BoxedStrategy, Strategy};

// Re-exported so harness crates need no separate proptest/bolero dev-dependency.
pub use proptest;

#[cfg(feature = "bolero")]
pub use bolero;

#[cfg(feature = "bolero")]
pub use bolero_generator;

#[cfg(feature = "bolero")]
pub mod bolero_gen;

#[cfg(feature = "bolero")]
pub use bolero_gen::{vcheck_gen, VcheckGen};

pub const DEFAULT_COLLECTION_MAX: usize = 16;

pub mod pred;
pub use pred::{VcheckPred, PredKind};

pub mod cov_mutate;

#[cfg(not(kani))]
pub mod kani_orch;

pub mod cov_fuzz;
mod cov_fuzz_ext;
mod cov_mir;

#[cfg(not(kani))]
pub mod spec_int;
#[cfg(kani)]
#[path = "spec_int_kani.rs"]
pub mod spec_int; // i128 under kani: CBMC cannot unwind BigInt's heap loops

#[doc(hidden)]
pub use spec_int as __vcheck_int;
pub mod spec_real;

#[doc(hidden)]
pub use spec_real as __vcheck_real;

pub mod concretize;
pub use concretize::VcheckConcretize;

pub use spec_int::SpecInt;

pub use spec_real::SpecReal;

/// Per-param value source for proptest harnesses; cross-file user types need `#[vcheck_provide]`.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not set up for property-based testing",
    label = "no `VcheckStrategy` for `{Self}`",
    note = "add `#[vcheck_provide]` to the definition of `{Self}` (and its spec fns) so \
            verus_spec_check can try to generate a proptest strategy and exec companion for it",
    note = "if `{Self}` is defined in this same `verus!` block as the `#[vcheck]` function, \
            this is generated automatically; across files/modules each type must be \
            marked `#[vcheck_provide]` at its own definition site"
)]
pub trait VcheckStrategy: Sized {
    type Strategy: Strategy<Value = Self>;
    fn vcheck_strategy() -> Self::Strategy;
}

pub fn vcheck_strategy<T: VcheckStrategy>() -> T::Strategy {
    T::vcheck_strategy()
}

// Generated at `#[vcheck_provide]` and resolved by trait lookup, which is what makes cross-file types work.
#[diagnostic::on_unimplemented(
    message = "`{Self}` has no exec model for property-based testing",
    label = "no `ToExecModel` for `{Self}`",
    note = "add `#[vcheck_provide]` to the definition of `{Self}` so verus_spec_check can generate \
            its exec-model conversion"
)]
pub trait ToExecModel {
    type Exec;
    fn to_exec_model(&self) -> Self::Exec;
}

// Exists only so a missing `#[vcheck_provide]` reports a clear trait-bound error, not "method not found".
#[diagnostic::on_unimplemented(
    message = "the spec fns of `{Self}` have no runnable companions for property-based testing",
    label = "no `VcheckSpecCompanion` for `{Self}`",
    note = "add `#[vcheck_provide]` to the definition of `{Self}` (and its spec fns) so \
            verus_spec_check can generate runnable companions used to evaluate contracts"
)]
pub trait VcheckSpecCompanion {
    const PROVIDED: () = ();
}

// Edge-biased: uniform `any::<T>()` rarely hits MIN / MAX / 0 / 1 / -1 for wide types.
macro_rules! impl_int_with_edges {
    ($($t:ty),* $(,)?) => {
        $(
            impl VcheckStrategy for $t {
                type Strategy = BoxedStrategy<$t>;
                fn vcheck_strategy() -> Self::Strategy {
                    use proptest::prelude::Just;
                    use proptest::prop_oneof;
                    prop_oneof![
                        2 => Just(<$t>::MIN),
                        2 => Just(<$t>::MAX),
                        2 => Just(0 as $t),
                        2 => Just(1 as $t),
                        2 => Just(<$t>::MAX.saturating_sub(1)),
                        14 => any::<$t>(),
                    ].boxed()
                }
            }
        )*
    };
}

macro_rules! impl_signed_with_edges {
    ($($t:ty),* $(,)?) => {
        $(
            impl VcheckStrategy for $t {
                type Strategy = BoxedStrategy<$t>;
                fn vcheck_strategy() -> Self::Strategy {
                    use proptest::prelude::Just;
                    use proptest::prop_oneof;
                    prop_oneof![
                        4 => Just(<$t>::MIN),
                        2 => Just(<$t>::MAX),
                        2 => Just(0 as $t),
                        2 => Just(1 as $t),
                        4 => Just(-1 as $t),
                        2 => Just(<$t>::MAX.saturating_sub(1)),
                        2 => Just(<$t>::MIN.saturating_add(1)),
                        12 => any::<$t>(),
                    ].boxed()
                }
            }
        )*
    };
}

impl_int_with_edges!(u8, u16, u32, u64, u128, usize);
impl_signed_with_edges!(i8, i16, i32, i64, i128, isize);

impl VcheckStrategy for bool {
    type Strategy = BoxedStrategy<bool>;
    fn vcheck_strategy() -> Self::Strategy {
        any::<bool>().boxed()
    }
}

impl VcheckStrategy for char {
    type Strategy = BoxedStrategy<char>;
    fn vcheck_strategy() -> Self::Strategy {
        any::<char>().boxed()
    }
}

// `any::<f*>()` already covers NaN / inf / subnormals.
impl VcheckStrategy for f32 {
    type Strategy = BoxedStrategy<f32>;
    fn vcheck_strategy() -> Self::Strategy {
        any::<f32>().boxed()
    }
}
impl VcheckStrategy for f64 {
    type Strategy = BoxedStrategy<f64>;
    fn vcheck_strategy() -> Self::Strategy {
        any::<f64>().boxed()
    }
}

/// Enables `#[vcheck(T = ())]` containers, where `usize::MAX`-length vecs cost O(1) memory.
impl VcheckStrategy for () {
    type Strategy = BoxedStrategy<()>;
    fn vcheck_strategy() -> Self::Strategy {
        use proptest::prelude::Just;
        Just(()).boxed()
    }
}

/// Debug wrapper for sequence params: huge ZST vecs print as `[<zst>; len]` instead of forever.
pub struct VcheckSeqSample<C>(pub C);

pub trait VcheckSeqSampleFmt {
    fn fmt_bounded(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result;
}

impl<T: Debug> VcheckSeqSampleFmt for Vec<T> {
    fn fmt_bounded(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if std::mem::size_of::<T>() == 0 {
            return write!(f, "[<zst>; {}]", self.len());
        }
        Debug::fmt(self, f)
    }
}

impl<T: Debug> VcheckSeqSampleFmt for std::collections::VecDeque<T> {
    fn fmt_bounded(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if std::mem::size_of::<T>() == 0 {
            return write!(f, "[<zst>; {}]", self.len());
        }
        Debug::fmt(self, f)
    }
}

impl<C: VcheckSeqSampleFmt> Debug for VcheckSeqSample<C> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt_bounded(f)
    }
}

/// Seeded so a pair of ZST containers crosses `usize::MAX` combined length (append-overflow specs).
const ZST_BOUNDARY_LENS: [usize; 4] = [
    usize::MAX,
    usize::MAX - 1,
    usize::MAX / 2 + 1,
    DEFAULT_COLLECTION_MAX + 1,
];

/// Gates the O(1) ZST fast paths; element walks on `usize::MAX`-length containers would never finish.
#[inline]
fn is_zst_no_drop<T>() -> bool {
    std::mem::size_of::<T>() == 0 && !std::mem::needs_drop::<T>()
}

/// SAFETY: only for `is_zst_no_drop::<T>()`; ZST capacity is `usize::MAX` and the witness proves `T` is inhabited.
fn zst_vec_with_len<T>(_witness: T, len: usize) -> Vec<T> {
    debug_assert!(is_zst_no_drop::<T>());
    let mut out = Vec::new();
    unsafe { out.set_len(len) };
    out
}

impl<T: VcheckStrategy + Debug + 'static> VcheckStrategy for Vec<T>
where
    <T as VcheckStrategy>::Strategy: 'static,
{
    type Strategy = BoxedStrategy<Vec<T>>;
    fn vcheck_strategy() -> Self::Strategy {
        let small = vec(T::vcheck_strategy(), 0..=DEFAULT_COLLECTION_MAX).boxed();
        // Weighted toward boundary lengths so drawn pairs often cross `usize::MAX` combined.
        if std::mem::size_of::<T>() == 0 && !std::mem::needs_drop::<T>() {
            let boundary = (T::vcheck_strategy(), proptest::sample::select(&ZST_BOUNDARY_LENS[..]))
                .prop_map(|(witness, len)| zst_vec_with_len(witness, len))
                .boxed();
            return proptest::prop_oneof![1 => small, 1 => boundary].boxed();
        }
        small
    }
}

impl<T: VcheckStrategy + Debug + 'static> VcheckStrategy for std::collections::VecDeque<T>
where
    <T as VcheckStrategy>::Strategy: 'static,
{
    type Strategy = BoxedStrategy<std::collections::VecDeque<T>>;
    fn vcheck_strategy() -> Self::Strategy {
        // Via `Vec` to inherit the ZST boundary arm; `From<Vec>` reuses the buffer.
        <Vec<T> as VcheckStrategy>::vcheck_strategy()
            .prop_map(std::collections::VecDeque::from)
            .boxed()
    }
}

impl<T: VcheckStrategy + Debug + 'static> VcheckStrategy for Option<T>
where
    <T as VcheckStrategy>::Strategy: 'static,
{
    type Strategy = BoxedStrategy<Option<T>>;
    fn vcheck_strategy() -> Self::Strategy {
        proptest::option::of(T::vcheck_strategy()).boxed()
    }
}

impl<T, E> VcheckStrategy for Result<T, E>
where
    T: VcheckStrategy + Debug + 'static,
    E: VcheckStrategy + Debug + 'static,
    <T as VcheckStrategy>::Strategy: 'static,
    <E as VcheckStrategy>::Strategy: 'static,
{
    type Strategy = BoxedStrategy<Result<T, E>>;
    fn vcheck_strategy() -> Self::Strategy {
        proptest::prop_oneof![
            T::vcheck_strategy().prop_map(Ok),
            E::vcheck_strategy().prop_map(Err),
        ]
        .boxed()
    }
}

impl<K, V> VcheckStrategy for HashMap<K, V>
where
    K: VcheckStrategy + Eq + Hash + Debug + 'static,
    V: VcheckStrategy + Debug + 'static,
    <K as VcheckStrategy>::Strategy: 'static,
    <V as VcheckStrategy>::Strategy: 'static,
{
    type Strategy = BoxedStrategy<HashMap<K, V>>;
    fn vcheck_strategy() -> Self::Strategy {
        hash_map(
            K::vcheck_strategy(),
            V::vcheck_strategy(),
            0..=DEFAULT_COLLECTION_MAX,
        )
        .boxed()
    }
}

impl<T> VcheckStrategy for HashSet<T>
where
    T: VcheckStrategy + Eq + Hash + Debug + 'static,
    <T as VcheckStrategy>::Strategy: 'static,
{
    type Strategy = BoxedStrategy<HashSet<T>>;
    fn vcheck_strategy() -> Self::Strategy {
        hash_set(T::vcheck_strategy(), 0..=DEFAULT_COLLECTION_MAX).boxed()
    }
}

impl<K, V> VcheckStrategy for std::collections::BTreeMap<K, V>
where
    K: VcheckStrategy + Ord + Debug + 'static,
    V: VcheckStrategy + Debug + 'static,
    <K as VcheckStrategy>::Strategy: 'static,
    <V as VcheckStrategy>::Strategy: 'static,
{
    type Strategy = BoxedStrategy<std::collections::BTreeMap<K, V>>;
    fn vcheck_strategy() -> Self::Strategy {
        proptest::collection::btree_map(
            K::vcheck_strategy(),
            V::vcheck_strategy(),
            0..=DEFAULT_COLLECTION_MAX,
        )
        .boxed()
    }
}

impl<T> VcheckStrategy for std::collections::BTreeSet<T>
where
    T: VcheckStrategy + Ord + Debug + 'static,
    <T as VcheckStrategy>::Strategy: 'static,
{
    type Strategy = BoxedStrategy<std::collections::BTreeSet<T>>;
    fn vcheck_strategy() -> Self::Strategy {
        proptest::collection::btree_set(T::vcheck_strategy(), 0..=DEFAULT_COLLECTION_MAX).boxed()
    }
}

impl<T> VcheckStrategy for Box<T>
where
    T: VcheckStrategy + Debug + 'static,
    <T as VcheckStrategy>::Strategy: 'static,
{
    type Strategy = BoxedStrategy<Box<T>>;

    fn vcheck_strategy() -> Self::Strategy {
        T::vcheck_strategy().prop_map(Box::new).boxed()
    }
}

impl VcheckStrategy for String {
    type Strategy = BoxedStrategy<String>;
    fn vcheck_strategy() -> Self::Strategy {
        any::<String>().boxed()
    }
}

/// `ExecMultiset` contents as a `HashMap`, so this crate need not know the vstd type.
pub fn multiset_inner_strategy<T>(count_max: u32) -> BoxedStrategy<HashMap<T, usize>>
where
    T: VcheckStrategy + Eq + Hash + Debug + 'static,
    <T as VcheckStrategy>::Strategy: 'static,
{
    hash_map(
        T::vcheck_strategy(),
        0usize..=count_max as usize,
        0..=DEFAULT_COLLECTION_MAX,
    )
    .boxed()
}

// Exec lowerings of spec `Seq`/`Set` ops, free fns so rewritten contracts stay flat.

#[doc(hidden)]
pub fn __vcheck_seq_update<T>(mut v: Vec<T>, i: usize, x: T) -> Vec<T> {
    v[i] = x;
    v
}

#[doc(hidden)]
pub fn __vcheck_str_chars(s: &str) -> Vec<char> {
    s.chars().collect()
}

// Runtime meaning of the uninterp `str::spec_bytes()`.
#[doc(hidden)]
pub fn __vcheck_str_bytes(s: &str) -> &[u8] {
    s.as_bytes()
}

// `seq + seq`; `AsRef` also admits the by-value `Vec` from a `seq![x]` operand.
#[doc(hidden)]
pub fn __vcheck_seq_concat<T: Clone>(a: impl AsRef<[T]>, b: impl AsRef<[T]>) -> Vec<T> {
    let (a, b) = (a.as_ref(), b.as_ref());
    // Needed for correctness: ZST lengths can sum past usize::MAX; saturating never equals a real length.
    if is_zst_no_drop::<T>() {
        if let Some(w) = a.first().or_else(|| b.first()) {
            return zst_vec_with_len(w.clone(), a.len().saturating_add(b.len()));
        }
        return Vec::new();
    }
    let mut out = Vec::with_capacity(a.len() + b.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out
}

// For ZSTs one representative pair suffices (all values bit-identical), avoiding a `usize::MAX` walk.
#[doc(hidden)]
pub fn __vcheck_seq_eq<T: PartialEq>(a: impl AsRef<[T]>, b: impl AsRef<[T]>) -> bool {
    let (a, b) = (a.as_ref(), b.as_ref());
    if a.len() != b.len() {
        return false;
    }
    if std::mem::size_of::<T>() == 0 {
        return match (a.first(), b.first()) {
            (Some(x), Some(y)) => x == y,
            _ => true,
        };
    }
    a == b
}

// `VecDeque` is a ring buffer with no `as_slice()`, so `<deque>@` materializes here.
#[doc(hidden)]
pub fn __vcheck_vecdeque_slice<T: Clone>(v: &std::collections::VecDeque<T>) -> Vec<T> {
    if is_zst_no_drop::<T>() {
        return match v.front() {
            Some(w) => zst_vec_with_len(w.clone(), v.len()),
            None => Vec::new(),
        };
    }
    v.iter().cloned().collect()
}

// `VecDeque::clone` walks elements, so cloning a boundary-length ZST deque would hang.
#[doc(hidden)]
pub fn __vcheck_vecdeque_snapshot<T: Clone>(
    v: &std::collections::VecDeque<T>,
) -> std::collections::VecDeque<T> {
    if is_zst_no_drop::<T>() {
        return match v.front() {
            Some(w) => std::collections::VecDeque::from(zst_vec_with_len(w.clone(), v.len())),
            None => std::collections::VecDeque::new(),
        };
    }
    v.clone()
}

#[doc(hidden)]
pub fn __vcheck_seq_push<T>(mut v: Vec<T>, x: T) -> Vec<T> {
    v.push(x);
    v
}

// Return `T` like Verus, not `Option<&T>` like the shadowing slice methods; empty means a spec failure.
#[doc(hidden)]
pub fn __vcheck_seq_last<T>(mut v: Vec<T>) -> T {
    v.pop().expect("verus_spec_check: Seq::last on empty sequence")
}

#[doc(hidden)]
pub fn __vcheck_seq_first<T>(v: Vec<T>) -> T {
    v.into_iter()
        .next()
        .expect("verus_spec_check: Seq::first on empty sequence")
}

#[doc(hidden)]
pub fn __vcheck_seq_drop_last<T>(mut v: Vec<T>) -> Vec<T> {
    v.pop();
    v
}

#[doc(hidden)]
pub fn __vcheck_seq_insert<T>(mut v: Vec<T>, i: usize, x: T) -> Vec<T> {
    v.insert(i, x);
    v
}

#[doc(hidden)]
pub fn __vcheck_seq_remove<T>(mut v: Vec<T>, i: usize) -> Vec<T> {
    v.remove(i);
    v
}

// Takes `x` by value like Verus; the shadowing slice `.contains(&T)` would not typecheck.
#[doc(hidden)]
pub fn __vcheck_seq_contains<T: PartialEq>(v: impl AsRef<[T]>, x: T) -> bool {
    v.as_ref().iter().any(|e| *e == x)
}

#[doc(hidden)]
pub fn __vcheck_seq_to_set<T>(v: impl AsRef<[T]>) -> HashSet<T>
where
    T: Clone + Eq + Hash,
{
    v.as_ref().iter().cloned().collect()
}

#[doc(hidden)]
pub fn __vcheck_set_map<T, U, F>(set: &HashSet<T>, f: F) -> HashSet<U>
where
    T: Clone + Eq + Hash,
    U: Eq + Hash,
    F: Fn(T) -> U,
{
    set.iter().cloned().map(f).collect()
}

// `IteratorSpec::remaining()`: suffix from the sampled `(cursor, items)` state.
#[doc(hidden)]
pub fn __vcheck_iter_remaining<'a, T>(state: (i64, &'a [T])) -> &'a [T] {
    &state.1[state.0 as usize..]
}

// `IteratorSpec::produces()`: a fully drained iterator produced every remaining item.
#[doc(hidden)]
pub fn __vcheck_iter_produces<T>(remaining: &[T]) -> Vec<bool> {
    vec![true; remaining.len()]
}

// Returns a new value, unlike the in-place `Vec::reverse` it shadows.
#[doc(hidden)]
pub fn __vcheck_seq_reverse<T>(mut v: Vec<T>) -> Vec<T> {
    v.reverse();
    v
}

#[doc(hidden)]
pub fn __vcheck_seq_is_prefix_of<T: PartialEq>(a: impl AsRef<[T]>, b: impl AsRef<[T]>) -> bool {
    b.as_ref().starts_with(a.as_ref())
}

#[doc(hidden)]
pub fn __vcheck_seq_is_suffix_of<T: PartialEq>(a: impl AsRef<[T]>, b: impl AsRef<[T]>) -> bool {
    b.as_ref().ends_with(a.as_ref())
}

// BTree companions live here, not vstd_ext: vstd's `DeepView for BTree*` is ghost-gated and orphan rules block filling it.

/// Normalizes `m@[k]` to owned `V`: the HashMap companion yields `&V`, the BTreeMap one owned `V`.
pub trait VcheckMapIndexOwned<T> {
    fn vcheck_owned(self) -> T;
}

impl<T: Clone> VcheckMapIndexOwned<T> for T {
    #[inline(always)]
    fn vcheck_owned(self) -> T {
        self
    }
}

impl<T: Clone> VcheckMapIndexOwned<T> for &T {
    #[inline(always)]
    fn vcheck_owned(self) -> T {
        self.clone()
    }
}

pub trait VcheckBTreeMapExec<K, V> {
    fn exec_insert(self, key: K, value: V) -> std::collections::BTreeMap<K, V>;
    fn exec_remove(self, key: K) -> std::collections::BTreeMap<K, V>;
    fn exec_get(self, key: K) -> Option<V>;
    /// Panics on an absent key, a genuine spec-evaluation failure since contracts guard with `contains_key`.
    fn exec_index(self, key: K) -> V;
}

impl<K: Ord + Clone, V: Clone> VcheckBTreeMapExec<K, V> for &std::collections::BTreeMap<K, V> {
    #[inline(always)]
    fn exec_insert(self, key: K, value: V) -> std::collections::BTreeMap<K, V> {
        let mut m = self.clone();
        let _ = m.insert(key, value);
        m
    }

    #[inline(always)]
    fn exec_remove(self, key: K) -> std::collections::BTreeMap<K, V> {
        let mut m = self.clone();
        let _ = m.remove(&key);
        m
    }

    #[inline(always)]
    fn exec_get(self, key: K) -> Option<V> {
        self.get(&key).cloned()
    }

    #[inline(always)]
    fn exec_index(self, key: K) -> V {
        self.get(&key)
            .cloned()
            .expect("verus_spec_check: Map::index on an absent key (contract evaluation)")
    }
}

pub trait VcheckBTreeSetExec<K> {
    fn exec_insert(self, elem: K) -> std::collections::BTreeSet<K>;
    fn exec_remove(self, elem: K) -> std::collections::BTreeSet<K>;
}

impl<K: Ord + Clone> VcheckBTreeSetExec<K> for &std::collections::BTreeSet<K> {
    #[inline(always)]
    fn exec_insert(self, elem: K) -> std::collections::BTreeSet<K> {
        let mut s = self.clone();
        let _ = s.insert(elem);
        s
    }

    #[inline(always)]
    fn exec_remove(self, elem: K) -> std::collections::BTreeSet<K> {
        let mut s = self.clone();
        let _ = s.remove(&elem);
        s
    }
}

#[cfg(test)]
mod zst_strategy_tests {
    use super::*;
    use proptest::strategy::{Strategy, ValueTree};
    use proptest::test_runner::TestRunner;

    fn sample_lens<T: VcheckStrategy + Debug + 'static>(n: usize) -> Vec<usize>
    where
        <T as VcheckStrategy>::Strategy: 'static,
        T: Clone,
    {
        let mut runner = TestRunner::deterministic();
        let strategy = <Vec<T> as VcheckStrategy>::vcheck_strategy();
        (0..n)
            .map(|_| strategy.new_tree(&mut runner).unwrap().current().len())
            .collect()
    }

    #[test]
    fn zst_vec_strategy_reaches_length_boundaries() {
        let lens = sample_lens::<()>(64);
        assert!(
            lens.iter().any(|&l| l <= DEFAULT_COLLECTION_MAX),
            "no small lengths sampled: {lens:?}"
        );
        assert!(
            lens.iter().any(|&l| l == usize::MAX),
            "usize::MAX never sampled: {lens:?}"
        );
        assert!(
            lens.iter().any(|&l| l == usize::MAX / 2 + 1),
            "half-max never sampled (pairs must cross usize::MAX): {lens:?}"
        );
    }

    #[test]
    fn sized_vec_strategy_stays_bounded() {
        let lens = sample_lens::<u32>(64);
        assert!(
            lens.iter().all(|&l| l <= DEFAULT_COLLECTION_MAX),
            "sized element type sampled an out-of-bound length: {lens:?}"
        );
    }

    #[test]
    fn zst_vecdeque_strategy_reaches_length_boundaries() {
        let mut runner = TestRunner::deterministic();
        let strategy = <std::collections::VecDeque<()> as VcheckStrategy>::vcheck_strategy();
        let lens: Vec<usize> = (0..64)
            .map(|_| strategy.new_tree(&mut runner).unwrap().current().len())
            .collect();
        assert!(lens.iter().any(|&l| l == usize::MAX), "MAX missing: {lens:?}");
        assert!(lens.iter().any(|&l| l <= DEFAULT_COLLECTION_MAX));
    }

    /// Pins the finding this exists for: real `append` panics where trusted vstd ensures an impossible sum.
    #[test]
    fn zst_append_boundary_pair_panics() {
        let mut a = zst_vec_with_len((), usize::MAX);
        let mut b = zst_vec_with_len((), 1);
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            a.append(&mut b);
        }));
        assert!(
            outcome.is_err(),
            "Vec::append at combined length usize::MAX + 1 must panic"
        );
    }

    /// Each helper's generic form walks elements and would loop 2^64 times.
    #[test]
    fn zst_boundary_helpers_terminate() {
        let half = usize::MAX / 2 + 1;
        let a = zst_vec_with_len((), half);
        let b = zst_vec_with_len((), 17);

        assert!(__vcheck_seq_eq(&a, &zst_vec_with_len((), half)));
        assert!(!__vcheck_seq_eq(&a, &b));

        let c = __vcheck_seq_concat(&a, &b);
        assert_eq!(c.len(), half + 17);
        let sat = __vcheck_seq_concat(&zst_vec_with_len((), usize::MAX), &b);
        assert_eq!(sat.len(), usize::MAX, "combined length saturates");

        let d: std::collections::VecDeque<()> = std::collections::VecDeque::from(a);
        assert_eq!(__vcheck_vecdeque_slice(&d).len(), half);
        assert_eq!(__vcheck_vecdeque_snapshot(&d).len(), half);

        let printed = format!("{:?}", VcheckSeqSample(zst_vec_with_len((), usize::MAX)));
        assert_eq!(printed, format!("[<zst>; {}]", usize::MAX));
        let printed = format!("{:?}", __vcheck_vecdeque_snapshot(&d).len());
        assert!(!printed.is_empty());
        assert_eq!(format!("{:?}", VcheckSeqSample(vec![1u8, 2, 3])), "[1, 2, 3]");
    }
}
