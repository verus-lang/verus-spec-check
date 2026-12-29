//! Bolero mirror of [`crate::VcheckStrategy`], kept parallel so harness shaping is backend-agnostic.
//! Integers are edge-biased via a selector byte, which the fuzzer itself drives under coverage guidance.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::Hash;

use bolero_generator::prelude::*;

use crate::DEFAULT_COLLECTION_MAX;

/// The upper bound of the lengths of the collections that the generators produce
static COLLECTION_MAX: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(DEFAULT_COLLECTION_MAX);

/// The upper bound of the lengths of the collections (`Vec`, `String`, `HashMap`, ...)
/// that the generators produce: [`DEFAULT_COLLECTION_MAX`], unless a Kani harness with
/// `#[vcheck(mode = "kani", collection_max = N)]` set it to `N`.
pub fn collection_max() -> usize {
    COLLECTION_MAX.load(std::sync::atomic::Ordering::Relaxed)
}

/// Sets [`collection_max`]. A Kani harness with `collection_max = N` calls this before it
/// builds its generators; Kani checks each harness on its own, so the bound does not leak
/// into other harnesses. Not called outside Kani, where harnesses share the process.
#[doc(hidden)]
pub fn __set_collection_max(n: usize) {
    COLLECTION_MAX.store(n, std::sync::atomic::Ordering::Relaxed);
}

/// RPITIT so impls need not name bolero's unnameable combinator types.
pub trait VcheckGen: Sized {
    fn vcheck_gen() -> impl ValueGenerator<Output = Self>;
}

pub fn vcheck_gen<T: VcheckGen>() -> impl ValueGenerator<Output = T> {
    T::vcheck_gen()
}

macro_rules! impl_unsigned_gen {
    ($($t:ty),* $(,)?) => {
        $(
            impl VcheckGen for $t {
                fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
                    (produce::<u8>(), produce::<$t>()).map_gen(
                        |(sel, raw): (u8, $t)| match sel % 24 {
                            0 | 1 => <$t>::MIN,
                            2 | 3 => <$t>::MAX,
                            4 | 5 => 0 as $t,
                            6 | 7 => 1 as $t,
                            8 | 9 => <$t>::MAX.saturating_sub(1),
                            _ => raw,
                        },
                    )
                }
            }
        )*
    };
}

macro_rules! impl_signed_gen {
    ($($t:ty),* $(,)?) => {
        $(
            impl VcheckGen for $t {
                fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
                    // Heavy weight on MIN and -1, the `iN::MIN / -1` overflow pair.
                    (produce::<u8>(), produce::<$t>()).map_gen(
                        |(sel, raw): (u8, $t)| match sel % 30 {
                            0..=3 => <$t>::MIN,
                            4 | 5 => <$t>::MAX,
                            6 | 7 => 0 as $t,
                            8 | 9 => 1 as $t,
                            10..=13 => -1 as $t,
                            14 | 15 => <$t>::MAX.saturating_sub(1),
                            16 | 17 => <$t>::MIN.saturating_add(1),
                            _ => raw,
                        },
                    )
                }
            }
        )*
    };
}

impl_unsigned_gen!(u8, u16, u32, u64, u128, usize);
impl_signed_gen!(i8, i16, i32, i64, i128, isize);

// `produce::<f*>()` already covers NaN / inf / subnormals.
impl VcheckGen for bool {
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        produce::<bool>()
    }
}
impl VcheckGen for char {
    // Biased to UTF-8 encoding boundaries, which uniform sampling rarely hits.
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        (produce::<u8>(), produce::<char>()).map_gen(|(sel, raw): (u8, char)| match sel % 16 {
            0 => '\u{0}',      // NUL
            1 => '\u{7f}',     // last 1-byte
            2 => '\u{80}',     // first 2-byte
            3 => '\u{7ff}',    // last 2-byte
            4 => '\u{800}',    // first 3-byte
            5 => '\u{d7ff}',   // last before surrogates
            6 => '\u{e000}',   // first after surrogates
            7 => '\u{ffff}',   // last 3-byte (BMP end)
            8 => '\u{10000}',  // first 4-byte
            9 => '\u{10ffff}', // max scalar
            10 => 'A',
            11 => ' ',
            _ => raw, // uniform valid scalar
        })
    }
}
impl VcheckGen for f32 {
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        produce::<f32>()
    }
}
impl VcheckGen for f64 {
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        produce::<f64>()
    }
}
impl VcheckGen for String {
    // Edge-biased chars so UTF-8 specs see multi-byte scalars, not just ASCII.
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        <Vec<char> as VcheckGen>::vcheck_gen().map_gen(|v: Vec<char>| v.into_iter().collect::<String>())
    }
}

// `T: TypeGenerator` is only for bolero's collection builder; `.values(...)` keeps elements edge-biased.

/// Enables `#[vcheck(T = ())]` containers, where `usize::MAX`-length vecs cost O(1) memory.
impl VcheckGen for () {
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        produce::<u8>().map_gen(|_| ())
    }
}

impl<T: VcheckGen + TypeGenerator> VcheckGen for Vec<T> {
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        let base = produce::<Vec<T>>()
            .with()
            .len(0usize..=collection_max())
            .values(T::vcheck_gen());
        // ZST vecs also sample boundary lengths so pairs cross `usize::MAX` combined length.
        (produce::<u8>(), base).map_gen(|(selector, small): (u8, Vec<T>)| {
            if std::mem::size_of::<T>() != 0 || std::mem::needs_drop::<T>() || small.is_empty() {
                return small;
            }
            let boundary = [
                usize::MAX,
                usize::MAX - 1,
                usize::MAX / 2 + 1,
                crate::DEFAULT_COLLECTION_MAX + 1,
            ];
            match selector % 8 {
                s if (s as usize) < boundary.len() => {
                    let mut out = small;
                    // SAFETY: zero-sized, drop-free T with existing witnesses; ZST Vec capacity is usize::MAX.
                    unsafe { out.set_len(boundary[s as usize]) };
                    out
                }
                _ => small,
            }
        })
    }
}

impl<T: VcheckGen + TypeGenerator + 'static> VcheckGen for VecDeque<T> {
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        // Exercise both contiguous and wrapped layouts; the rotation is harmless since order is arbitrary.
        (<Vec<T> as VcheckGen>::vcheck_gen(), produce::<bool>()).map_gen(
            |(values, wrapped): (Vec<T>, bool)| {
                let mut deque = VecDeque::from(values);
                if wrapped && deque.len() >= 2 {
                    let steps = deque.capacity() - deque.len() + 1;
                    for _ in 0..steps {
                        let value = deque
                            .pop_front()
                            .expect("non-empty while constructing wrapped VecDeque");
                        deque.push_back(value);
                    }
                    debug_assert!(!deque.as_slices().1.is_empty());
                }
                deque
            },
        )
    }
}

impl<T: VcheckGen + 'static> VcheckGen for Box<T> {
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        T::vcheck_gen().map_gen(Box::new)
    }
}

impl<T: VcheckGen + 'static> VcheckGen for Option<T> {
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        (produce::<bool>(), T::vcheck_gen())
            .map_gen(|(is_some, v)| if is_some { Some(v) } else { None })
    }
}

impl<T: VcheckGen + 'static, E: VcheckGen + 'static> VcheckGen for Result<T, E> {
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        (produce::<bool>(), T::vcheck_gen(), E::vcheck_gen())
            .map_gen(|(is_ok, t, e)| if is_ok { Ok(t) } else { Err(e) })
    }
}

impl<K, V> VcheckGen for HashMap<K, V>
where
    K: VcheckGen + TypeGenerator + Eq + Hash,
    V: VcheckGen + TypeGenerator,
{
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        produce::<HashMap<K, V>>()
            .with()
            .len(0usize..=collection_max())
            .keys(K::vcheck_gen())
            .values(V::vcheck_gen())
    }
}

impl<T> VcheckGen for HashSet<T>
where
    T: VcheckGen + TypeGenerator + Eq + Hash,
{
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        produce::<HashSet<T>>()
            .with()
            .len(0usize..=collection_max())
            .values(T::vcheck_gen())
    }
}

impl<K, V> VcheckGen for BTreeMap<K, V>
where
    K: VcheckGen + TypeGenerator + Ord,
    V: VcheckGen + TypeGenerator,
{
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        produce::<BTreeMap<K, V>>()
            .with()
            .len(0usize..=collection_max())
            .keys(K::vcheck_gen())
            .values(V::vcheck_gen())
    }
}

impl<T> VcheckGen for BTreeSet<T>
where
    T: VcheckGen + TypeGenerator + Ord,
{
    fn vcheck_gen() -> impl ValueGenerator<Output = Self> {
        produce::<BTreeSet<T>>()
            .with()
            .len(0usize..=collection_max())
            .values(T::vcheck_gen())
    }
}

/// `ExecMultiset` contents as a `HashMap`, so this crate need not know the vstd type.
pub fn multiset_inner_gen<T>(count_max: u32) -> impl ValueGenerator<Output = HashMap<T, usize>>
where
    T: VcheckGen + TypeGenerator + Eq + Hash,
{
    produce::<HashMap<T, usize>>()
        .with()
        .len(0usize..=collection_max())
        .keys(T::vcheck_gen())
        .values(0usize..=count_max as usize)
}

#[cfg(test)]
mod tests {
    use super::*;
    use bolero_generator::driver::ByteSliceDriver;

    fn sample<G: ValueGenerator>(g: &G, seed: u64) -> Option<G::Output> {
        let bytes = seed.to_le_bytes();
        let mut d = ByteSliceDriver::new(&bytes, &Default::default());
        g.generate(&mut d)
    }

    // Spread of deterministic seeds for coverage assertions.
    fn seeds() -> impl Iterator<Item = u64> {
        (0..8000u64).map(|s| s.wrapping_mul(0x9E37_79B9_7F4A_7C15))
    }

    #[test]
    fn unsigned_hits_min_and_max() {
        let g = vcheck_gen::<u32>();
        let mut saw_min = false;
        let mut saw_max = false;
        for s in seeds() {
            if let Some(v) = sample(&g, s) {
                saw_min |= v == u32::MIN;
                saw_max |= v == u32::MAX;
            }
        }
        assert!(saw_min && saw_max, "min={saw_min} max={saw_max}");
    }

    #[test]
    fn signed_hits_min_and_neg_one() {
        let g = vcheck_gen::<i64>();
        let mut saw_min = false;
        let mut saw_neg1 = false;
        for s in seeds() {
            if let Some(v) = sample(&g, s) {
                saw_min |= v == i64::MIN;
                saw_neg1 |= v == -1;
            }
        }
        assert!(saw_min && saw_neg1, "min={saw_min} neg1={saw_neg1}");
    }

    #[test]
    fn vec_respects_bound_and_nonempty() {
        let g = vcheck_gen::<Vec<i64>>();
        let mut max_len = 0usize;
        for s in seeds() {
            if let Some(v) = sample(&g, s) {
                assert!(v.len() <= DEFAULT_COLLECTION_MAX);
                max_len = max_len.max(v.len());
            }
        }
        assert!(max_len > 0, "only empty vecs generated");
    }

    #[test]
    fn option_generates_some_and_none() {
        let g = vcheck_gen::<Option<u32>>();
        let (mut some, mut none) = (false, false);
        for s in seeds() {
            match sample(&g, s) {
                Some(Some(_)) => some = true,
                Some(None) => none = true,
                None => {}
            }
        }
        assert!(some && none, "some={some} none={none}");
    }

    #[test]
    fn result_generates_ok_and_err() {
        let g = vcheck_gen::<Result<u8, i8>>();
        let (mut ok, mut err) = (false, false);
        for s in seeds() {
            match sample(&g, s) {
                Some(Ok(_)) => ok = true,
                Some(Err(_)) => err = true,
                None => {}
            }
        }
        assert!(ok && err, "ok={ok} err={err}");
    }

    #[test]
    fn hashmap_and_hashset_generate() {
        let mg = vcheck_gen::<HashMap<u16, u8>>();
        let sg = vcheck_gen::<HashSet<u16>>();
        let (mut m_nonempty, mut s_nonempty) = (false, false);
        for s in seeds() {
            if let Some(m) = sample(&mg, s) {
                assert!(m.len() <= DEFAULT_COLLECTION_MAX);
                m_nonempty |= !m.is_empty();
            }
            if let Some(set) = sample(&sg, s) {
                assert!(set.len() <= DEFAULT_COLLECTION_MAX);
                s_nonempty |= !set.is_empty();
            }
        }
        assert!(m_nonempty && s_nonempty);
    }

    #[test]
    fn multiset_inner_counts_bounded() {
        let g = multiset_inner_gen::<u16>(3);
        for s in seeds() {
            if let Some(m) = sample(&g, s) {
                for (_k, count) in &m {
                    assert!(*count <= 3, "count {count} exceeded max");
                }
            }
        }
    }

    macro_rules! unsigned_edge_test {
        ($name:ident, $t:ty) => {
            #[test]
            fn $name() {
                let g = vcheck_gen::<$t>();
                let (mut lo, mut hi) = (false, false);
                for s in seeds() {
                    if let Some(v) = sample(&g, s) {
                        lo |= v == <$t>::MIN;
                        hi |= v == <$t>::MAX;
                    }
                }
                assert!(lo && hi, "{}: min={lo} max={hi}", stringify!($t));
            }
        };
    }
    unsigned_edge_test!(edge_u8, u8);
    unsigned_edge_test!(edge_u16, u16);
    unsigned_edge_test!(edge_u64, u64);
    unsigned_edge_test!(edge_u128, u128);
    unsigned_edge_test!(edge_usize, usize);

    macro_rules! signed_edge_test {
        ($name:ident, $t:ty) => {
            #[test]
            fn $name() {
                let g = vcheck_gen::<$t>();
                let (mut min, mut neg1) = (false, false);
                for s in seeds() {
                    if let Some(v) = sample(&g, s) {
                        min |= v == <$t>::MIN;
                        neg1 |= v == -1;
                    }
                }
                assert!(min && neg1, "{}: min={min} neg1={neg1}", stringify!($t));
            }
        };
    }
    signed_edge_test!(edge_i8, i8);
    signed_edge_test!(edge_i16, i16);
    signed_edge_test!(edge_i32, i32);
    signed_edge_test!(edge_i128, i128);
    signed_edge_test!(edge_isize, isize);

    #[test]
    fn bool_generates_both() {
        let g = vcheck_gen::<bool>();
        let (mut t, mut f) = (false, false);
        for s in seeds() {
            match sample(&g, s) {
                Some(true) => t = true,
                Some(false) => f = true,
                None => {}
            }
        }
        assert!(t && f, "true={t} false={f}");
    }

    #[test]
    fn char_and_floats_generate_without_panicking() {
        let cg = vcheck_gen::<char>();
        let f32g = vcheck_gen::<f32>();
        let f64g = vcheck_gen::<f64>();
        let (mut c_any, mut f32_any, mut f64_any) = (false, false, false);
        for s in seeds() {
            if sample(&cg, s).is_some() {
                c_any = true;
            }
            if sample(&f32g, s).is_some() {
                f32_any = true;
            }
            if sample(&f64g, s).is_some() {
                f64_any = true;
            }
        }
        assert!(c_any && f32_any && f64_any);
    }

    #[test]
    fn string_generates_nonempty_sometimes() {
        let g = vcheck_gen::<String>();
        let mut saw_nonempty = false;
        for s in seeds() {
            if let Some(v) = sample(&g, s) {
                saw_nonempty |= !v.is_empty();
            }
        }
        assert!(saw_nonempty, "only empty strings generated");
    }

    #[test]
    fn nested_vec_of_option_generates_variants() {
        let g = vcheck_gen::<Vec<Option<u8>>>();
        let (mut some, mut none) = (false, false);
        for s in seeds() {
            if let Some(v) = sample(&g, s) {
                assert!(v.len() <= DEFAULT_COLLECTION_MAX);
                for e in &v {
                    match e {
                        Some(_) => some = true,
                        None => none = true,
                    }
                }
            }
        }
        assert!(some && none, "some={some} none={none}");
    }

    #[test]
    fn nested_vec_of_vec_respects_outer_bound() {
        let g = vcheck_gen::<Vec<Vec<u8>>>();
        let mut saw_inner = false;
        for s in seeds() {
            if let Some(v) = sample(&g, s) {
                assert!(v.len() <= DEFAULT_COLLECTION_MAX);
                for inner in &v {
                    assert!(inner.len() <= DEFAULT_COLLECTION_MAX);
                    saw_inner |= !inner.is_empty();
                }
            }
        }
        assert!(saw_inner, "never generated a non-empty inner vec");
    }

    #[test]
    fn option_of_vec_generates() {
        let g = vcheck_gen::<Option<Vec<u8>>>();
        let (mut some, mut none) = (false, false);
        for s in seeds() {
            match sample(&g, s) {
                Some(Some(v)) => {
                    assert!(v.len() <= DEFAULT_COLLECTION_MAX);
                    some = true;
                }
                Some(None) => none = true,
                None => {}
            }
        }
        assert!(some && none);
    }

    #[test]
    fn free_vcheck_gen_matches_trait_method() {
        let via_fn = vcheck_gen::<u32>();
        let via_trait = <u32 as VcheckGen>::vcheck_gen();
        for s in seeds().take(200) {
            assert_eq!(sample(&via_fn, s), sample(&via_trait, s));
        }
    }
}
