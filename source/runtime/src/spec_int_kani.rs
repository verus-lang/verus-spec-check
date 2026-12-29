//! `cfg(kani)` twin of `spec_int.rs`: a sign and a 256-bit magnitude instead of `BigInt`, since CBMC cannot bound BigInt's digit loops.
//! Exact while magnitudes stay below `2^256`, which holds the sum, difference and product of any two primitive integers;
//! beyond that, and for division or remainder on operands of magnitude `2^128` or more, it panics loudly rather than verify wrongly.

use core::cmp::Ordering;
use num_bigint::BigInt;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct SpecInt {
    /// Whether the value is negative. Zero is never negative, so equal
    /// values have equal representations.
    neg: bool,
    /// The high 128 bits of the magnitude
    hi: u128,
    /// The low 128 bits of the magnitude
    lo: u128,
}

const RANGE_MSG: &str =
    "verus_spec_check: spec-int arithmetic exceeded the 256-bit modeling range under kani \
     (the kani tier models Verus `int` as a sign and a 256-bit magnitude; see spec_int_kani.rs)";

#[cold]
fn out_of_model() -> ! {
    panic!("{}", RANGE_MSG)
}

/// A magnitude: its high and low 128 bits
type Mag = (u128, u128);

fn mag_add(a: Mag, b: Mag) -> Mag {
    let (lo, carry) = a.1.overflowing_add(b.1);
    let hi =
        a.0.checked_add(b.0)
            .and_then(|h| h.checked_add(carry as u128))
            .unwrap_or_else(|| out_of_model());
    (hi, lo)
}

/// `a - b`, for `a >= b`
fn mag_sub(a: Mag, b: Mag) -> Mag {
    let (lo, borrow) = a.1.overflowing_sub(b.1);
    (a.0 - b.0 - borrow as u128, lo)
}

/// The 256-bit product of two `u128`s, from four 64 x 64 -> 128-bit products
fn wide_mul(a: u128, b: u128) -> Mag {
    let (a1, a0) = (a >> 64, a & u64::MAX as u128);
    let (b1, b0) = (b >> 64, b & u64::MAX as u128);
    let (mid, c1) = (a0 * b1).overflowing_add(a1 * b0);
    let (lo, c2) = (a0 * b0).overflowing_add(mid << 64);
    let hi = a1 * b1 + (mid >> 64) + ((c1 as u128) << 64) + c2 as u128;
    (hi, lo)
}

fn mag_mul(a: Mag, b: Mag) -> Mag {
    if a.0 != 0 && b.0 != 0 {
        out_of_model();
    }
    let (hi, lo) = wide_mul(a.1, b.1);
    // `a.0 * b.1 + a.1 * b.0`, of which at most one term is non-zero
    let cross = if a.0 != 0 {
        wide_mul(a.0, b.1)
    } else if b.0 != 0 {
        wide_mul(a.1, b.0)
    } else {
        (0, 0)
    };
    if cross.0 != 0 {
        out_of_model();
    }
    (
        hi.checked_add(cross.1).unwrap_or_else(|| out_of_model()),
        lo,
    )
}

impl SpecInt {
    const ZERO: SpecInt = SpecInt {
        neg: false,
        hi: 0,
        lo: 0,
    };

    #[inline]
    fn new(neg: bool, (hi, lo): Mag) -> SpecInt {
        SpecInt {
            neg: neg && (hi != 0 || lo != 0),
            hi,
            lo,
        }
    }

    #[inline]
    fn from_u128(m: u128) -> SpecInt {
        SpecInt {
            neg: false,
            hi: 0,
            lo: m,
        }
    }

    #[inline]
    fn from_i128(v: i128) -> SpecInt {
        SpecInt {
            neg: v < 0,
            hi: 0,
            lo: v.unsigned_abs(),
        }
    }

    #[inline]
    fn mag(self) -> Mag {
        (self.hi, self.lo)
    }

    #[inline]
    fn is_zero(self) -> bool {
        self.hi == 0 && self.lo == 0
    }

    /// The value, if it fits in an `i128`
    #[inline]
    fn to_i128(self) -> Option<i128> {
        if self.hi != 0 {
            None
        } else if self.neg {
            // `lo == 2^127` is `i128::MIN`, which `wrapping_neg` leaves unchanged
            (self.lo <= i128::MIN.unsigned_abs()).then(|| (self.lo as i128).wrapping_neg())
        } else {
            i128::try_from(self.lo).ok()
        }
    }

    /// The value, if it fits in a `u128`
    #[inline]
    fn to_u128(self) -> Option<u128> {
        (!self.neg && self.hi == 0).then_some(self.lo)
    }

    /// The 257-bit two's complement of the value: a sign bit and 256 bits
    fn twos_complement(self) -> (bool, Mag) {
        if self.neg {
            let (hi, lo) = mag_sub(self.mag(), (0, 1));
            (true, (!hi, !lo))
        } else {
            (false, self.mag())
        }
    }

    fn from_twos_complement(sign: bool, (hi, lo): Mag) -> SpecInt {
        if sign {
            // the magnitude `2^256` of `(true, (0, 0))` is beyond the model
            SpecInt::new(true, mag_add((!hi, !lo), (0, 1)))
        } else {
            SpecInt::new(false, (hi, lo))
        }
    }
}

impl Ord for SpecInt {
    fn cmp(&self, other: &SpecInt) -> Ordering {
        match (self.neg, other.neg) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => self.mag().cmp(&other.mag()),
            (true, true) => other.mag().cmp(&self.mag()),
        }
    }
}

impl PartialOrd for SpecInt {
    fn partial_cmp(&self, other: &SpecInt) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl core::fmt::Display for SpecInt {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        if let Some(v) = self.to_i128() {
            write!(f, "{v}")
        } else if let Some(v) = self.to_u128() {
            write!(f, "{v}")
        } else {
            let sign = if self.neg { "-" } else { "" };
            write!(f, "{sign}0x{:032x}{:032x}", self.hi, self.lo)
        }
    }
}

impl core::fmt::Debug for SpecInt {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(self, f)
    }
}

/// Every primitive integer converts exactly; wide `BigInt`s panic with the modeling-range message.
pub trait IntoSpecInt {
    fn into_spec_int(self) -> SpecInt;
}

macro_rules! impl_into_spec_int {
    ($via:ident: $($t:ty),* $(,)?) => {
        $(
            impl IntoSpecInt for $t {
                #[inline]
                fn into_spec_int(self) -> SpecInt {
                    SpecInt::$via(self as _)
                }
            }

            impl From<$t> for SpecInt {
                #[inline]
                fn from(x: $t) -> SpecInt {
                    x.into_spec_int()
                }
            }
        )*
    };
}

impl_into_spec_int!(from_u128: u8, u16, u32, u64, u128, usize);
impl_into_spec_int!(from_i128: i8, i16, i32, i64, i128, isize);

impl IntoSpecInt for SpecInt {
    #[inline]
    fn into_spec_int(self) -> SpecInt {
        self
    }
}

impl IntoSpecInt for &SpecInt {
    #[inline]
    fn into_spec_int(self) -> SpecInt {
        *self
    }
}

/// Lets `real`-using harnesses still compile, since `cargo kani --tests` builds the whole test crate.
impl IntoSpecInt for BigInt {
    #[inline]
    fn into_spec_int(self) -> SpecInt {
        use num_traits::ToPrimitive;
        match (self.to_i128(), self.to_u128()) {
            (Some(v), _) => SpecInt::from_i128(v),
            (None, Some(v)) => SpecInt::from_u128(v),
            (None, None) => out_of_model(),
        }
    }
}

#[inline]
pub fn lift(x: impl IntoSpecInt) -> SpecInt {
    x.into_spec_int()
}

/// Default `realize` for `#[vcheck_view]` types; values past `i128` and `u128` hit the modeling boundary.
#[inline]
pub fn from_display<T: core::fmt::Display + ?Sized>(t: &T) -> SpecInt {
    let s = t.to_string();
    if let Ok(v) = s.parse::<i128>() {
        return SpecInt::from_i128(v);
    }
    if let Ok(v) = s.parse::<u128>() {
        return SpecInt::from_u128(v);
    }
    panic!(
        "verus_spec_check: #[vcheck_view] default `realize` failed: `{}` is not a decimal \
         integer in the i128 or u128 range (kani tier). Supply an explicit \
         `realize = <fn>` for this type.",
        s
    )
}

#[inline]
pub fn add(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    let (a, b) = (a.into_spec_int(), b.into_spec_int());
    if a.neg == b.neg {
        SpecInt::new(a.neg, mag_add(a.mag(), b.mag()))
    } else if a.mag() < b.mag() {
        SpecInt::new(b.neg, mag_sub(b.mag(), a.mag()))
    } else {
        SpecInt::new(a.neg, mag_sub(a.mag(), b.mag()))
    }
}

#[inline]
pub fn sub(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    add(a, neg(b))
}

#[inline]
pub fn mul(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    let (a, b) = (a.into_spec_int(), b.into_spec_int());
    SpecInt::new(a.neg != b.neg, mag_mul(a.mag(), b.mag()))
}

/// Euclidean quotient and remainder (`0 <= r < |b|`), matching Verus spec
/// `/` and `%`, for a non-zero `b`; operands of magnitude `2^128` or more
/// are beyond the model
fn div_rem_euclid(a: SpecInt, b: SpecInt) -> (SpecInt, SpecInt) {
    if a.hi != 0 || b.hi != 0 {
        out_of_model();
    }
    let (q, r) = (a.lo / b.lo, a.lo % b.lo);
    if !a.neg {
        (SpecInt::new(b.neg, (0, q)), SpecInt::from_u128(r))
    } else if r == 0 {
        (SpecInt::new(!b.neg, (0, q)), SpecInt::ZERO)
    } else {
        // a = -(q |b| + r) = -(q + 1) |b| + (|b| - r); `|b| >= 2`, so `q + 1` fits
        (
            SpecInt::new(!b.neg, (0, q + 1)),
            SpecInt::from_u128(b.lo - r),
        )
    }
}

/// Euclidean, matching Verus spec `/`.
#[inline]
pub fn div(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    let b = b.into_spec_int();
    if b.is_zero() {
        panic!("__vcheck_int::div: division by zero in contract evaluation");
    }
    div_rem_euclid(a.into_spec_int(), b).0
}

/// Euclidean, matching Verus spec `%`.
#[inline]
pub fn rem(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    let b = b.into_spec_int();
    if b.is_zero() {
        panic!("__vcheck_int::rem: modulo by zero in contract evaluation");
    }
    div_rem_euclid(a.into_spec_int(), b).1
}

#[inline]
pub fn neg(a: impl IntoSpecInt) -> SpecInt {
    let a = a.into_spec_int();
    SpecInt::new(!a.neg, a.mag())
}

#[inline]
pub fn lt(a: impl IntoSpecInt, b: impl IntoSpecInt) -> bool {
    a.into_spec_int() < b.into_spec_int()
}

#[inline]
pub fn le(a: impl IntoSpecInt, b: impl IntoSpecInt) -> bool {
    a.into_spec_int() <= b.into_spec_int()
}

#[inline]
pub fn gt(a: impl IntoSpecInt, b: impl IntoSpecInt) -> bool {
    a.into_spec_int() > b.into_spec_int()
}

#[inline]
pub fn ge(a: impl IntoSpecInt, b: impl IntoSpecInt) -> bool {
    a.into_spec_int() >= b.into_spec_int()
}

#[inline]
pub fn eq(a: impl IntoSpecInt, b: impl IntoSpecInt) -> bool {
    a.into_spec_int() == b.into_spec_int()
}

#[inline]
pub fn ne(a: impl IntoSpecInt, b: impl IntoSpecInt) -> bool {
    a.into_spec_int() != b.into_spec_int()
}

macro_rules! to_int {
    ($name:ident, $t:ty) => {
        #[inline]
        pub fn $name(x: impl IntoSpecInt) -> $t {
            let x = x.into_spec_int();
            let v = match x.to_u128() {
                Some(m) => <$t>::try_from(m).ok(),
                None => x.to_i128().and_then(|v| <$t>::try_from(v).ok()),
            };
            v.unwrap_or_else(|| {
                panic!(
                    "__vcheck_int::{}: value out of range for {}: {}",
                    stringify!($name),
                    stringify!($t),
                    x,
                )
            })
        }
    };
}

to_int!(to_u8, u8);
to_int!(to_u16, u16);
to_int!(to_u32, u32);
to_int!(to_u64, u64);
to_int!(to_u128, u128);
to_int!(to_usize, usize);
to_int!(to_i8, i8);
to_int!(to_i16, i16);
to_int!(to_i32, i32);
to_int!(to_i64, i64);
to_int!(to_i128, i128);
to_int!(to_isize, isize);

fn shift_count(n: SpecInt, op: &str) -> u32 {
    n.to_u128()
        .and_then(|n| u32::try_from(n).ok())
        .unwrap_or_else(|| {
            panic!(
                "__vcheck_int::{}: shift count out of range for u32: {}",
                op, n
            )
        })
}

// Exact, so shifted-out bits hit the modeling boundary instead of being dropped.
#[inline]
pub fn shl(a: impl IntoSpecInt, n: impl IntoSpecInt) -> SpecInt {
    let a = a.into_spec_int();
    let n = shift_count(n.into_spec_int(), "shl");
    if a.is_zero() || n == 0 {
        return a;
    }
    if n >= 256 {
        out_of_model();
    }
    let (hi, lo) = a.mag();
    let shifted = if n < 128 {
        if hi >> (128 - n) != 0 {
            out_of_model();
        }
        ((hi << n) | (lo >> (128 - n)), lo << n)
    } else {
        let k = n - 128;
        if hi != 0 || (k > 0 && lo >> (128 - k) != 0) {
            out_of_model();
        }
        (lo << k, 0)
    };
    SpecInt::new(a.neg, shifted)
}

/// `x >> n` in spec semantics is floor division by `2^n` (and BigInt's
/// `>>`): a negative value rounds towards negative infinity.
#[inline]
pub fn shr(a: impl IntoSpecInt, n: impl IntoSpecInt) -> SpecInt {
    let a = a.into_spec_int();
    let n = shift_count(n.into_spec_int(), "shr");
    if n >= 256 {
        return if a.neg {
            SpecInt::from_i128(-1)
        } else {
            SpecInt::ZERO
        };
    }
    let (hi, lo) = a.mag();
    // the shifted magnitude, and whether a bit shifted out is set
    let (q, inexact) = if n == 0 {
        ((hi, lo), false)
    } else if n < 128 {
        (
            (hi >> n, (lo >> n) | (hi << (128 - n))),
            lo << (128 - n) != 0,
        )
    } else {
        let k = n - 128;
        let q = if k == 0 { hi } else { hi >> k };
        ((0, q), lo != 0 || (k > 0 && hi << (128 - k) != 0))
    };
    if a.neg && inexact {
        SpecInt::new(true, mag_add(q, (0, 1)))
    } else {
        SpecInt::new(a.neg, q)
    }
}

fn bitwise(
    a: SpecInt,
    b: SpecInt,
    op: fn(u128, u128) -> u128,
    sign: fn(bool, bool) -> bool,
) -> SpecInt {
    let (sa, (ha, la)) = a.twos_complement();
    let (sb, (hb, lb)) = b.twos_complement();
    SpecInt::from_twos_complement(sign(sa, sb), (op(ha, hb), op(la, lb)))
}

// Two's complement on 257 bits, which holds every value of the model, matching BigInt.
#[inline]
pub fn bitand(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    bitwise(
        a.into_spec_int(),
        b.into_spec_int(),
        |x, y| x & y,
        |x, y| x & y,
    )
}

#[inline]
pub fn bitor(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    bitwise(
        a.into_spec_int(),
        b.into_spec_int(),
        |x, y| x | y,
        |x, y| x | y,
    )
}

#[inline]
pub fn bitxor(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    bitwise(
        a.into_spec_int(),
        b.into_spec_int(),
        |x, y| x ^ y,
        |x, y| x ^ y,
    )
}

#[cfg(all(test, not(kani)))]
mod tests {
    //! The model against the BigInt implementation, which is the source of truth

    use super::*;
    use crate::spec_int as big;
    use proptest::prelude::*;

    fn to_big(x: SpecInt) -> BigInt {
        let m: BigInt = (BigInt::from(x.hi) << 128u32) + BigInt::from(x.lo);
        if x.neg {
            -m
        } else {
            m
        }
    }

    /// `f(..)`, or `None` if it panics
    fn model<T>(f: impl FnOnce() -> T + std::panic::UnwindSafe) -> Option<T> {
        std::panic::catch_unwind(f).ok()
    }

    fn in_model(v: &BigInt) -> bool {
        v.magnitude().bits() <= 256
    }

    /// Values across the model: primitive values, and sums and products of them
    fn spec_int() -> impl Strategy<Value = SpecInt> {
        let edge = prop_oneof![
            Just(0i128),
            Just(1),
            Just(-1),
            Just(i128::MAX),
            Just(i128::MIN),
            Just(u64::MAX as i128),
        ];
        let prim = prop_oneof![
            any::<i128>().prop_map(SpecInt::from),
            any::<u128>().prop_map(SpecInt::from),
            any::<i8>().prop_map(SpecInt::from),
            edge.prop_map(SpecInt::from),
            Just(SpecInt::from(u128::MAX)),
        ];
        let prim2 = prim.clone();
        prop_oneof![
            3 => prim,
            1 => (prim2.clone(), prim2.clone()).prop_filter_map("in the model", |(a, b)| {
                model(|| mul(a, b))
            }),
            1 => (prim2.clone(), prim2).prop_filter_map("in the model", |(a, b)| {
                model(|| add(a, b))
            }),
        ]
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(4096))]

        #[test]
        fn arithmetic_agrees(a in spec_int(), b in spec_int()) {
            let (ba, bb) = (to_big(a), to_big(b));
            for (name, m, exact) in [
                ("add", model(|| add(a, b)), big::add(&ba, &bb)),
                ("sub", model(|| sub(a, b)), big::sub(&ba, &bb)),
                ("mul", model(|| mul(a, b)), big::mul(&ba, &bb)),
                ("neg", model(|| neg(a)), big::neg(&ba)),
            ] {
                match m {
                    Some(m) => prop_assert_eq!(to_big(m), exact, "{}", name),
                    None => prop_assert!(!in_model(&exact), "{}: {} is in the model", name, exact),
                }
            }
            prop_assert_eq!(lt(a, b), big::lt(&ba, &bb));
            prop_assert_eq!(le(a, b), big::le(&ba, &bb));
            prop_assert_eq!(eq(a, b), big::eq(&ba, &bb));
            prop_assert_eq!(a.to_string().len() > 0, true);
        }

        #[test]
        fn division_agrees(a in spec_int(), b in spec_int()) {
            prop_assume!(!b.is_zero());
            let (ba, bb) = (to_big(a), to_big(b));
            let beyond = a.hi != 0 || b.hi != 0;
            for (name, m, exact) in [
                ("div", model(|| div(a, b)), big::div(&ba, &bb)),
                ("rem", model(|| rem(a, b)), big::rem(&ba, &bb)),
            ] {
                match m {
                    Some(m) => prop_assert_eq!(to_big(m), exact, "{}", name),
                    None => prop_assert!(beyond, "{} panicked within 128 bits", name),
                }
            }
        }

        #[test]
        fn bitwise_agrees(a in spec_int(), b in spec_int()) {
            let (ba, bb) = (to_big(a), to_big(b));
            for (name, m, exact) in [
                ("bitand", model(|| bitand(a, b)), big::bitand(&ba, &bb)),
                ("bitor", model(|| bitor(a, b)), big::bitor(&ba, &bb)),
                ("bitxor", model(|| bitxor(a, b)), big::bitxor(&ba, &bb)),
            ] {
                match m {
                    Some(m) => prop_assert_eq!(to_big(m), exact, "{}", name),
                    None => prop_assert!(!in_model(&exact), "{}: {} is in the model", name, exact),
                }
            }
        }

        #[test]
        fn shifts_agree(a in spec_int(), n in prop_oneof![0u32..300, Just(127), Just(128), Just(255)]) {
            let ba = to_big(a);
            match model(|| shl(a, n)) {
                Some(m) => prop_assert_eq!(to_big(m), big::shl(&ba, n)),
                None => prop_assert!(!in_model(&big::shl(&ba, n))),
            }
            prop_assert_eq!(to_big(shr(a, n)), big::shr(&ba, n));
        }

        #[test]
        fn casts_agree(a in spec_int()) {
            let ba = to_big(a);
            prop_assert_eq!(model(|| to_u8(a)), model(|| big::to_u8(&ba)));
            prop_assert_eq!(model(|| to_i8(a)), model(|| big::to_i8(&ba)));
            prop_assert_eq!(model(|| to_u64(a)), model(|| big::to_u64(&ba)));
            prop_assert_eq!(model(|| to_i64(a)), model(|| big::to_i64(&ba)));
            prop_assert_eq!(model(|| to_u128(a)), model(|| big::to_u128(&ba)));
            prop_assert_eq!(model(|| to_i128(a)), model(|| big::to_i128(&ba)));
        }
    }

    #[test]
    fn products_of_u128_are_exact() {
        let m = mul(u128::MAX, u128::MAX);
        assert_eq!(to_big(m), BigInt::from(u128::MAX) * BigInt::from(u128::MAX));
        assert!(gt(m, u128::MAX));
        assert!(eq(sub(add(u128::MAX, 1u8), 1u8), u128::MAX));
        assert_eq!(to_u128(div(u128::MAX, 1u8)), u128::MAX);
        assert_eq!(to_i128(sub(div(i128::MIN, -1i8), 1u8)), i128::MAX);
    }

    #[test]
    fn beyond_the_model_panics() {
        let m = mul(u128::MAX, u128::MAX);
        assert!(model(|| add(m, m)).is_none());
        assert!(model(|| mul(m, 2u8)).is_none());
        assert!(model(|| div(m, 3u8)).is_none());
    }
}
