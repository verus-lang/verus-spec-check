//! Runtime mirror of Verus `int`: contract arithmetic routes here so it cannot overflow like Rust primitives.
//! Narrowing `to_$T` panics out of range, since that is a real spec bug (Verus obligates in-range casts).

use num_bigint::BigInt;

pub type SpecInt = BigInt;

pub trait IntoSpecInt {
    fn into_spec_int(self) -> SpecInt;
}

macro_rules! impl_into_spec_int {
    ($($t:ty),* $(,)?) => {
        $(
            impl IntoSpecInt for $t {
                #[inline]
                fn into_spec_int(self) -> SpecInt {
                    SpecInt::from(self)
                }
            }
        )*
    };
}

impl_into_spec_int!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize);

impl IntoSpecInt for SpecInt {
    #[inline]
    fn into_spec_int(self) -> SpecInt {
        self
    }
}

impl IntoSpecInt for &SpecInt {
    #[inline]
    fn into_spec_int(self) -> SpecInt {
        self.clone()
    }
}

/// `as int` / `as nat`: promotes into the math-int domain until an explicit narrowing cast.
#[inline]
pub fn lift(x: impl IntoSpecInt) -> SpecInt {
    x.into_spec_int()
}

/// Default `realize` for `#[vcheck_view]` types whose `Display` is their mathematical value.
#[inline]
pub fn from_display<T: core::fmt::Display + ?Sized>(t: &T) -> SpecInt {
    let s = t.to_string();
    s.parse::<SpecInt>().unwrap_or_else(|_| {
        panic!(
            "verus_spec_check: #[vcheck_view] default `realize` failed: `{}` is not a decimal \
             integer. Supply an explicit `realize = <fn>` for this type.",
            s
        )
    })
}

#[inline]
pub fn add(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    a.into_spec_int() + b.into_spec_int()
}

#[inline]
pub fn sub(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    a.into_spec_int() - b.into_spec_int()
}

#[inline]
pub fn mul(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    a.into_spec_int() * b.into_spec_int()
}

/// Euclidean (Verus semantics), not BigInt's native truncated `/`; differs for negative operands.
#[inline]
pub fn div(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    use num_traits::Euclid;
    let b = b.into_spec_int();
    if b.sign() == num_bigint::Sign::NoSign {
        panic!("__vcheck_int::div: division by zero in contract evaluation");
    }
    a.into_spec_int().div_euclid(&b)
}

#[inline]
pub fn rem(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    use num_traits::Euclid;
    let b = b.into_spec_int();
    if b.sign() == num_bigint::Sign::NoSign {
        panic!("__vcheck_int::rem: modulo by zero in contract evaluation");
    }
    a.into_spec_int().rem_euclid(&b)
}

#[inline]
pub fn neg(a: impl IntoSpecInt) -> SpecInt {
    -a.into_spec_int()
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
    ($name:ident, $t:ty, $to_fn:ident) => {
        #[inline]
        pub fn $name(x: impl IntoSpecInt) -> $t {
            use num_traits::ToPrimitive;
            let x = x.into_spec_int();
            x.$to_fn().unwrap_or_else(|| {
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

to_int!(to_u8, u8, to_u8);
to_int!(to_u16, u16, to_u16);
to_int!(to_u32, u32, to_u32);
to_int!(to_u64, u64, to_u64);
to_int!(to_u128, u128, to_u128);
to_int!(to_usize, usize, to_usize);
to_int!(to_i8, i8, to_i8);
to_int!(to_i16, i16, to_i16);
to_int!(to_i32, i32, to_i32);
to_int!(to_i64, i64, to_i64);
to_int!(to_i128, i128, to_i128);
to_int!(to_isize, isize, to_isize);

// Shift in BigInt; a later `as $T` truncates to match the spec's wrapped result.
#[inline]
pub fn shl(a: impl IntoSpecInt, n: impl IntoSpecInt) -> SpecInt {
    use num_traits::ToPrimitive;
    let a = a.into_spec_int();
    let n = n.into_spec_int();
    let n = n
        .to_u32()
        .unwrap_or_else(|| panic!("__vcheck_int::shl: shift count out of range for u32: {}", n));
    a << n
}

#[inline]
pub fn shr(a: impl IntoSpecInt, n: impl IntoSpecInt) -> SpecInt {
    use num_traits::ToPrimitive;
    let a = a.into_spec_int();
    let n = n.into_spec_int();
    let n = n
        .to_u32()
        .unwrap_or_else(|| panic!("__vcheck_int::shr: shift count out of range for u32: {}", n));
    a >> n
}

#[inline]
pub fn bitand(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    a.into_spec_int() & b.into_spec_int()
}

#[inline]
pub fn bitor(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    a.into_spec_int() | b.into_spec_int()
}

#[inline]
pub fn bitxor(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    a.into_spec_int() ^ b.into_spec_int()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn add_widens_past_u8() {
        assert!(gt(add(80u8, 176u8), 255u8));
        assert!(eq(add(80u8, 176u8), 256u16));
    }

    #[test]
    fn add_widens_past_u128() {
        let max = SpecInt::from(u128::MAX);
        let sum = add(&max, &max);
        assert!(gt(sum, u128::MAX));
    }

    #[test]
    fn narrow_in_range() {
        assert_eq!(to_u8(add(100u8, 100u8)), 200u8);
    }

    #[test]
    #[should_panic(expected = "out of range")]
    fn narrow_out_of_range_panics() {
        let _ = to_u8(add(200u8, 200u8));
    }

    #[test]
    fn sub_goes_negative() {
        assert!(lt(sub(5u8, 10u8), 0i32));
        assert!(eq(sub(5u8, 10u8), -5i32));
    }

    #[test]
    fn mixed_signed_unsigned() {
        assert!(lt(add(2u8, -10i8), 0i32));
    }
}

// Differential tests: oracles are `i128` widening and std `div_euclid`, a code path independent of BigInt.
#[cfg(test)]
mod lift_tests {
    use super::*;
    use proptest::prelude::*;

    fn small_signed() -> impl Strategy<Value = i64> {
        prop_oneof![
            3 => Just(i64::MIN),
            3 => Just(i64::MIN + 1),
            3 => Just(-1i64),
            3 => Just(0i64),
            3 => Just(1i64),
            3 => Just(i64::MAX - 1),
            3 => Just(i64::MAX),
            14 => any::<i64>(),
        ]
    }

    fn small_unsigned() -> impl Strategy<Value = u64> {
        prop_oneof![
            3 => Just(0u64),
            3 => Just(1u64),
            3 => Just(u64::MAX - 1),
            3 => Just(u64::MAX),
            18 => any::<u64>(),
        ]
    }

    fn nonzero_signed() -> impl Strategy<Value = i64> {
        small_signed().prop_filter("nonzero", |x| *x != 0)
    }

    fn nonzero_unsigned() -> impl Strategy<Value = u64> {
        small_unsigned().prop_filter("nonzero", |x| *x != 0)
    }

    proptest! {
        #[test]
        fn add_matches_i128_oracle(a in small_signed(), b in small_signed()) {
            let lifted = add(a, b);
            let oracle = a as i128 + b as i128;
            prop_assert!(eq(&lifted, oracle));
        }

        #[test]
        fn sub_matches_i128_oracle(a in small_signed(), b in small_signed()) {
            let lifted = sub(a, b);
            let oracle = a as i128 - b as i128;
            prop_assert!(eq(&lifted, oracle));
        }

        #[test]
        fn mul_matches_i128_oracle(a in small_signed(), b in small_signed()) {
            let lifted = mul(a, b);
            let oracle = a as i128 * b as i128;
            prop_assert!(eq(&lifted, oracle));
        }

        #[test]
        fn div_matches_rust_euclid_signed(
            a in small_signed(),
            b in nonzero_signed(),
        ) {
            // `i64::MIN / -1` overflows the oracle but not SpecInt (which matches Verus).
            prop_assume!(!(a == i64::MIN && b == -1));
            let lifted = div(a, b);
            let oracle: i64 = a.div_euclid(b);
            prop_assert!(eq(&lifted, oracle));
        }

        #[test]
        fn rem_matches_rust_euclid_signed(
            a in small_signed(),
            b in nonzero_signed(),
        ) {
            prop_assume!(!(a == i64::MIN && b == -1));
            let lifted = rem(a, b);
            let oracle: i64 = a.rem_euclid(b);
            prop_assert!(eq(&lifted, oracle));
        }

        #[test]
        fn div_matches_rust_unsigned(
            a in small_unsigned(),
            b in nonzero_unsigned(),
        ) {
            let lifted = div(a, b);
            let oracle: u64 = a.div_euclid(b);
            prop_assert!(eq(&lifted, oracle));
        }

        #[test]
        fn rem_matches_rust_unsigned(
            a in small_unsigned(),
            b in nonzero_unsigned(),
        ) {
            let lifted = rem(a, b);
            let oracle: u64 = a.rem_euclid(b);
            prop_assert!(eq(&lifted, oracle));
        }

        /// Euclidean identity: `a == q*b + r` with `0 <= r < |b|`.
        #[test]
        fn div_rem_identity_signed(
            a in small_signed(),
            b in nonzero_signed(),
        ) {
            prop_assume!(!(a == i64::MIN && b == -1));
            let q = div(a, b);
            let r = rem(a, b);
            let recovered = add(mul(&q, b), &r);
            prop_assert!(eq(&recovered, a));
            prop_assert!(ge(&r, 0i64));
            let abs_b = if b < 0 { neg(b) } else { lift(b) };
            prop_assert!(lt(&r, &abs_b));
        }

        #[test]
        fn div_rem_identity_unsigned(
            a in small_unsigned(),
            b in nonzero_unsigned(),
        ) {
            let q = div(a, b);
            let r = rem(a, b);
            let recovered = add(mul(&q, b), &r);
            prop_assert!(eq(&recovered, a));
            prop_assert!(ge(&r, 0u64));
            prop_assert!(lt(&r, b));
        }

        #[test]
        fn neg_matches_sub_from_zero(a in small_signed()) {
            let lifted = neg(a);
            let oracle = sub(0i64, a);
            prop_assert!(eq(&lifted, &oracle));
        }
    }

    proptest! {
        #[test]
        fn lt_matches_i128(a in small_signed(), b in small_signed()) {
            prop_assert_eq!(lt(a, b), (a as i128) < (b as i128));
        }

        #[test]
        fn le_matches_i128(a in small_signed(), b in small_signed()) {
            prop_assert_eq!(le(a, b), (a as i128) <= (b as i128));
        }

        #[test]
        fn gt_matches_i128(a in small_signed(), b in small_signed()) {
            prop_assert_eq!(gt(a, b), (a as i128) > (b as i128));
        }

        #[test]
        fn ge_matches_i128(a in small_signed(), b in small_signed()) {
            prop_assert_eq!(ge(a, b), (a as i128) >= (b as i128));
        }

        #[test]
        fn eq_matches_i128(a in small_signed(), b in small_signed()) {
            prop_assert_eq!(eq(a, b), (a as i128) == (b as i128));
        }

        #[test]
        fn ne_matches_i128(a in small_signed(), b in small_signed()) {
            prop_assert_eq!(ne(a, b), (a as i128) != (b as i128));
        }

        #[test]
        fn lt_mixed_signed_unsigned(a in small_signed(), b in small_unsigned()) {
            prop_assert_eq!(lt(a, b), (a as i128) < (b as i128));
        }
    }

    proptest! {
        #[test]
        fn shl_matches_multiply(
            a in small_signed(),
            n in 0u32..32,
        ) {
            let lifted = shl(a, n);
            let oracle = (a as i128) << n;
            prop_assert!(eq(&lifted, oracle));
        }

        /// BigInt `>>` on negatives is arithmetic shift, matching Rust's `i64 >> n`.
        #[test]
        fn shr_matches_divide(
            a in small_signed(),
            n in 0u32..32,
        ) {
            let lifted = shr(a, n);
            let oracle = (a as i128) >> n;
            prop_assert!(eq(&lifted, oracle));
        }
    }

    proptest! {
        #[test]
        fn to_u8_matches_as_cast_in_range(x in 0u8..=255u8) {
            prop_assert_eq!(to_u8(x), x);
            if x < 100 {
                prop_assert_eq!(to_u8(add(x, 10u8)), x + 10);
            }
        }

        #[test]
        fn to_i8_matches_as_cast_in_range(x in i8::MIN..=i8::MAX) {
            prop_assert_eq!(to_i8(x), x);
        }

        #[test]
        fn to_u32_roundtrip(x in any::<u32>()) {
            prop_assert_eq!(to_u32(x), x);
        }

        #[test]
        fn to_i64_roundtrip(x in any::<i64>()) {
            prop_assert_eq!(to_i64(x), x);
        }

        #[test]
        fn to_u128_roundtrip(x in any::<u128>()) {
            prop_assert_eq!(to_u128(x), x);
        }

        #[test]
        fn to_u8_after_add_in_range(a in 0u8..=127u8, b in 0u8..=127u8) {
            prop_assert_eq!(to_u8(add(a, b)), a + b);
        }
    }

    proptest! {
        #[test]
        fn to_u8_panics_when_out_of_range(
            a in 128u8..=255u8,
            b in 128u8..=255u8,
        ) {
            // `#[should_panic]` does not work inside `proptest!`.
            let result = std::panic::catch_unwind(|| to_u8(add(a, b)));
            prop_assert!(result.is_err());
        }
    }

    // Wrapping formulas the engine inlines must equal Rust's `wrapping_*` for all inputs.
    proptest! {
        #[test]
        fn inlined_wrapping_add_matches_intrinsic(
            x in any::<u8>(),
            y in any::<u8>(),
        ) {
            let lifted = to_u8(rem(add(x, y), 256u32));
            let oracle = x.wrapping_add(y);
            prop_assert_eq!(lifted, oracle);
        }

        #[test]
        fn inlined_wrapping_sub_matches_intrinsic(
            x in any::<u8>(),
            y in any::<u8>(),
        ) {
            let lifted = to_u8(rem(sub(x, y), 256u32));
            let oracle = x.wrapping_sub(y);
            prop_assert_eq!(lifted, oracle);
        }

        #[test]
        fn inlined_wrapping_mul_matches_intrinsic(
            x in any::<u8>(),
            y in any::<u8>(),
        ) {
            let lifted = to_u8(rem(mul(x, y), 256u32));
            let oracle = x.wrapping_mul(y);
            prop_assert_eq!(lifted, oracle);
        }

        #[test]
        fn inlined_wrapping_add_i8_matches_intrinsic(
            x in any::<i8>(),
            y in any::<i8>(),
        ) {
            let r = rem(add(x, y), 256u32);  // [0, 256)
            let lifted_si = if gt(&r, i8::MAX) {
                sub(&r, 256u32)
            } else {
                r
            };
            let lifted = to_i8(lifted_si);
            let oracle = x.wrapping_add(y);
            prop_assert_eq!(lifted, oracle);
        }

        #[test]
        fn inlined_wrapping_mul_i8_matches_intrinsic(
            x in any::<i8>(),
            y in any::<i8>(),
        ) {
            let r = rem(mul(x, y), 256u32);
            let lifted_si = if gt(&r, i8::MAX) {
                sub(&r, 256u32)
            } else {
                r
            };
            let lifted = to_i8(lifted_si);
            let oracle = x.wrapping_mul(y);
            prop_assert_eq!(lifted, oracle);
        }
    }

    proptest! {
        #[test]
        fn bitand_matches_u64(a in any::<u64>(), b in any::<u64>()) {
            prop_assert!(eq(bitand(a, b), a & b));
        }

        #[test]
        fn bitor_matches_u64(a in any::<u64>(), b in any::<u64>()) {
            prop_assert!(eq(bitor(a, b), a | b));
        }

        #[test]
        fn bitxor_matches_u64(a in any::<u64>(), b in any::<u64>()) {
            prop_assert!(eq(bitxor(a, b), a ^ b));
        }
    }
}
