//! Runtime mirror of Verus `real` as exact `BigRational` (`f64` rounding would break exact equalities).
//! Unspecified cases (`real / 0`, non-finite floats) mark the clause undefined so the harness skips.

use std::cell::Cell;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;

pub type SpecReal = BigRational;

// Thread-local flag instead of threading `Option` through every real expression.
thread_local! {
    static UNDEFINED: Cell<bool> = const { Cell::new(false) };
}

#[inline]
pub fn reset_defined() {
    UNDEFINED.with(|u| u.set(false));
}

/// False iff an unspecified real op occurred since [`reset_defined`]; the harness then skips.
#[inline]
pub fn is_defined() -> bool {
    UNDEFINED.with(|u| !u.get())
}

#[inline]
fn mark_undefined() {
    UNDEFINED.with(|u| u.set(true));
}

/// Floats are excluded: their conversion is fallible.
pub trait IntoSpecReal {
    fn into_spec_real(self) -> SpecReal;
}

macro_rules! impl_into_spec_real {
    ($($t:ty),* $(,)?) => {
        $(
            impl IntoSpecReal for $t {
                #[inline]
                fn into_spec_real(self) -> SpecReal {
                    BigRational::from(BigInt::from(self))
                }
            }
        )*
    };
}

impl_into_spec_real!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize);

impl IntoSpecReal for BigInt {
    #[inline]
    fn into_spec_real(self) -> SpecReal {
        BigRational::from(self)
    }
}

impl IntoSpecReal for SpecReal {
    #[inline]
    fn into_spec_real(self) -> SpecReal {
        self
    }
}

impl IntoSpecReal for &SpecReal {
    #[inline]
    fn into_spec_real(self) -> SpecReal {
        self.clone()
    }
}

// Floats included so `x as real` lowers to one `cast(x)` without type info.
impl IntoSpecReal for f64 {
    #[inline]
    fn into_spec_real(self) -> SpecReal {
        from_f64(self)
    }
}

impl IntoSpecReal for f32 {
    #[inline]
    fn into_spec_real(self) -> SpecReal {
        from_f32(self)
    }
}

#[inline]
pub fn cast(x: impl IntoSpecReal) -> SpecReal {
    x.into_spec_real()
}

/// Exact decimal `real` literal: `0.1real` is `1/10`, not the `f64` approximation.
pub fn from_str(s: &str) -> SpecReal {
    let (sign, s) = match s.strip_prefix('-') {
        Some(rest) => (-1, rest),
        None => (1, s.trim_start_matches('+')),
    };
    let (int_part, frac_part) = match s.split_once('.') {
        Some((i, f)) => (i, f),
        None => (s, ""),
    };
    let mut digits = String::new();
    digits.push_str(int_part);
    digits.push_str(frac_part);
    if digits.is_empty() {
        digits.push('0');
    }
    let numer = digits
        .parse::<BigInt>()
        .unwrap_or_else(|_| panic!("verus_spec_check: malformed real literal `{s}`"));
    let denom = num_traits::pow(BigInt::from(10u8), frac_part.len());
    BigRational::new(BigInt::from(sign) * numer, denom)
}

#[inline]
pub fn lift(x: impl IntoSpecReal) -> SpecReal {
    x.into_spec_real()
}

#[inline]
pub fn from_int(x: impl IntoSpecReal) -> SpecReal {
    x.into_spec_real()
}

/// Non-finite floats mark the clause undefined and return placeholder `0`.
#[inline]
pub fn from_f64(f: f64) -> SpecReal {
    match BigRational::from_float(f) {
        Some(r) => r,
        None => {
            mark_undefined();
            BigRational::zero()
        }
    }
}

#[inline]
pub fn from_f32(f: f32) -> SpecReal {
    match BigRational::from_float(f) {
        Some(r) => r,
        None => {
            mark_undefined();
            BigRational::zero()
        }
    }
}

#[inline]
pub fn add(a: impl IntoSpecReal, b: impl IntoSpecReal) -> SpecReal {
    a.into_spec_real() + b.into_spec_real()
}

#[inline]
pub fn sub(a: impl IntoSpecReal, b: impl IntoSpecReal) -> SpecReal {
    a.into_spec_real() - b.into_spec_real()
}

#[inline]
pub fn mul(a: impl IntoSpecReal, b: impl IntoSpecReal) -> SpecReal {
    a.into_spec_real() * b.into_spec_real()
}

/// Zero divisor marks the clause undefined and returns placeholder `0`; never panics.
#[inline]
pub fn div(a: impl IntoSpecReal, b: impl IntoSpecReal) -> SpecReal {
    let b = b.into_spec_real();
    if b.is_zero() {
        mark_undefined();
        BigRational::zero()
    } else {
        a.into_spec_real() / b
    }
}

#[inline]
pub fn neg(a: impl IntoSpecReal) -> SpecReal {
    -a.into_spec_real()
}

#[inline]
pub fn floor(a: impl IntoSpecReal) -> BigInt {
    a.into_spec_real().floor().to_integer()
}

#[inline]
pub fn lt(a: impl IntoSpecReal, b: impl IntoSpecReal) -> bool {
    a.into_spec_real() < b.into_spec_real()
}

#[inline]
pub fn le(a: impl IntoSpecReal, b: impl IntoSpecReal) -> bool {
    a.into_spec_real() <= b.into_spec_real()
}

#[inline]
pub fn gt(a: impl IntoSpecReal, b: impl IntoSpecReal) -> bool {
    a.into_spec_real() > b.into_spec_real()
}

#[inline]
pub fn ge(a: impl IntoSpecReal, b: impl IntoSpecReal) -> bool {
    a.into_spec_real() >= b.into_spec_real()
}

#[inline]
pub fn eq(a: impl IntoSpecReal, b: impl IntoSpecReal) -> bool {
    a.into_spec_real() == b.into_spec_real()
}

#[inline]
pub fn ne(a: impl IntoSpecReal, b: impl IntoSpecReal) -> bool {
    a.into_spec_real() != b.into_spec_real()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn r(n: i64, d: i64) -> SpecReal {
        BigRational::new(BigInt::from(n), BigInt::from(d))
    }

    #[test]
    fn int_to_real_exact_and_arithmetic() {
        reset_defined();
        assert_eq!(from_int(5i64), r(5, 1));
        let third = div(from_int(1u8), from_int(3u8));
        assert!(is_defined());
        assert!(eq(mul(&third, from_int(3u8)), from_int(1u8)));
    }

    #[test]
    fn div_by_zero_marks_undefined() {
        reset_defined();
        let _ = div(from_int(1u8), from_int(0u8));
        assert!(!is_defined(), "÷0 must mark the clause undefined");
        reset_defined();
        assert!(is_defined(), "reset clears the flag");
    }

    #[test]
    fn floor_rounds_toward_neg_inf() {
        assert_eq!(floor(r(7, 2)), BigInt::from(3));
        assert_eq!(floor(r(-7, 2)), BigInt::from(-4));
    }

    #[test]
    fn finite_float_exact_nonfinite_marks_undefined() {
        reset_defined();
        assert_eq!(from_f64(0.5), r(1, 2));
        assert_ne!(from_f64(0.1), r(1, 10));
        assert!(from_f32(0.25f32) == r(1, 4));
        assert!(is_defined(), "finite floats keep the clause defined");

        reset_defined();
        let _ = from_f64(f64::NAN);
        assert!(!is_defined());
        reset_defined();
        let _ = from_f64(f64::INFINITY);
        assert!(!is_defined());
        reset_defined();
        let _ = from_f32(f32::NEG_INFINITY);
        assert!(!is_defined());
    }

    #[test]
    fn mixed_int_and_float_compare() {
        assert!(eq(div(from_int(3u8), from_int(2u8)), from_f64(1.5)));
    }

    #[test]
    fn sub_lift_and_bigint_into() {
        assert_eq!(sub(from_int(5u8), from_int(2u8)), r(3, 1));
        assert_eq!(lift(4u8), r(4, 1));
        assert_eq!(BigInt::from(7).into_spec_real(), r(7, 1));
    }

    #[test]
    fn from_str_integer_and_sign_forms() {
        assert_eq!(from_str("42"), r(42, 1));
        assert_eq!(from_str("+1.5"), r(3, 2));
        assert_eq!(from_str("-3"), r(-3, 1));
        assert_eq!(from_str("0"), r(0, 1));
    }

    #[test]
    #[should_panic(expected = "malformed real literal")]
    fn from_str_malformed_panics() {
        let _ = from_str("1.2.3");
    }

    #[test]
    fn from_str_is_exact_decimal() {
        assert_eq!(from_str("0.1"), r(1, 10));
        assert_eq!(from_str("1.5"), r(3, 2));
        assert_eq!(from_str("100"), r(100, 1));
        assert_eq!(from_str("-0.25"), r(-1, 4));
        assert_ne!(from_str("0.1"), from_f64(0.1));
    }

    #[test]
    fn cast_dispatches_int_and_float() {
        reset_defined();
        assert_eq!(cast(3u32), r(3, 1));
        assert_eq!(cast(1.5f64), r(3, 2));
        assert!(is_defined());
        reset_defined();
        let _ = cast(f64::NAN);
        assert!(!is_defined(), "non-finite float cast marks undefined");
    }

    #[test]
    fn comparisons() {
        assert!(lt(from_int(1u8), from_int(2u8)));
        assert!(le(r(1, 2), r(1, 2)) && !lt(r(1, 2), r(1, 2)));
        assert!(gt(from_int(2u8), from_int(1u8)) && ge(from_int(2u8), from_int(2u8)));
        assert!(ne(r(1, 3), r(1, 4)));
        assert_eq!(neg(from_int(3u8)), r(-3, 1));
    }
}
