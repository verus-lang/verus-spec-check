//! `cfg(kani)` twin of `spec_int.rs`: `i128` instead of `BigInt`, since CBMC cannot bound BigInt's digit loops.
//! Exact while values fit in `i128`; beyond that it panics loudly rather than verify wrongly.

use num_bigint::BigInt;

pub type SpecInt = i128;

const RANGE_MSG: &str =
    "verus_spec_check: spec-int arithmetic exceeded the i128 modeling range under kani \
     (the kani tier models Verus `int` in i128; see spec_int_kani.rs)";

/// Inexact conversions (`u128` above `i128::MAX`, wide `BigInt`s) panic with the modeling-range message.
pub trait IntoSpecInt {
    fn into_spec_int(self) -> SpecInt;
}

macro_rules! impl_into_spec_int {
    ($($t:ty),* $(,)?) => {
        $(
            impl IntoSpecInt for $t {
                #[inline]
                fn into_spec_int(self) -> SpecInt {
                    self as i128
                }
            }
        )*
    };
}

impl_into_spec_int!(u8, u16, u32, u64, usize, i8, i16, i32, i64, i128, isize);

impl IntoSpecInt for u128 {
    #[inline]
    fn into_spec_int(self) -> SpecInt {
        i128::try_from(self).unwrap_or_else(|_| panic!("{}", RANGE_MSG))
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
        self.to_i128().unwrap_or_else(|| panic!("{}", RANGE_MSG))
    }
}

#[inline]
pub fn lift(x: impl IntoSpecInt) -> SpecInt {
    x.into_spec_int()
}

/// Default `realize` for `#[vcheck_view]` types; values past `i128` hit the modeling boundary.
#[inline]
pub fn from_display<T: core::fmt::Display + ?Sized>(t: &T) -> SpecInt {
    let s = t.to_string();
    s.parse::<SpecInt>().unwrap_or_else(|_| {
        panic!(
            "verus_spec_check: #[vcheck_view] default `realize` failed: `{}` is not a decimal \
             integer in the i128 modeling range (kani tier). Supply an explicit \
             `realize = <fn>` for this type.",
            s
        )
    })
}

#[inline]
pub fn add(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    a.into_spec_int()
        .checked_add(b.into_spec_int())
        .unwrap_or_else(|| panic!("{}", RANGE_MSG))
}

#[inline]
pub fn sub(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    a.into_spec_int()
        .checked_sub(b.into_spec_int())
        .unwrap_or_else(|| panic!("{}", RANGE_MSG))
}

#[inline]
pub fn mul(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    a.into_spec_int()
        .checked_mul(b.into_spec_int())
        .unwrap_or_else(|| panic!("{}", RANGE_MSG))
}

/// Euclidean, matching Verus spec `/`.
#[inline]
pub fn div(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    let b = b.into_spec_int();
    if b == 0 {
        panic!("__vcheck_int::div: division by zero in contract evaluation");
    }
    a.into_spec_int()
        .checked_div_euclid(b)
        .unwrap_or_else(|| panic!("{}", RANGE_MSG))
}

/// Euclidean, matching Verus spec `%`.
#[inline]
pub fn rem(a: impl IntoSpecInt, b: impl IntoSpecInt) -> SpecInt {
    let b = b.into_spec_int();
    if b == 0 {
        panic!("__vcheck_int::rem: modulo by zero in contract evaluation");
    }
    a.into_spec_int()
        .checked_rem_euclid(b)
        .unwrap_or_else(|| panic!("{}", RANGE_MSG))
}

#[inline]
pub fn neg(a: impl IntoSpecInt) -> SpecInt {
    a.into_spec_int()
        .checked_neg()
        .unwrap_or_else(|| panic!("{}", RANGE_MSG))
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
            <$t>::try_from(x).unwrap_or_else(|_| {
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

// Checked multiply so shifted-out bits hit the modeling boundary (native `<<` truncates).
#[inline]
pub fn shl(a: impl IntoSpecInt, n: impl IntoSpecInt) -> SpecInt {
    let a = a.into_spec_int();
    let n = n.into_spec_int();
    let n = u32::try_from(n)
        .unwrap_or_else(|_| panic!("__vcheck_int::shl: shift count out of range for u32: {}", n));
    if n >= 127 {
        // 2^127 is already unrepresentable; only a == 0 survives.
        if a == 0 {
            return 0;
        }
        panic!("{}", RANGE_MSG);
    }
    a.checked_mul(1i128 << n)
        .unwrap_or_else(|| panic!("{}", RANGE_MSG))
}

/// Counts >= 127 saturate to the sign (0 or -1), matching BigInt.
#[inline]
pub fn shr(a: impl IntoSpecInt, n: impl IntoSpecInt) -> SpecInt {
    let a = a.into_spec_int();
    let n = n.into_spec_int();
    let n = u32::try_from(n)
        .unwrap_or_else(|_| panic!("__vcheck_int::shr: shift count out of range for u32: {}", n));
    if n >= 127 {
        return if a < 0 { -1 } else { 0 };
    }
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
