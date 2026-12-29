mod common;
use common::*;

// Pins `requires` lowering to `kani::assume` and the 256-bit spec-int model.
test_kani_one_file! {
    #[test] kani_proves_clean_contract vcheck_code! {
        #[vcheck(mode = "kani")]
        fn safe_double(x: u32) -> (r: u32)
            requires x <= u32::MAX / 2,
            ensures r == x * 2,
        {
            x + x
        }

        #[vcheck(mode = "kani")]
        fn clamped_sum(a: u16, b: u16) -> (r: u32)
            ensures
                r == a as u32 + b as u32,
                r <= 0x1FFFE,
        {
            a as u32 + b as u32
        }
    } => KaniOutcome::Proves
}

// The product of two `u64`s exceeds `i128` but fits the 256-bit model of `int`.
test_kani_one_file! {
    #[test] kani_proves_contract_beyond_i128 vcheck_code! {
        #[vcheck(mode = "kani")]
        fn widening_mul(x: u64, y: u64) -> (r: u128)
            ensures r == x * y,
        {
            x as u128 * y as u128
        }
    } => KaniOutcome::Proves
}

// Refutation shows the proving case is not vacuous and the assume does not over-constrain.
test_kani_one_file! {
    #[test] kani_refutes_broken_contract vcheck_code! {
        #[vcheck(mode = "kani")]
        fn double_wrong(x: u32) -> (r: u32)
            requires x <= u32::MAX / 2,
            ensures r == x * 2,
        {
            x // BUG: not doubled
        }
    } => KaniOutcome::Refutes
}

// Plain `cargo test` drives `cargo kani --tests` via the emitted report test.
test_kani_report_one_file! {
    #[test] cargo_test_proves_via_report vcheck_code! {
        #[vcheck(mode = "kani")]
        fn safe_shift(x: u8) -> (r: u16)
            requires x <= 8,
            ensures r == (1u16 << x) as u16,
        {
            1u16 << x
        }
    } => HarnessOutcome::PassWithKaniReport { harnesses: 1 }
}

// The needle pins the kani verdict, not the random smoke.
test_kani_report_one_file! {
    #[test] cargo_test_refutes_via_report vcheck_code! {
        #[vcheck(mode = "kani")]
        fn off_by_one(x: u32) -> (r: u32)
            requires x < 1000,
            ensures r == x + 1,
        {
            // BUG: only at 999, which random smoke is unlikely to hit.
            if x == 999 { 0 } else { x + 1 }
        }
    } => HarnessOutcome::FailsHarnessWith { needle: "REFUTED" }
}

// The explicit opt-out knob passes with a disabled note, never a silent skip.
test_bolero_one_file! {
    #[test] kani_tier_disabled_by_knob_passes vcheck_code! {
        #[vcheck(mode = "kani")]
        fn ident(x: u8) -> (r: u8)
            ensures r == x,
        {
            x
        }
    } => HarnessOutcome::Pass { harnesses: 1 }
}

// `unwind = N` bounds the loop; 6 iterations need a bound of 7.
test_kani_one_file! {
    #[test] kani_unwind_bounds_loop vcheck_code! {
        #[vcheck(mode = "kani", unwind = 7)]
        fn count_up(x: u8) -> (r: u8)
            requires x <= 6,
            ensures r == x,
        {
            let mut r = 0u8;
            while r < x {
                r += 1;
            }
            r
        }
    } => KaniOutcome::Proves
}

// A bound that is too small fails the unwinding assertion instead of passing.
test_kani_one_file! {
    #[test] kani_unwind_too_small_fails vcheck_code! {
        #[vcheck(mode = "kani", unwind = 3)]
        fn count_up_short(x: u8) -> (r: u8)
            requires x <= 6,
            ensures r == x,
        {
            let mut r = 0u8;
            while r < x {
                r += 1;
            }
            r
        }
    } => KaniOutcome::Refutes
}

// `collection_max = N` bounds the generated `Vec`, so `unwind` can stay small.
test_kani_one_file! {
    #[test] kani_collection_max_bounds_vec vcheck_code! {
        #[vcheck(mode = "kani", unwind = 6, collection_max = 4)]
        fn count_elems(v: Vec<u8>) -> (r: usize)
            ensures r == v.len(),
        {
            let mut r = 0usize;
            while r < v.len() {
                r += 1;
            }
            r
        }
    } => KaniOutcome::Proves
}
