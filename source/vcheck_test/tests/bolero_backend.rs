mod common;
use common::*;

test_bolero_one_file! {
    #[test] mode_spellings vcheck_code! {
        #[vcheck(mode = "fuzz")]
        fn safe_double(x: u32) -> (r: u32)
            requires x <= u32::MAX / 2,
            ensures r == x * 2,
        {
            x + x
        }

        #[vcheck(mode = "fuzz")]
        fn triple_sum(a: u8, b: u8, c: u8) -> (r: u32)
            ensures r == a as u32 + b as u32 + c as u32,
        {
            a as u32 + b as u32 + c as u32
        }

        // Under plain `cargo test` kani mode runs as a random smoke test.
        #[vcheck(mode = "kani")]
        fn safe_add_kani(a: u16, b: u16) -> (r: u32)
            ensures r == a as u32 + b as u32,
        {
            a as u32 + b as u32
        }

        // Legacy spelling plus the zero-parameter generator path.
        #[vcheck(backend = "bolero")]
        fn always_seven() -> (r: u32)
            ensures r == 7,
        {
            7
        }
    } => HarnessOutcome::Pass { harnesses: 4 }
}

test_bolero_one_file! {
    #[test] precondition_and_collections vcheck_code! {
        #[vcheck(backend = "bolero")]
        fn midpoint(a: u32, b: u32) -> (m: u32)
            requires a <= b,
            ensures a <= m, m <= b,
        {
            a + (b - a) / 2
        }

        #[vcheck(backend = "bolero")]
        fn append_vec(a: &[i64], b: &[i64]) -> (r: Vec<i64>)
            ensures r.len() == a.len() + b.len(),
        {
            let mut r: Vec<i64> = Vec::new();
            let mut i: usize = 0;
            while i < a.len()
                invariant
                    i <= a.len(),
                    r.len() == i,
                decreases a.len() - i,
            {
                r.push(a[i]);
                i += 1;
            }
            let mut j: usize = 0;
            while j < b.len()
                invariant
                    j <= b.len(),
                    r.len() == a.len() + j,
                decreases b.len() - j,
            {
                r.push(b[j]);
                j += 1;
            }
            r
        }
    } => HarnessOutcome::Pass { harnesses: 2 }
}

// NaN and infinite floats are unspecified in Verus, so the harness skips them.
test_bolero_one_file! {
    #[test] real_and_float_bridging vcheck_code! {
        #[vcheck(mode = "fuzz")]
        fn double_via_real(x: u32) -> (r: u64)
            ensures (r as real) == (x as real) * 2real,
        {
            x as u64 * 2
        }

        #[vcheck]
        fn float_identity(x: f64) -> (r: f64)
            ensures (r as real) == (x as real),
        {
            x
        }

        #[vcheck]
        fn half_floor(x: u32) -> (r: u32)
            ensures r as int == ((x as real) / 2real).floor(),
        {
            x / 2
        }
    } => HarnessOutcome::Pass { harnesses: 3 }
}

// Shows the passing cases above are not a no-op.
test_bolero_one_file! {
    #[test] broken_contract_is_caught vcheck_code! {
        #[vcheck(mode = "fuzz")]
        fn double_wrong(x: u32) -> (r: u32)
            requires x <= u32::MAX / 2,
            ensures r == x * 2,
        {
            x // BUG: not doubled
        }
    } => HarnessOutcome::FailsHarness
}
