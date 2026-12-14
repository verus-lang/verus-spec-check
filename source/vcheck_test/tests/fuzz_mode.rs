mod common;
use common::*;

// About 1e-5 odds for random sampling; only branch-guided search finds it reliably.
test_bolero_one_file! {
    #[test] guided_search_finds_gated_violation vcheck_code! {
        #[vcheck(mode = "fuzz")]
        fn gated(a: u8, b: u8, c: u8) -> (r: u8)
            requires a >= 250,
            ensures r == 0,
        {
            if b >= 250 {
                if c >= 250 {
                    77  // BUG: reachable only at the top of the gradient
                } else {
                    0
                }
            } else {
                0
            }
        }
    } => HarnessOutcome::FailsHarnessWith { needle: "found a contract violation" }
}

// Reports the original clause text, not the lowered `__vcheck_int` form.
test_bolero_one_file! {
    #[test] failure_reports_original_clause vcheck_code! {
        #[vcheck(mode = "fuzz")]
        fn double_wrong(x: u32) -> (r: u32)
            requires x <= u32::MAX / 2,
            ensures r == x * 2,
        {
            x // BUG: not doubled
        }
    } => HarnessOutcome::FailsHarnessWith { needle: "ensures clause failed: `r == x * 2`" }
}

test_bolero_one_file! {
    #[test] unsatisfiable_requires_is_vacuous vcheck_code! {
        #[vcheck(mode = "fuzz")]
        fn never_tested(x: u8) -> (r: u8)
            requires x as u16 > 300,
            ensures r == x,
        {
            x
        }
    } => HarnessOutcome::FailsHarnessWith { needle: "vacuous fuzz harness" }
}

// Pins the method twin path and `<SelfTy>_<fn>` suffixed naming.
test_bolero_one_file! {
    #[test] method_target_passes vcheck_code! {
        pub struct Counter { pub v: u8 }

        impl Counter {
            #[vcheck(mode = "fuzz")]
            pub fn saturating_step(&self, by: u8) -> (r: u8)
                requires by <= 100,
                ensures
                    self.v as u16 + by as u16 <= 255 ==> r == self.v + by,
                    self.v as u16 + by as u16 > 255 ==> r == 255,
            {
                if self.v as u16 + by as u16 <= 255 {
                    self.v + by
                } else {
                    255
                }
            }
        }
    } => HarnessOutcome::Pass { harnesses: 1 }
}
