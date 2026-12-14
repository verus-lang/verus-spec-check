mod common;
use common::*;

fn reachable_pair_snippet() -> String {
    vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 100)]
        fn abs_diff(a: u8, b: u8) -> (r: u8)
            ensures
                a >= b ==> r == a - b,
                a < b ==> r == b - a,
        {
            if a >= b {
                a - b
            } else {
                b - a
            }
        }

        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 100)]
        fn both_big(a: u8, b: u8) -> (r: bool)
            ensures r == (a > 10 && b > 10),
        {
            if a > 10 && b > 10 {
                true
            } else {
                false
            }
        }
    }
}

test_vcheck_one_file! {
    #[test] reachable_arms_pass_full_threshold reachable_pair_snippet()
        => HarnessOutcome::PassWithCovFuzzReport { harnesses: 2 }
}

test_verify_one_file! {
    #[test] verify_reachable_pair reachable_pair_snippet()
        => VerifyOutcome::Verifies
}

// Without a threshold, a `requires`-dead arm is reported but passes.
test_vcheck_one_file! {
    #[test] requires_excluded_arm_is_informational vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz]
        fn bounded_incr(x: u8) -> (r: u8)
            requires x <= 100,
            ensures r == x + 1,
        {
            if x > 100 {
                0
            } else {
                x + 1
            }
        }
    } => HarnessOutcome::PassWithCovFuzzReport { harnesses: 1 }
}

// With `threshold = 100`, a spec-excluded arm fails the run.
test_vcheck_one_file! {
    #[test] threshold_fails_on_spec_excluded_arm vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 100)]
        fn bounded_incr_gated(x: u8) -> (r: u8)
            requires x <= 100,
            ensures r == x + 1,
        {
            if x > 100 {
                0
            } else {
                x + 1
            }
        }
    } => HarnessOutcome::FailsHarness
}

test_vcheck_one_file! {
    #[test] match_and_loop_sites vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 100)]
        fn classify(x: u8) -> (r: u8)
            ensures
                x == 0 ==> r == 0,
                x == 1 ==> r == 1,
                x >= 2 ==> r == 2,
        {
            match x {
                0 => 0,
                1 => 1,
                _ => 2,
            }
        }

        // Loop invariants are stripped from the instrumented twin.
        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 100)]
        fn count_to(n: u8) -> (r: u8)
            ensures r == n,
        {
            let mut i: u8 = 0;
            while i < n
                invariant i <= n,
                decreases n - i,
            {
                i = i + 1;
            }
            i
        }
    } => HarnessOutcome::PassWithCovFuzzReport { harnesses: 2 }
}

// Only arms engaged by some ensures clause count, so an ablated clause fails the threshold.
test_vcheck_one_file! {
    #[test] spec_ablation_fails_threshold vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 100)]
        fn classify_ablated(x: u8) -> (r: u8)
            ensures
                x == 0 ==> r == 0,
                x == 1 ==> r == 1,
        {
            match x {
                0 => 0,
                1 => 1,
                _ => 2,
            }
        }
    } => HarnessOutcome::FailsHarness
}

test_vcheck_one_file! {
    #[test] spec_ablation_is_informational_without_threshold vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz]
        fn classify_ablated_info(x: u8) -> (r: u8)
            ensures
                x == 0 ==> r == 0,
                x == 1 ==> r == 1,
        {
            match x {
                0 => 0,
                1 => 1,
                _ => 2,
            }
        }
    } => HarnessOutcome::PassWithCovFuzzReport { harnesses: 1 }
}

// Engagement extraction survives an antecedent calling a user spec fn.
test_vcheck_one_file! {
    #[test] spec_fn_antecedent_engagement vcheck_code! {
        spec fn is_empty_seq(s: Seq<u8>) -> bool {
            s.len() == 0
        }

        #[vcheck]
        #[vcheck_cov_fuzz]
        fn first_or_default(v: Vec<u8>) -> (r: u8)
            ensures
                is_empty_seq(v.deep_view()) ==> r == 0,
                v.len() > 0 ==> r == v[0],
        {
            if v.len() == 0 {
                0
            } else {
                v[0]
            }
        }
    } => HarnessOutcome::PassWithCovFuzzReport { harnesses: 1 }
}

// Antecedents partitioning u8 make every reached arm spec-covered.
test_vcheck_one_file! {
    #[test] full_spec_covers_all_arms vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 100)]
        fn classify_full(x: u8) -> (r: u8)
            ensures
                x == 0 ==> r == 0,
                x == 1 ==> r == 1,
                x >= 2 ==> r == 2,
        {
            match x {
                0 => 0,
                1 => 1,
                _ => 2,
            }
        }
    } => HarnessOutcome::PassWithCovFuzzReport { harnesses: 1 }
}

// `skip` mutes one target; a branchless body stays informational.
test_vcheck_one_file! {
    #[test] skip_and_straight_line vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(skip)]
        fn muted(x: u8) -> (r: u8)
            ensures r >= x,
        {
            if x > 5 { x } else { x + 1 }
        }

        #[vcheck]
        #[vcheck_cov_fuzz]
        fn straight_line(x: u8) -> (r: u16)
            ensures r == x as u16 + 7,
        {
            x as u16 + 7
        }
    } => HarnessOutcome::PassWithCovFuzzReport { harnesses: 2 }
}

// An assume_specification target is classified external and reported as such.
test_vcheck_one_file! {
    #[test] assume_spec_target_is_external vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz]
        pub assume_specification [ u32::checked_add ](x: u32, y: u32) -> (r: Option<u32>)
            ensures
                r.is_some() ==> r.unwrap() == x + y,
                r.is_none() ==> x + y > u32::MAX,
        ;
    } => HarnessOutcome::PassWithCovFuzzReport { harnesses: 1 }
}

// A threshold on an unmeasured external target must not vacuously pass.
test_vcheck_one_file! {
    #[test] assume_spec_threshold_fails_unmeasured vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 90)]
        pub assume_specification [ u32::checked_mul ](x: u32, y: u32) -> (r: Option<u32>)
            ensures
                r.is_some() ==> r.unwrap() == x * y,
        ;
    } => HarnessOutcome::FailsHarness
}

// Dependency-crate tier: replays engaged inputs against a branch-instrumented local dep.
test_covext_one_file! {
    #[test] external_dep_measured_via_side_profile vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 100)]
        pub assume_specification [ covext_dep::classify ](x: u8) -> (r: u8)
            ensures
                x < 128 ==> r == 1,
                x >= 128 ==> r == 2,
        ;
    } => HarnessOutcome::PassWithCovFuzzReport { harnesses: 1 }
}

test_covext_one_file! {
    #[test] external_dep_spec_ablation_fails_threshold vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 100)]
        pub assume_specification [ covext_dep::classify ](x: u8) -> (r: u8)
            ensures
                x < 128 ==> r == 1,
        ;
    } => HarnessOutcome::FailsHarness
}

// Result-dependent antecedents are decided after the call.
test_covext_one_file! {
    #[test] external_result_dependent_full_spec_passes vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 100)]
        pub assume_specification [ covext_dep::classify ](x: u8) -> (r: u8)
            ensures
                r == 1 ==> x < 128,
                r == 2 ==> x >= 128,
        ;
    } => HarnessOutcome::PassWithCovFuzzReport { harnesses: 1 }
}

test_covext_one_file! {
    #[test] external_result_dependent_ablation_fails vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 100)]
        pub assume_specification [ covext_dep::classify ](x: u8) -> (r: u8)
            ensures
                r == 1 ==> x < 128,
        ;
    } => HarnessOutcome::FailsHarness
}

// std tier needs nightly rust-src and a ~10-minute first build; run with `--ignored`.
test_covext_one_file! {
    #[test]
    #[ignore = "std-tier external coverage: needs nightly + rust-src and a long first build"]
    external_std_target_measured_via_build_std vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 100)]
        pub assume_specification [ u32::checked_add ](x: u32, y: u32) -> (r: Option<u32>)
            ensures
                r.is_some() ==> r.unwrap() == x + y,
                r.is_none() ==> x + y > u32::MAX,
        ;
    } => HarnessOutcome::PassWithCovFuzzReport { harnesses: 1 }
}

// Method twin lowering (`self` -> `self_value`) and sampled user types.
test_vcheck_one_file! {
    #[test] impl_method_target vcheck_code! {
        pub struct Counter {
            pub v: u8,
        }

        impl Counter {
            #[vcheck]
            #[vcheck_cov_fuzz(threshold = 100)]
            pub fn describe(&self) -> (r: u8)
                ensures
                    self.v == 0 ==> r == 0,
                    self.v > 0 ==> r == 1,
            {
                if self.v == 0 {
                    0
                } else {
                    1
                }
            }
        }
    } => HarnessOutcome::PassWithCovFuzzReport { harnesses: 1 }
}

// Coverage symbols are keyed by registration id, not bare fn name.
test_vcheck_one_file! {
    #[test] same_named_targets_do_not_collide vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 100)]
        fn step(x: u8) -> (r: u8)
            ensures x == 0 ==> r == 0, x > 0 ==> r == 1,
        {
            if x == 0 { 0 } else { 1 }
        }

        pub struct Counter { pub value: u8 }

        impl Counter {
            #[vcheck]
            #[vcheck_cov_fuzz(threshold = 100)]
            pub fn step(&self) -> (r: u8)
                ensures self.value == 0 ==> r == 0, self.value > 0 ==> r == 1,
            {
                if self.value == 0 { 0 } else { 1 }
            }
        }
    } => HarnessOutcome::PassWithCovFuzzReport { harnesses: 2 }
}

// Malformed coverage options are compile errors, not silent fallbacks.
test_vcheck_one_file! {
    #[test] cov_fuzz_unknown_option_is_compile_error vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(unknown)]
        fn malformed_unknown(x: u8) -> (r: u8)
            ensures r == x,
        {
            x
        }
    } => HarnessOutcome::FailsBuildWith {
        needle: "unrecognized vcheck_cov_fuzz option `unknown`",
    }
}

test_vcheck_one_file! {
    #[test] cov_fuzz_threshold_over_100_is_compile_error vcheck_code! {
        #[vcheck]
        #[vcheck_cov_fuzz(threshold = 101)]
        fn malformed_threshold(x: u8) -> (r: u8)
            ensures r == x,
        {
            x
        }
    } => HarnessOutcome::FailsBuildWith {
        needle: "vcheck_cov_fuzz threshold must be 0..=100",
    }
}

test_vcheck_one_file! {
    #[test] cov_fuzz_name_value_is_compile_error vcheck_code! {
        pub struct Counter { pub value: u8 }

        impl Counter {
            #[vcheck]
            #[vcheck_cov_fuzz = "required"]
            pub fn malformed_name_value(&self) -> (r: u8)
                ensures r == self.value,
            {
                self.value
            }
        }
    } => HarnessOutcome::FailsBuildWith {
        needle: "expected #[vcheck_cov_fuzz(...)]",
    }
}
