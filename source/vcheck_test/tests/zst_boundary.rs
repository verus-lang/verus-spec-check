mod common;
use common::*;

// Counterexample printing must be bounded, or the report hangs instead of failing.
test_vcheck_one_file! {
    #[test] zst_vec_append_label_finds_overflow vcheck_code! {
        #[vcheck(T = ())]
        #[verifier::external_body]
        pub exec fn vec_append<T>(v: &mut Vec<T>, other: &mut Vec<T>)
            ensures
                final(v)@ == old(v)@ + old(other)@,
                final(other)@ == Seq::<T>::empty(),
        {
            v.append(other);
        }
    } => HarnessOutcome::FailsHarnessWith { needle: "capacity overflow" }
}

// Pins the O(1) ZST paths in the VecDeque snapshot and slice helpers.
test_vcheck_one_file! {
    #[test] zst_vecdeque_append_label_finds_overflow vcheck_code! {
        #[vcheck(T = ())]
        #[verifier::external_body]
        pub exec fn vecdeque_append<T>(
            v: &mut std::collections::VecDeque<T>,
            other: &mut std::collections::VecDeque<T>,
        )
            ensures
                final(v)@ == old(v)@ + old(other)@,
                final(other)@ == Seq::<T>::empty(),
        {
            v.append(other);
        }
    } => HarnessOutcome::FailsHarnessWith { needle: "capacity overflow" }
}

// Two `#[vcheck]` labels yield two harnesses; only the ZST one fails.
test_vcheck_one_file! {
    #[test] zst_second_instantiation_on_assume_spec vcheck_code! {
        #[vcheck(T = u32)]
        #[vcheck(T = ())]
        pub assume_specification<T>[ Vec::<T>::append ](
            v: &mut Vec<T>,
            other: &mut Vec<T>,
        )
            ensures
                final(v)@ == old(v)@ + old(other)@,
                final(other)@ == Seq::<T>::empty(),
        ;
    } => HarnessOutcome::FailsHarnessWith { needle: "capacity overflow" }
}

// The ensures comparison must use ZST-aware `__vcheck_seq_eq`, or it walks 2^63 elements.
test_vcheck_one_file! {
    #[test] zst_vec_push_label_finds_overflow vcheck_code! {
        #[vcheck(T = ())]
        #[verifier::external_body]
        pub exec fn vec_push_zst<T>(v: &mut Vec<T>, x: T)
            ensures
                final(v)@ == old(v)@.push(x),
        {
            v.push(x);
        }
    } => HarnessOutcome::FailsHarnessWith { needle: "capacity overflow" }
}

// Pins the `__vcheck_seq_concat` path.
test_vcheck_one_file! {
    #[test] zst_vecdeque_push_front_label_finds_overflow vcheck_code! {
        #[vcheck(T = ())]
        #[verifier::external_body]
        pub exec fn vecdeque_push_front_zst<T>(
            v: &mut std::collections::VecDeque<T>,
            x: T,
        )
            ensures
                final(v)@ == seq![x] + old(v)@,
        {
            v.push_front(x);
        }
    } => HarnessOutcome::FailsHarnessWith { needle: "capacity overflow" }
}

// `i <= len` does not exclude len == usize::MAX, so overflow stays reachable.
test_vcheck_one_file! {
    #[test] zst_vec_insert_label_finds_overflow vcheck_code! {
        #[vcheck(T = ())]
        #[verifier::external_body]
        pub exec fn vec_insert_zst<T>(v: &mut Vec<T>, i: usize, x: T)
            requires
                i <= old(v)@.len(),
            ensures
                final(v)@ == old(v)@.insert(i as int, x),
        {
            v.insert(i, x);
        }
    } => HarnessOutcome::FailsHarnessWith { needle: "capacity overflow" }
}

// The ZST boundary arm must not leak into sized instantiations.
test_vcheck_one_file! {
    #[test] sized_vec_append_still_passes vcheck_code! {
        #[vcheck(T = u32)]
        #[verifier::external_body]
        pub exec fn vec_append_sized<T>(v: &mut Vec<T>, other: &mut Vec<T>)
            ensures
                final(v)@ == old(v)@ + old(other)@,
                final(other)@ == Seq::<T>::empty(),
        {
            v.append(other);
        }
    } => HarnessOutcome::Pass { harnesses: 1 }
}
