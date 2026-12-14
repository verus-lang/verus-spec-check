mod common;
use common::*;

test_vcheck_one_file! {
    #[test] sound_pred_application vcheck_code! {
        #[vcheck]
        #[verifier::external_body]
        pub fn pred_smoke(x: u32, pred: impl Fn(&u32) -> bool) -> (r: bool)
            ensures
                r == true || r == false,
        {
            pred(&x)
        }

        #[vcheck]
        #[verifier::external_body]
        pub fn pred_apply(x: u32, pred: impl Fn(&u32) -> bool) -> (r: bool)
            ensures
                call_ensures(pred, (&x,), r),
        {
            pred(&x)
        }

        #[vcheck]
        #[verifier::external_body]
        pub fn pred_apply_method_form(x: u32, pred: impl Fn(&u32) -> bool) -> (r: bool)
            requires
                call_requires(pred, (&x,)),
            ensures
                pred.ensures((&x,), r),
        {
            pred(&x)
        }
    } => HarnessOutcome::Pass { harnesses: 3 }
}

// One-directional implications do not over-assume predicate determinism.
test_vcheck_one_file! {
    #[test] sound_vec_all vcheck_code! {
        #[vcheck]
        #[verifier::external_body]
        pub fn vec_all_sound(v: Vec<u32>, pred: impl Fn(&u32) -> bool) -> (res: bool)
            requires
                forall|elem: u32| v@.contains(elem) ==> call_requires(pred, (&elem,)),
            ensures
                res ==> forall|elem: u32|
                    v@.contains(elem) ==> call_ensures(pred, (&elem,), true),
                !res ==> exists|elem: u32|
                    v@.contains(elem) && call_ensures(pred, (&elem,), false),
        {
            v.iter().all(pred)
        }
    } => HarnessOutcome::Pass { harnesses: 1 }
}

// The `<==` direction is refuted by sampled stateful predicates.
test_vcheck_one_file! {
    #[test] unsound_vec_all_biconditional vcheck_code! {
        #[vcheck]
        #[verifier::external_body]
        pub fn vec_all_biconditional(v: Vec<u32>, pred: impl Fn(&u32) -> bool) -> (res: bool)
            requires
                forall|elem: u32| v@.contains(elem) ==> call_requires(pred, (&elem,)),
            ensures
                res <==> (forall|elem: u32|
                    v@.contains(elem) ==> call_ensures(pred, (&elem,), true)),
        {
            v.iter().all(pred)
        }
    } => HarnessOutcome::FailsHarness
}

// Iterator mid-states need `vcheck_code_raw!` since the trait impl lives outside `verus!`.

// Quantifying over the remaining elements passes at every sampled cursor.
test_vcheck_one_file! {
    #[test] sound_iter_all_remaining vcheck_code_raw! {
        #![allow(unused_imports)]
        use verus_spec_check::*;
        use verus_spec_check_vstd_ext::*;
        use vstd::prelude::*;

        pub trait AdditionalIterFns {
            type Item;
            fn all_(&mut self, pred: impl Fn(&Self::Item) -> bool) -> bool;
        }

        impl<'a, T: 'a> AdditionalIterFns for std::slice::Iter<'a, T> {
            type Item = T;
            #[inline]
            fn all_(&mut self, pred: impl Fn(&T) -> bool) -> bool {
                self.all(pred)
            }
        }

        verus! {

        #[vcheck]
        pub assume_specification<'a>[ <std::slice::Iter<'a, u32> as AdditionalIterFns>::all_ ](
            s: &mut std::slice::Iter<'a, u32>,
            pred: impl Fn(&u32) -> bool,
        ) -> (res: bool)
            requires
                forall|elem: u32| old(s)@.1.contains(elem) ==> call_requires(pred, (&elem,)),
            ensures
                res ==> old(s)@.1.skip(old(s)@.0).all(
                    |elem: u32| call_ensures(pred, (&elem,), true)),
                !res ==> old(s)@.1.skip(old(s)@.0).any(
                    |elem: u32| call_ensures(pred, (&elem,), false)),
        ;

        } // verus!
    } => HarnessOutcome::Pass { harnesses: 1 }
}

// The full sequence includes already-consumed elements, so a cursor > 0 refutes it.
test_vcheck_one_file! {
    #[test] unsound_iter_all_full_seq vcheck_code_raw! {
        #![allow(unused_imports)]
        use verus_spec_check::*;
        use verus_spec_check_vstd_ext::*;
        use vstd::prelude::*;

        pub trait AdditionalIterFns {
            type Item;
            fn all_(&mut self, pred: impl Fn(&Self::Item) -> bool) -> bool;
        }

        impl<'a, T: 'a> AdditionalIterFns for std::slice::Iter<'a, T> {
            type Item = T;
            #[inline]
            fn all_(&mut self, pred: impl Fn(&T) -> bool) -> bool {
                self.all(pred)
            }
        }

        verus! {

        #[vcheck]
        pub assume_specification<'a>[ <std::slice::Iter<'a, u32> as AdditionalIterFns>::all_ ](
            s: &mut std::slice::Iter<'a, u32>,
            pred: impl Fn(&u32) -> bool,
        ) -> (res: bool)
            requires
                forall|elem: u32| old(s)@.1.contains(elem) ==> call_requires(pred, (&elem,)),
            ensures
                res ==> old(s)@.1.all(|elem: u32| call_ensures(pred, (&elem,), true)),
                !res ==> old(s)@.1.any(|elem: u32| call_ensures(pred, (&elem,), false)),
        ;

        } // verus!
    } => HarnessOutcome::FailsHarness
}

test_vcheck_one_file! {
    #[test] sound_keys_any_remaining vcheck_code_raw! {
        #![allow(unused_imports)]
        use verus_spec_check::*;
        use verus_spec_check_vstd_ext::*;
        use vstd::prelude::*;
        use std::collections::hash_map::Keys;

        pub trait AdditionalIterFns {
            type Item;
            fn any_(&mut self, pred: impl Fn(&Self::Item) -> bool) -> bool;
        }

        impl<'a, K, V> AdditionalIterFns for Keys<'a, K, V> {
            type Item = K;
            #[inline]
            fn any_(&mut self, pred: impl Fn(&K) -> bool) -> bool {
                self.any(pred)
            }
        }

        verus! {

        #[vcheck]
        pub assume_specification<'a>[ <Keys<'a, u32, u32> as AdditionalIterFns>::any_ ](
            s: &mut Keys<'a, u32, u32>,
            pred: impl Fn(&u32) -> bool,
        ) -> (res: bool)
            requires
                forall|elem: u32| old(s)@.1.contains(elem) ==> call_requires(pred, (&elem,)),
            ensures
                res ==> (exists|elem: u32| old(s)@.1.skip(old(s)@.0).contains(elem)
                            && call_ensures(pred, (&elem,), true)),
                !res ==> old(s)@.1.skip(old(s)@.0).all(
                    |elem: u32| call_ensures(pred, (&elem,), false)),
        ;

        } // verus!
    } => HarnessOutcome::Pass { harnesses: 1 }
}

// Same full-sequence over-claim, on the `!res` branch.
test_vcheck_one_file! {
    #[test] unsound_keys_any_full_seq vcheck_code_raw! {
        #![allow(unused_imports)]
        use verus_spec_check::*;
        use verus_spec_check_vstd_ext::*;
        use vstd::prelude::*;
        use std::collections::hash_map::Keys;

        pub trait AdditionalIterFns {
            type Item;
            fn any_(&mut self, pred: impl Fn(&Self::Item) -> bool) -> bool;
        }

        impl<'a, K, V> AdditionalIterFns for Keys<'a, K, V> {
            type Item = K;
            #[inline]
            fn any_(&mut self, pred: impl Fn(&K) -> bool) -> bool {
                self.any(pred)
            }
        }

        verus! {

        #[vcheck]
        pub assume_specification<'a>[ <Keys<'a, u32, u32> as AdditionalIterFns>::any_ ](
            s: &mut Keys<'a, u32, u32>,
            pred: impl Fn(&u32) -> bool,
        ) -> (res: bool)
            requires
                forall|elem: u32| old(s)@.1.contains(elem) ==> call_requires(pred, (&elem,)),
            ensures
                res ==> (exists|elem: u32| old(s)@.1.contains(elem)
                            && call_ensures(pred, (&elem,), true)),
                !res ==> old(s)@.1.all(|elem: u32| call_ensures(pred, (&elem,), false)),
        ;

        } // verus!
    } => HarnessOutcome::FailsHarness
}
