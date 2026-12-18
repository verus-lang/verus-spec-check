mod common;
use common::*;

// Prophetic `remaining()` of a `&mut` iterator resolves by draining it after the call.

// vstd's `Iterator::next` spec, minus the uninterpreted `decrease()` clauses.
test_vcheck_one_file! {
    #[test] sound_next_pops_remaining vcheck_code! {
        #[vcheck]
        #[verifier::external_body]
        fn next_of<'a>(it: &mut std::slice::Iter<'a, u32>) -> (ret: Option<u32>)
            ensures
                final(it).obeys_prophetic_iter_laws() ==> if old(it).remaining().len() > 0 {
                    &&& final(it).remaining() == old(it).remaining().drop_first()
                    &&& final(it).produces() == old(it).produces().drop_first()
                    &&& ret == Some(old(it).remaining().unref()[0])
                    &&& old(it).produces()[0]
                } else {
                    &&& final(it).remaining() == old(it).remaining()
                    &&& ret == None
                },
        {
            it.next().copied()
        }
    } => HarnessOutcome::Pass { harnesses: 1 }
}

// `next` consumes one element, so the prophecy is not preserved.
test_vcheck_one_file! {
    #[test] unsound_next_keeps_remaining vcheck_code! {
        #[vcheck]
        #[verifier::external_body]
        fn next_of<'a>(it: &mut std::slice::Iter<'a, u32>) -> (ret: Option<u32>)
            ensures
                final(it).remaining() == old(it).remaining(),
        {
            it.next().copied()
        }
    } => HarnessOutcome::FailsHarnessWith { needle: "ensures clause failed" }
}

// vstd's `Iterator::nth` spec over a set iterator.
test_vcheck_one_file! {
    #[test] sound_nth_skips_remaining vcheck_code! {
        #[vcheck]
        #[verifier::external_body]
        fn nth_of<'a>(it: &mut std::collections::hash_set::Iter<'a, u32>, n: usize)
            -> (ret: Option<u32>)
            ensures
                if n < old(it).remaining().len() {
                    &&& ret == Some(old(it).remaining().unref()[n as int])
                    &&& final(it).remaining() == old(it).remaining().subrange(
                        n + 1,
                        old(it).remaining().len() as int,
                    )
                } else {
                    &&& ret == None
                    &&& final(it).remaining().len() == 0
                },
        {
            it.nth(n).copied()
        }
    } => HarnessOutcome::Pass { harnesses: 1 }
}

// Off by one: `nth(n)` also consumes the returned element.
test_vcheck_one_file! {
    #[test] unsound_nth_keeps_returned vcheck_code! {
        #[vcheck]
        #[verifier::external_body]
        fn nth_of<'a>(it: &mut std::collections::hash_set::Iter<'a, u32>, n: usize)
            -> (ret: Option<u32>)
            requires
                n < it.remaining().len(),
            ensures
                final(it).remaining() == old(it).remaining().subrange(
                    n as int,
                    old(it).remaining().len() as int,
                ),
        {
            it.nth(n).copied()
        }
    } => HarnessOutcome::FailsHarnessWith { needle: "ensures clause failed" }
}
