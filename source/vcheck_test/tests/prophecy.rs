mod common;
use common::*;

// Prophetic `remaining()` resolves by draining the iterator after the call: `&mut` params and returns are drained, owned params keep the sampled suffix.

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

// UFCS form, over a map's values.
test_vcheck_one_file! {
    #[test] sound_ufcs_next_on_btree_values vcheck_code! {
        #[vcheck]
        #[verifier::external_body]
        fn next_value<'a>(it: &mut std::collections::btree_map::Values<'a, u32, u32>)
            -> (ret: Option<u32>)
            ensures
                IteratorSpec::remaining(&old(it)).len() > 0 ==> {
                    &&& ret == Some(IteratorSpec::remaining(&old(it)).unref()[0])
                    &&& IteratorSpec::remaining(&final(it))
                        == IteratorSpec::remaining(&old(it)).drop_first()
                },
        {
            it.next().copied()
        }
    } => HarnessOutcome::Pass { harnesses: 1 }
}

// Owned iterators keep the sampled `remaining()`.
test_vcheck_one_file! {
    #[test] sound_owned_count vcheck_code! {
        #[vcheck]
        #[verifier::external_body]
        fn count_of(it: std::vec::IntoIter<u32>) -> (n: usize)
            ensures
                n == it.remaining().len(),
        {
            it.count()
        }
    } => HarnessOutcome::Pass { harnesses: 1 }
}

test_vcheck_one_file! {
    #[test] unsound_owned_count_skips_first vcheck_code! {
        #[vcheck]
        #[verifier::external_body]
        fn count_of(it: std::vec::IntoIter<u32>) -> (n: usize)
            ensures
                n == it.remaining().len(),
        {
            it.skip(1).count()
        }
    } => HarnessOutcome::FailsHarnessWith { needle: "ensures clause failed" }
}

// Returned iterators are drained right after the call; vstd's `<[T]>::iter` spec.
test_vcheck_one_file! {
    #[test] sound_returned_iter vcheck_code! {
        #[vcheck]
        #[verifier::external_body]
        fn iter_of<'a>(v: &'a [u32]) -> (r: std::slice::Iter<'a, u32>)
            ensures
                IteratorSpec::remaining(&r).unref() == v@,
                IteratorSpec::remaining(&r).len() == v.len(),
        {
            v.iter()
        }
    } => HarnessOutcome::Pass { harnesses: 1 }
}

test_vcheck_one_file! {
    #[test] unsound_returned_iter_skips_first vcheck_code! {
        #[vcheck]
        #[verifier::external_body]
        fn iter_of<'a>(v: &'a [u32]) -> (r: std::slice::Iter<'a, u32>)
            ensures
                r.remaining().unref() == v@,
        {
            let mut it = v.iter();
            it.next();
            it
        }
    } => HarnessOutcome::FailsHarnessWith { needle: "ensures clause failed" }
}

// Map entry iterators yield `(&K, &V)` pairs.
test_vcheck_one_file! {
    #[test] sound_next_on_hash_map_entries vcheck_code! {
        #[vcheck]
        #[verifier::external_body]
        fn next_key<'a>(it: &mut std::collections::hash_map::Iter<'a, u32, u32>)
            -> (ret: Option<u32>)
            ensures
                old(it).remaining().len() > 0 ==> {
                    &&& ret == Some(*old(it).remaining()[0].0)
                    &&& final(it).remaining() == old(it).remaining().drop_first()
                },
        {
            it.next().map(|(k, _)| *k)
        }
    } => HarnessOutcome::Pass { harnesses: 1 }
}
