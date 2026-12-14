//! `VcheckResource`: a samplable materialization of linear permissions for
//! vcheck harnesses
//!
//! A `#[vcheck]` fn that takes `Tracked<PointsTo<V>>` (or `Tracked<&PointsTo>` /
//! `Tracked<&mut PointsTo>`) cannot have its permission sampled, because a tracked
//! permission entirely exists to be seen by the borrow checker, then erased
//! by the Verus HIR -> VIR back-end passes. That is, (`Tracked::get`
//! / `::borrow` / `::view` don't exist under `cargo test`). What CAN be
//! sampled is the permission's view, i.e. an [`ExecMemContents`] model. This
//! module turns a sampled model into real, coupled runtime state by
//! replaying the resource's certified constructor (`PPtr::new` / `empty`),
//! whose `ensures` is the only sound tie between a permission and memory.
//!
//! ## Design
//!
//! At a high level, tracked permissions are shadowed by a `VcheckResourceGuard`
//! in the style of RAII, see: https://en.cppreference.com/cpp/language/raii.
//! The `VcheckResourceGuard` is generic over something implementing the `VcheckResource`
//! trait, which names the value and handle types, provides the materialization,
//! moves, and teardowns as static operations. Specifically, the materialization
//! attaches a state and a permission for every piece of memory that's sampled,
//! corresponding to the state of the tracked permission. This can be done because
//! `VcheckPermState` shadows the `MemContents` of the permission via
//! `exec_spec::ExecMemcontents`, which is in-effect the only sampleable part of
//! the permission.
//!
//! The `VcheckResource` is implemented for `vstd::PPtr`, providing a materialization
//! for this datatype that cases on the state of `ExecMemContents`. Every guard over a
//! `VcheckResource` (e.g. the one for `vstd::PPtr`) gets a `read_back`, which triggers
//! `take` (e.g. `vstd::PPtr::take`), minting a permission with `assume_new`.
//!
//! ## Lifecycle of a test over a tracked permission spec on `PPtr`
//!
//! At a high level, tests proceed over the following steps:
//! 1. sample `ExecMemContents`
//! 2. materialize it with `vcheck_materialize` to get your sample and your state
//! 3. call it under test
//! 4. apply the transition the contract dictates, e.g. `init`/`uninit`/`consumed`
//! 5. read it back and move it out if there are final-value ensures to check, then drop it
//!
//! Going into more detail:
//! ```text
//! #[vcheck]
//!     | fn_under_test(ptr: PPtr<V>, Tracked(perm): Tracked<&mut PointsTo<V>>)
//!     |     requires f(old(perm).mem_contents())
//!     |     ensures  g(final(perm).mem_contents())
//!     |
//!     |  exec_spec_unverified!   emits exec_f, exec_g from f, g     [exec_spec]
//!     |
//!     +--> cargo verus verify: go through the verus pipeline
//!     |
//!     +--> cargo test: go through the below pipeline
//!     v
//! pre: ExecMemContents<V>          Uninit OR Init(v) drawn by sampler
//!     |
//!     |  exec_f(&pre) -> bool      does pre satisfy the requires?
//!     |    why: exec_f(&pre) == f(pre.deep_view())
//!     |    false -> skip the sample, go to next
//!     |
//!     |  VcheckResourceGuard::materialize(pre)                  [resource.rs]
//!     |    Init(v) -> PPtr::new(v)    allocate + write v        [vstd]
//!     |    Uninit  -> PPtr::empty()   allocate only             [vstd]
//!     |    why: new/empty ensure perm.mem_contents() == pre.deep_view()
//!     v
//! guard: handle + state            handle = PPtr<V>, the memory's address
//!                                  state  = Init | Uninit
//!                                  Tracked<PointsTo<V>> is erased at runtime
//!     |
//!     |  fn_under_test(guard.handle(), Tracked::assume_new())
//!     |    guard.handle(): the PPtr<V>                          [resource.rs]
//!     |    Tracked::assume_new(): empty permission stand-in     [vstd]
//!     v
//! call returned                    memory changed
//!     |
//!     |  guard.mark_init / mark_uninit / defuse, per ensures    [resource.rs]
//!     |    not checked: taken on faith from the contract
//!     |  guard.read_back(): if Init, PPtr::take moves v out     [resource.rs]
//!     |    why: take ensures post.deep_view() == final(perm).mem_contents()
//!     v
//! post: ExecMemContents<V>
//!     |
//!     |  exec_g(&post) -> bool     does post satisfy the ensures?
//!     |    why: exec_g(&post) == g(post.deep_view())
//!     |    false -> panic, test fails
//!     |
//!     |  guard dropped                                          [resource.rs]
//!     v
//! memory freed                     Init -> into_inner, Uninit -> free,
//!                                  Consumed -> nothing
//!
//! END     every sample passed -> test passes
//!         any panic -> test fails (guard's Drop still frees memory)
//! ```
//!
//! ## Toolchain notes (why this file is NOT inside `verus! {}`)
//!
//! Everything here is harness-only infrastructure, reached exclusively from
//! the generated `#[cfg(test)]` harness modules, which the verifier never
//! sees. Under `cargo verus verify` this crate is compiled (not verified) as
//! a dependency; under `cargo test` it's plain Rust.
//!
//! The `Tracked<..>` arguments of the fns we call are runtime `PhantomData`
//! ZSTs; they are minted with `Tracked::assume_new()` exactly as vstd's own
//! external-body constructors do internally.
//!
//! ## Panic safety
//!
//! A failing property panics mid-harness (that IS the failure signal), and
//! harnesses run under Miri with leak checking (`tools/run_miri.sh`).
//! [`VcheckResourceGuard`] therefore frees the materialized memory in `Drop`,
//! keyed on the shadow-model state, so every unwind path deallocates and
//! drops the payload exactly once.

use vstd::contrib::exec_spec::ExecMemContents;
use vstd::prelude::Tracked;
use vstd::simple_pptr::{PPtr, PointsTo};

/// Shadow of the permission's `MemContents` tag; decides what `Drop` tears down.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VcheckPermState {
    Uninit,
    Init,
    /// Callee released the permission (e.g. `PPtr::free`), so teardown is a no-op.
    Consumed,
}

/// Trusted: impls replay a constructor whose ensures pins the permission view to its input.
pub trait VcheckResource {
    type Value;
    type Handle: Copy;
    fn vcheck_materialize(model: ExecMemContents<Self::Value>) -> (Self::Handle, VcheckPermState);

    fn vcheck_take(handle: Self::Handle) -> Self::Value;

    fn vcheck_teardown_init(handle: Self::Handle);

    fn vcheck_teardown_uninit(handle: Self::Handle);
}

pub struct VcheckResourceGuard<R: VcheckResource> {
    handle: R::Handle,
    state: VcheckPermState,
}

impl<R: VcheckResource> VcheckResourceGuard<R> {
    pub fn materialize(model: ExecMemContents<R::Value>) -> Self {
        let (handle, state) = R::vcheck_materialize(model);
        VcheckResourceGuard { handle, state }
    }

    pub fn handle(&self) -> R::Handle {
        self.handle
    }

    pub fn state(&self) -> VcheckPermState {
        self.state
    }

    pub fn mark_init(&mut self) {
        self.state = VcheckPermState::Init;
    }

    pub fn mark_uninit(&mut self) {
        self.state = VcheckPermState::Uninit;
    }

    pub fn defuse(&mut self) {
        self.state = VcheckPermState::Consumed;
    }

    /// Moves the payload out (state becomes `Uninit`), so call once after the fn under test.
    pub fn read_back(&mut self) -> ExecMemContents<R::Value> {
        match self.state {
            VcheckPermState::Init => {
                let v = R::vcheck_take(self.handle);
                self.state = VcheckPermState::Uninit;
                ExecMemContents::Init(v)
            }
            VcheckPermState::Uninit => ExecMemContents::Uninit,
            VcheckPermState::Consumed => {
                panic!(
                    "verus_spec_check: read_back() on a consumed permission: the fn under test \
                     took the Tracked<Perm> by value, so there is no post-state to observe"
                );
            }
        }
    }
}

impl<R: VcheckResource> Drop for VcheckResourceGuard<R> {
    fn drop(&mut self) {
        match self.state {
            VcheckPermState::Init => R::vcheck_teardown_init(self.handle),
            VcheckPermState::Uninit => R::vcheck_teardown_uninit(self.handle),
            VcheckPermState::Consumed => {}
        }
    }
}

/// What harnesses actually emit: fn pointers instead of the trait, since inside vstd `crate::PPtr` is a different type.
pub struct VcheckDynResourceGuard<H: Copy> {
    handle: H,
    state: VcheckPermState,
    teardown_init: fn(H),
    teardown_uninit: fn(H),
}

impl<H: Copy> VcheckDynResourceGuard<H> {
    pub fn materialize<V>(
        model: ExecMemContents<V>,
        init_ctor: fn(V) -> H,
        uninit_ctor: fn() -> H,
        teardown_init: fn(H),
        teardown_uninit: fn(H),
    ) -> Self {
        let (handle, state) = match model {
            ExecMemContents::Init(v) => (init_ctor(v), VcheckPermState::Init),
            ExecMemContents::Uninit => (uninit_ctor(), VcheckPermState::Uninit),
        };
        VcheckDynResourceGuard {
            handle,
            state,
            teardown_init,
            teardown_uninit,
        }
    }

    pub fn handle(&self) -> H {
        self.handle
    }

    pub fn state(&self) -> VcheckPermState {
        self.state
    }

    pub fn mark_init(&mut self) {
        self.state = VcheckPermState::Init;
    }

    pub fn mark_uninit(&mut self) {
        self.state = VcheckPermState::Uninit;
    }

    pub fn defuse(&mut self) {
        self.state = VcheckPermState::Consumed;
    }

    /// Call after the post-state transition; moving (not copying) out avoids a double-free for `Drop` payloads.
    /// The tag comes from the contract under test; a wrong claim surfaces as failed asserts or Miri errors.
    pub fn read_back<V>(&mut self, take_op: fn(H) -> V) -> ExecMemContents<V> {
        match self.state {
            VcheckPermState::Init => {
                let v = take_op(self.handle);
                self.state = VcheckPermState::Uninit;
                ExecMemContents::Init(v)
            }
            VcheckPermState::Uninit => ExecMemContents::Uninit,
            VcheckPermState::Consumed => {
                panic!(
                    "verus_spec_check: read_back() on a consumed permission: the fn under test \
                     took the Tracked<Perm> by value, so there is no post-state to observe"
                );
            }
        }
    }
}

impl<H: Copy> Drop for VcheckDynResourceGuard<H> {
    fn drop(&mut self) {
        match self.state {
            VcheckPermState::Init => (self.teardown_init)(self.handle),
            VcheckPermState::Uninit => (self.teardown_uninit)(self.handle),
            VcheckPermState::Consumed => {}
        }
    }
}

impl<V> VcheckResource for PPtr<V> {
    type Value = V;
    type Handle = PPtr<V>;

    fn vcheck_materialize(model: ExecMemContents<V>) -> (PPtr<V>, VcheckPermState) {
        match model {
            ExecMemContents::Init(v) => {
                let (ptr, _perm) = PPtr::new(v);
                (ptr, VcheckPermState::Init)
            }
            ExecMemContents::Uninit => {
                let (ptr, _perm) = PPtr::<V>::empty();
                (ptr, VcheckPermState::Uninit)
            }
        }
    }

    fn vcheck_take(handle: PPtr<V>) -> V {
        handle.take(mint_tracked_mut())
    }

    fn vcheck_teardown_init(handle: PPtr<V>) {
        let _v = handle.into_inner(Tracked::assume_new());
    }

    fn vcheck_teardown_uninit(handle: PPtr<V>) {
        handle.free(Tracked::assume_new());
    }
}

/// Fabricates only ghost-erased state; coupling to real memory is the guard's responsibility.
fn mint_tracked_mut<'a, P>() -> Tracked<&'a mut P> {
    Tracked::assume_new()
}

#[cfg(test)]
mod tests {
    //! Real allocator traffic, so these double as a Miri-checkable surface.

    use super::*;

    type R = PPtr<u32>;

    #[test]
    fn init_materialize_read_back() {
        let mut g = VcheckResourceGuard::<R>::materialize(ExecMemContents::Init(42));
        assert_eq!(g.state(), VcheckPermState::Init);
        assert_eq!(g.read_back(), ExecMemContents::Init(42));
        assert_eq!(g.state(), VcheckPermState::Uninit);
    }

    #[test]
    fn uninit_materialize_read_back() {
        let mut g = VcheckResourceGuard::<R>::materialize(ExecMemContents::Uninit);
        assert_eq!(g.state(), VcheckPermState::Uninit);
        assert_eq!(g.read_back(), ExecMemContents::Uninit);
    }

    /// Heap-owning payload so Miri catches a leak if Drop skips the payload.
    #[test]
    fn init_drop_without_read_back_drops_payload() {
        let g = VcheckResourceGuard::<PPtr<Box<u32>>>::materialize(ExecMemContents::Init(Box::new(7)));
        assert_eq!(g.state(), VcheckPermState::Init);
        drop(g);
    }

    #[test]
    fn call_through_with_transition() {
        let mut g = VcheckResourceGuard::<R>::materialize(ExecMemContents::Init(5));
        let got = g.handle().take(Tracked::assume_new());
        assert_eq!(got, 5);
        g.mark_uninit();
        assert_eq!(g.read_back(), ExecMemContents::Uninit);
    }

    #[test]
    fn consumed_defuses_teardown() {
        let mut g = VcheckResourceGuard::<R>::materialize(ExecMemContents::Init(9));
        let got = g.handle().into_inner(Tracked::assume_new());
        assert_eq!(got, 9);
        g.defuse();
    }

    #[test]
    fn teardown_on_unwind() {
        let result = std::panic::catch_unwind(|| {
            let _g =
                VcheckResourceGuard::<PPtr<Box<u32>>>::materialize(ExecMemContents::Init(Box::new(1)));
            panic!("property failed");
        });
        assert!(result.is_err());
    }
}
