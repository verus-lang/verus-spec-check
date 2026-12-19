use super::*;

/// Categorisation of a parameter's type for harness strategy and call adaptation.
#[derive(Clone, Debug)]
pub enum ParamShape {
    Primitive(Type),
    /// `&T` for a primitive `T`; sampled by value and borrowed via a pre-call `let`.
    RefPrimitive(Type),
    OwnedVec(ParamElem),
    /// `VecDeque<E>`; no `as_slice`, so slice views go through `__vcheck_vecdeque_slice`.
    OwnedVecDeque(ParamElem),
    Slice(ParamElem),
    /// `[E; N]`; sampled as a length-`N` `Vec<E>` and converted at the call site.
    OwnedArray(ParamElem, Expr),
    RefArray(ParamElem, Expr),
    OwnedOption(ParamElem),
    OwnedResult(ParamElem, ParamElem),
    OwnedHashMap(ParamElem, ParamElem),
    OwnedHashSet(ParamElem),
    OwnedBTreeMap(ParamElem, ParamElem),
    OwnedBTreeSet(ParamElem),
    /// Opaque foreign type with a `#[vcheck_view]` view and a `VcheckConcretize` impl (e.g. `UBig`).
    OpaqueConcretize(Ident),
    OwnedMultiset(ParamElem),
    RefUserType(Ident),
    OwnedUserType(Ident),
    /// `&str`; sampled as a `String` and passed via `as_str()`.
    RefStr,
    OwnedString,
    MutRef(Box<ParamShape>),
    /// `Tracked<..PointsTo<V>>` linear permission parameter.
    Resource {
        value_ty: Box<Type>,
        mode: ResourceMode,
        handle_ident: Option<Ident>,
        tier: Option<ResourceTier>,
    },
    /// Exec handle (`PPtr<V>` or raw pointer) paired with a `Resource` param of the same `V`.
    ResourceHandle {
        value_ty: Box<Type>,
        tier: ResourceTier,
    },
    PredFn(ParamElem),
    /// Owned or `&mut` std iterator, sampled as `(collection, cursor)` and advanced `cursor % (len+1)` steps.
    IterState {
        kind: IterKind,
        elem: ParamElem,
        val_elem: Option<ParamElem>,
        by_mut: bool,
    },
}

/// A std collection iterator: `<source>.<yields method>()`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IterKind {
    source: IterSource,
    yields: IterYield,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IterSource {
    Vec,
    VecDeque,
    HashSet,
    BTreeSet,
    HashMap,
    BTreeMap,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IterYield {
    /// `iter()`; maps yield `(&K, &V)`.
    Refs,
    /// `into_iter()`; maps yield `(K, V)`.
    Owned,
    Keys,
    Values,
}

impl IterKind {
    /// By `<module>::<Name>`; a bare `Iter`/`IntoIter`/`Keys` means the slice/vec/hash_map one.
    fn recognize(path: &verus_syn::Path) -> Option<Self> {
        let mut rev = path.segments.iter().rev().map(|s| s.ident.to_string());
        let name = rev.next()?;
        let module = rev.next();
        let (source, yields) = match (module.as_deref().unwrap_or(""), name.as_str()) {
            ("" | "slice", "Iter") => (IterSource::Vec, IterYield::Refs),
            ("" | "vec", "IntoIter") => (IterSource::Vec, IterYield::Owned),
            ("vec_deque", "Iter") => (IterSource::VecDeque, IterYield::Refs),
            ("vec_deque", "IntoIter") => (IterSource::VecDeque, IterYield::Owned),
            ("hash_set", "Iter") => (IterSource::HashSet, IterYield::Refs),
            ("hash_set", "IntoIter") => (IterSource::HashSet, IterYield::Owned),
            ("btree_set", "Iter") => (IterSource::BTreeSet, IterYield::Refs),
            ("btree_set", "IntoIter") => (IterSource::BTreeSet, IterYield::Owned),
            ("hash_map", "Iter") => (IterSource::HashMap, IterYield::Refs),
            ("hash_map", "IntoIter") => (IterSource::HashMap, IterYield::Owned),
            ("" | "hash_map", "Keys") => (IterSource::HashMap, IterYield::Keys),
            ("hash_map", "Values") => (IterSource::HashMap, IterYield::Values),
            ("btree_map", "Iter") => (IterSource::BTreeMap, IterYield::Refs),
            ("btree_map", "IntoIter") => (IterSource::BTreeMap, IterYield::Owned),
            ("btree_map", "Keys") => (IterSource::BTreeMap, IterYield::Keys),
            ("btree_map", "Values") => (IterSource::BTreeMap, IterYield::Values),
            _ => return None,
        };
        Some(IterKind { source, yields })
    }

    fn is_map(&self) -> bool {
        matches!(self.source, IterSource::HashMap | IterSource::BTreeMap)
    }

    /// Source collection over `elem`, or a map from `elem` to `val_elem`.
    fn container_type(&self, elem: &ParamElem, val_elem: Option<&ParamElem>) -> TokenStream2 {
        let (k, v) = (elem.harness_type(), val_elem.map(ParamElem::harness_type));
        match self.source {
            IterSource::Vec => quote! { ::std::vec::Vec<#k> },
            IterSource::VecDeque => quote! { ::std::collections::VecDeque<#k> },
            IterSource::HashSet => quote! { ::std::collections::HashSet<#k> },
            IterSource::BTreeSet => quote! { ::std::collections::BTreeSet<#k> },
            IterSource::HashMap => quote! { ::std::collections::HashMap<#k, #v> },
            IterSource::BTreeMap => quote! { ::std::collections::BTreeMap<#k, #v> },
        }
    }

    fn item_type(&self, elem: &ParamElem, val_elem: Option<&ParamElem>) -> TokenStream2 {
        let (k, v) = (elem.harness_type(), val_elem.map(ParamElem::harness_type));
        match self.yields {
            IterYield::Keys => k,
            IterYield::Values => quote! { #v },
            _ if self.is_map() => quote! { (#k, #v) },
            _ => k,
        }
    }

    fn make_iter(&self, c: &Ident) -> TokenStream2 {
        match self.yields {
            IterYield::Refs => quote! { #c.iter() },
            IterYield::Owned => quote! { #c.clone().into_iter() },
            IterYield::Keys => quote! { #c.keys() },
            IterYield::Values => quote! { #c.values() },
        }
    }

    /// `it`'s items as owned values, matching `item_type`.
    fn owned_items(&self, it: TokenStream2) -> TokenStream2 {
        match self.yields {
            IterYield::Owned => it,
            IterYield::Refs if self.is_map() => quote! { #it.map(|(k, v)| (k.clone(), v.clone())) },
            _ => quote! { #it.cloned() },
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceMode {
    Owned,
    Ref,
    MutRef,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceTier {
    Pptr,
    Raw,
}

/// Element type inside a parametrised collection (`Vec<E>`, `&[E]`, `Option<E>`, ...).
#[derive(Clone, Debug)]
pub enum ParamElem {
    Primitive(Type),
    UserType(Ident),
}

impl ParamElem {
    /// Same tokens as the harness type: user types are their own spec type.
    pub fn spec_type(&self) -> TokenStream2 {
        self.harness_type()
    }

    /// Harness sample type; user types sample their own type, never `Exec*`.
    pub fn harness_type(&self) -> TokenStream2 {
        match self {
            ParamElem::Primitive(ty) => quote! { #ty },
            ParamElem::UserType(name) => quote! { #name },
        }
    }
}

impl ParamShape {
    pub fn harness_type(&self) -> TokenStream2 {
        match self {
            ParamShape::Primitive(ty) => quote! { #ty },
            ParamShape::RefPrimitive(ty) => quote! { #ty },
            ParamShape::OwnedVec(e) | ParamShape::Slice(e) => {
                let inner = e.harness_type();
                quote! { ::std::vec::Vec<#inner> }
            }
            ParamShape::OwnedVecDeque(e) => {
                let inner = e.harness_type();
                quote! { ::std::collections::VecDeque<#inner> }
            }
            // Sampled as the declared `sample` type, materialized via `inject` at use sites.
            ParamShape::OpaqueConcretize(t) => {
                let sample = concretize_info(&t.to_string())
                    .map(|i| parse_concretize_type(&i.sample))
                    .unwrap_or_else(|| verus_syn::parse_quote! { () });
                quote! { #sample }
            }
            ParamShape::OwnedArray(e, _) | ParamShape::RefArray(e, _) => {
                // Fixed length is enforced by the strategy (`N..=N`).
                let inner = e.harness_type();
                quote! { ::std::vec::Vec<#inner> }
            }
            ParamShape::OwnedOption(e) => {
                let inner = e.harness_type();
                quote! { ::std::option::Option<#inner> }
            }
            ParamShape::OwnedResult(t, e) => {
                let t_ty = t.harness_type();
                let e_ty = e.harness_type();
                quote! { ::std::result::Result<#t_ty, #e_ty> }
            }
            ParamShape::OwnedHashMap(k, v) => {
                let kt = k.harness_type();
                let vt = v.harness_type();
                quote! { ::std::collections::HashMap<#kt, #vt> }
            }
            ParamShape::OwnedHashSet(e) => {
                let inner = e.harness_type();
                quote! { ::std::collections::HashSet<#inner> }
            }
            ParamShape::OwnedBTreeMap(k, v) => {
                let kt = k.harness_type();
                let vt = v.harness_type();
                quote! { ::std::collections::BTreeMap<#kt, #vt> }
            }
            ParamShape::OwnedBTreeSet(e) => {
                let inner = e.harness_type();
                quote! { ::std::collections::BTreeSet<#inner> }
            }
            // Sampled as `HashMap<T, usize>`, wrapped in `ExecMultiset` at the call site.
            ParamShape::OwnedMultiset(e) => {
                let inner = e.harness_type();
                quote! { ::std::collections::HashMap<#inner, usize> }
            }
            ParamShape::RefUserType(name) | ParamShape::OwnedUserType(name) => {
                quote! { #name }
            }
            ParamShape::RefStr | ParamShape::OwnedString => {
                quote! { ::std::string::String }
            }
            ParamShape::MutRef(inner) => inner.harness_type(),
            ParamShape::Resource { value_ty, .. } => {
                quote! { ::std::option::Option<#value_ty> }
            }
            ParamShape::ResourceHandle { .. } => quote! { () },
            ParamShape::PredFn(e) => {
                let inner = e.harness_type();
                quote! { ::verus_spec_check::VcheckPred<#inner> }
            }
            ParamShape::IterState {
                kind,
                elem,
                val_elem,
                ..
            } => {
                let c = kind.container_type(elem, val_elem.as_ref());
                quote! { (#c, usize) }
            }
        }
    }

    /// Argument expression for the real `super::<fn>(...)` call.
    fn arg_for_real_call(&self, harness_ident: &Ident) -> TokenStream2 {
        match self {
            ParamShape::Primitive(_) => quote! { #harness_ident },
            // Bound by `pre_call_binding`.
            ParamShape::RefPrimitive(_) => quote! { &#harness_ident },
            ParamShape::OwnedVec(_) | ParamShape::OwnedVecDeque(_) => {
                quote! { #harness_ident.clone() }
            }
            ParamShape::OpaqueConcretize(t) => {
                let inject = concretize_info(&t.to_string())
                    .map(|i| i.inject_expr(t))
                    .unwrap_or_else(|| verus_syn::parse_quote! { compile_error!() });
                quote! { &#inject(#harness_ident.clone()) }
            }
            ParamShape::Slice(_) => quote! { #harness_ident.as_slice() },
            ParamShape::OwnedArray(elem, len) => {
                let elem_ty = elem.harness_type();
                quote! {
                    ::core::array::from_fn::<#elem_ty, #len, _>(|i| #harness_ident[i].clone())
                }
            }
            ParamShape::RefArray(elem, len) => {
                let elem_ty = elem.harness_type();
                quote! {
                    &::core::array::from_fn::<#elem_ty, #len, _>(|i| #harness_ident[i].clone())
                }
            }
            ParamShape::OwnedOption(_) => quote! { #harness_ident.clone() },
            ParamShape::OwnedResult(_, _) => quote! { #harness_ident.clone() },
            ParamShape::OwnedHashMap(_, _) => quote! { #harness_ident.clone() },
            ParamShape::OwnedHashSet(_) => quote! { #harness_ident.clone() },
            ParamShape::OwnedBTreeMap(_, _) => quote! { #harness_ident.clone() },
            ParamShape::OwnedBTreeSet(_) => quote! { #harness_ident.clone() },
            ParamShape::OwnedMultiset(_) => {
                let v = crate::syntax::Vstd(harness_ident.span());
                quote! {
                    #v::contrib::exec_spec::ExecMultiset { m: #harness_ident.clone() }
                }
            }
            ParamShape::RefUserType(_) => quote! { &#harness_ident },
            ParamShape::OwnedUserType(_) => quote! { #harness_ident.clone() },
            ParamShape::RefStr => quote! { #harness_ident.as_str() },
            ParamShape::OwnedString => quote! { #harness_ident.clone() },
            ParamShape::Resource { .. } => {
                // `Vstd` is `crate` inside vstd itself and `::vstd` downstream.
                let v = crate::syntax::Vstd(harness_ident.span());
                quote! { #v::prelude::Tracked::assume_new() }
            }
            // Already shadowed with `guard.handle()` by the paired Resource's `pre_call_binding`.
            ParamShape::ResourceHandle { .. } => quote! { #harness_ident },
            ParamShape::MutRef(inner) => match inner.as_ref() {
                ParamShape::Slice(_) => quote! { #harness_ident.as_mut_slice() },
                _ => quote! { &mut #harness_ident },
            },
            ParamShape::PredFn(e) => {
                let inner = e.harness_type();
                quote! { |__vcheck_x: &#inner| #harness_ident.call(__vcheck_x) }
            }
            ParamShape::IterState { .. } => quote! {
                compile_error!("verus_spec_check internal: iterator param requires its prebinding")
            },
        }
    }

    /// Pre-call `let` for shapes whose borrow must outlive a temporary; returns `(ident, stmt)`.
    pub fn pre_call_binding(&self, harness_ident: &Ident) -> Option<(Ident, TokenStream2)> {
        match self {
            ParamShape::OwnedArray(elem, len) | ParamShape::RefArray(elem, len) => {
                let elem_ty = elem.harness_type();
                let bound = format_ident!("__vcheck_arr_{}", harness_ident);
                let stmt = quote! {
                    let #bound: [#elem_ty; #len] =
                        ::core::array::from_fn(|i| #harness_ident[i].clone());
                };
                Some((bound, stmt))
            }
            // Stable address across the call, avoiding a temporary borrow.
            ParamShape::RefPrimitive(ty) => {
                let bound = format_ident!("__vcheck_ref_{}", harness_ident);
                let stmt = quote! {
                    let #bound: &#ty = &#harness_ident;
                };
                Some((bound, stmt))
            }
            ParamShape::MutRef(inner) => match inner.as_ref() {
                ParamShape::OwnedArray(elem, len) => {
                    let elem_ty = elem.harness_type();
                    let bound = format_ident!("__vcheck_arr_{}", harness_ident);
                    let stmt = quote! {
                        let mut #bound: [#elem_ty; #len] =
                            ::core::array::from_fn(|i| #harness_ident[i].clone());
                    };
                    Some((bound, stmt))
                }
                _ => inner.pre_call_binding(harness_ident),
            },
            // Emitted after requires filters so rejected samples never build iterators.
            ParamShape::IterState { kind, .. } => {
                let c = format_ident!("__vcheck_iter_c_{}", harness_ident);
                let cur = format_ident!("__vcheck_iter_cur_{}", harness_ident);
                let bound = format_ident!("__vcheck_it_{}", harness_ident);
                let make_iter = kind.make_iter(&c);
                let stmt = quote! {
                    let mut #bound = #make_iter;
                    for _ in 0..#cur {
                        let _ = #bound.next();
                    }
                };
                Some((bound, stmt))
            }
            // Replays the constructor into real memory and shadows the paired handle with the pointer.
            ParamShape::Resource {
                value_ty,
                handle_ident,
                mode,
                tier,
            } => {
                let guard = resource_guard_ident(harness_ident);
                let handle = handle_ident
                    .as_ref()
                    .expect("resource param must be paired before emission");
                let tier = tier.expect("tier set by pairing");
                let v = crate::syntax::Vstd(harness_ident.span());
                // Ops emitted here, not in a vstd_ext impl, so they bind to whichever vstd is in scope.
                let ops = match tier {
                    ResourceTier::Pptr => quote! {
                        |__vcheck_v: #value_ty| #v::simple_pptr::PPtr::<#value_ty>::new(__vcheck_v).0,
                        || #v::simple_pptr::PPtr::<#value_ty>::empty().0,
                        // Move the payload out (dropping it exactly once), then free.
                        |__vcheck_h: #v::simple_pptr::PPtr<#value_ty>| {
                            let _ = __vcheck_h.into_inner(#v::prelude::Tracked::assume_new());
                        },
                        |__vcheck_h: #v::simple_pptr::PPtr<#value_ty>| {
                            __vcheck_h.free(#v::prelude::Tracked::assume_new());
                        },
                    },
                    ResourceTier::Raw => quote! {
                        |__vcheck_v: #value_ty| {
                            let (__vcheck_p8, _, _) = #v::raw_ptr::allocate(
                                ::core::mem::size_of::<#value_ty>(),
                                ::core::mem::align_of::<#value_ty>(),
                            );
                            let __vcheck_p = __vcheck_p8 as *mut #value_ty;
                            #v::raw_ptr::ptr_mut_write(
                                __vcheck_p,
                                #v::prelude::Tracked::assume_new(),
                                __vcheck_v,
                            );
                            __vcheck_p
                        },
                        || {
                            let (__vcheck_p8, _, _) = #v::raw_ptr::allocate(
                                ::core::mem::size_of::<#value_ty>(),
                                ::core::mem::align_of::<#value_ty>(),
                            );
                            __vcheck_p8 as *mut #value_ty
                        },
                        |__vcheck_h: *mut #value_ty| {
                            // Move the payload out (dropping it exactly once), then deallocate.
                            let _ = #v::raw_ptr::ptr_mut_read(
                                __vcheck_h,
                                #v::prelude::Tracked::assume_new(),
                            );
                            #v::raw_ptr::deallocate(
                                __vcheck_h as *mut u8,
                                ::core::mem::size_of::<#value_ty>(),
                                ::core::mem::align_of::<#value_ty>(),
                                #v::prelude::Tracked::assume_new(),
                                #v::prelude::Tracked::assume_new(),
                            );
                        },
                        |__vcheck_h: *mut #value_ty| {
                            #v::raw_ptr::deallocate(
                                __vcheck_h as *mut u8,
                                ::core::mem::size_of::<#value_ty>(),
                                ::core::mem::align_of::<#value_ty>(),
                                #v::prelude::Tracked::assume_new(),
                                #v::prelude::Tracked::assume_new(),
                            );
                        },
                    },
                };
                // Only `&mut` guards transition after the call; `allow(unused_mut)` covers the no-directive case.
                let let_guard = if matches!(mode, ResourceMode::MutRef) {
                    quote! { #[allow(unused_mut)] let mut #guard }
                } else {
                    quote! { let #guard }
                };
                let stmt = quote! {
                    // Consume the sampled `()` placeholder to avoid an unused-variable warning.
                    let _ = &#handle;
                    #let_guard = ::verus_spec_check_vstd_ext::resource::VcheckDynResourceGuard::materialize(
                        ::verus_spec_check_vstd_ext::exec_mem_contents_from_option(
                            #harness_ident.clone(),
                        ),
                        #ops
                    );
                    let #handle = #guard.handle();
                };
                Some((guard, stmt))
            }
            _ => None,
        }
    }

    pub fn arg_with_optional_prebinding(
        &self,
        harness_ident: &Ident,
        prebound: Option<&Ident>,
    ) -> TokenStream2 {
        match (self, prebound) {
            (ParamShape::OwnedArray(_, _), Some(b)) => quote! { #b },
            (ParamShape::RefArray(_, _), Some(b)) => quote! { &#b },
            (ParamShape::RefPrimitive(_), Some(b)) => quote! { #b },
            (ParamShape::MutRef(inner), Some(b))
                if matches!(inner.as_ref(), ParamShape::OwnedArray(_, _)) =>
            {
                quote! { &mut #b }
            }
            (ParamShape::IterState { by_mut: true, .. }, Some(b)) => quote! { &mut #b },
            (ParamShape::IterState { by_mut: false, .. }, Some(b)) => quote! { #b },
            _ => self.arg_for_real_call(harness_ident),
        }
    }

    /// Contract form of `<param>.deep_view()`: the `Exec*` value the `exec_*` spec fns expect.
    pub fn call_form_for_deep_view(&self, harness_ident: &Ident) -> TokenStream2 {
        match self {
            ParamShape::Primitive(_) => quote! { #harness_ident },
            ParamShape::RefPrimitive(_) => quote! { #harness_ident },
            ParamShape::OwnedVec(_) => quote! { #harness_ident.as_slice() },
            ParamShape::OwnedVecDeque(_) => {
                quote! { ::verus_spec_check::__vcheck_vecdeque_slice(&#harness_ident).as_slice() }
            }
            // Params of view-based specs are `&T`, so this composes to `realize(&inject(sample))`.
            ParamShape::OpaqueConcretize(t) => {
                let inject = concretize_info(&t.to_string())
                    .map(|i| i.inject_expr(t))
                    .unwrap_or_else(|| verus_syn::parse_quote! { compile_error!() });
                quote! { &#inject(#harness_ident.clone()) }
            }
            ParamShape::Slice(_) => quote! { #harness_ident.as_slice() },
            ParamShape::OwnedArray(_, _) | ParamShape::RefArray(_, _) => {
                quote! { #harness_ident.as_slice() }
            }
            ParamShape::OwnedOption(_) => quote! { &#harness_ident },
            ParamShape::OwnedResult(_, _) => quote! { &#harness_ident },
            ParamShape::OwnedHashMap(_, _) => quote! { &#harness_ident },
            ParamShape::OwnedHashSet(_) => quote! { &#harness_ident },
            ParamShape::OwnedBTreeMap(_, _) => quote! { &#harness_ident },
            ParamShape::OwnedBTreeSet(_) => quote! { &#harness_ident },
            ParamShape::OwnedMultiset(_) => {
                let v = crate::syntax::Vstd(harness_ident.span());
                quote! {
                    &#v::contrib::exec_spec::ExecMultiset { m: #harness_ident.clone() }
                }
            }
            ParamShape::RefUserType(name) | ParamShape::OwnedUserType(name) => {
                // Fully-qualified so it resolves across files and triggers `ToExecModel`'s `on_unimplemented` (method syntax gives E0599).
                quote! {
                    &<#name as ::verus_spec_check::ToExecModel>::to_exec_model(&#harness_ident)
                }
            }
            ParamShape::RefStr | ParamShape::OwnedString => {
                // Helper call, not a block: `{ ... }` trips proptest's format-string scanner in `prop_assert!`.
                quote! {
                    ::verus_spec_check::__vcheck_str_chars(&#harness_ident).as_slice()
                }
            }
            // Post-call view; `&mut [E; N]` reads the materialized `__vcheck_arr_<id>`, not the harness Vec.
            ParamShape::MutRef(inner) => match inner.as_ref() {
                ParamShape::OwnedArray(_, _) => {
                    let arr_id = format_ident!("__vcheck_arr_{}", harness_ident);
                    quote! { #arr_id.as_slice() }
                }
                _ => inner.call_form_for_deep_view(harness_ident),
            },
            // Defensive: whole-view projections are rejected in the resource pre-pass.
            ParamShape::Resource { .. } => {
                let model = resource_model_ident(harness_ident);
                quote! { &#model }
            }
            ParamShape::ResourceHandle { .. } => quote! { #harness_ident },
            // Defensive: preds are only reached via `call_ensures`/`call_requires`.
            ParamShape::PredFn(_) => quote! { #harness_ident },
            // `.1` is constant across `next()`; `.0` is NOT updated post-call.
            ParamShape::IterState { .. } => {
                let cur = format_ident!("__vcheck_iter_cur_{}", harness_ident);
                let order = format_ident!("__vcheck_iter_order_{}", harness_ident);
                quote! { (#cur as i64, #order.as_slice()) }
            }
        }
    }

    /// Owned pre-call deep_view of a `&mut` param, so `old(<id>)@` survives mutation; `None` for non-mut shapes.
    pub fn pre_call_view_snapshot(&self, harness_ident: &Ident) -> Option<TokenStream2> {
        if let ParamShape::IterState { .. } = self {
            let cur = format_ident!("__vcheck_iter_cur_{}", harness_ident);
            let order = format_ident!("__vcheck_iter_order_{}", harness_ident);
            return Some(quote! { (#cur as i64, #order.as_slice()) });
        }
        let inner = match self {
            ParamShape::MutRef(inner) => inner,
            _ => return None,
        };
        let snap = format_ident!("__vcheck_pre_{}", harness_ident);
        match inner.as_ref() {
            ParamShape::OwnedVec(_) => Some(quote! { #snap.as_slice() }),
            ParamShape::OwnedVecDeque(_) => Some(quote! {
                ::verus_spec_check::__vcheck_vecdeque_slice(&#snap).as_slice()
            }),
            ParamShape::Slice(_) => Some(quote! { #snap.as_slice() }),
            // Harness binding is the Vec; the array is built after the snapshot.
            ParamShape::OwnedArray(_, _) => Some(quote! { #snap.as_slice() }),
            ParamShape::OwnedString => Some(quote! {
                ::verus_spec_check::__vcheck_str_chars(&#snap).as_slice()
            }),
            ParamShape::OwnedOption(_)
            | ParamShape::OwnedResult(_, _)
            | ParamShape::OwnedHashMap(_, _)
            | ParamShape::OwnedHashSet(_)
            | ParamShape::OwnedBTreeMap(_, _)
            | ParamShape::OwnedBTreeSet(_)
            | ParamShape::OwnedUserType(_) => Some(quote! { &#snap }),
            ParamShape::Primitive(_) => Some(quote! { #snap }),
            ParamShape::RefPrimitive(_) => Some(quote! { #snap }),
            _ => None,
        }
    }

    /// `let __vcheck_pre_<id> = ...;` paired with `pre_call_view_snapshot`.
    pub fn pre_state_let(&self, harness_ident: &Ident) -> Option<TokenStream2> {
        // Before requires filters so requires can filter on the model without materializing memory.
        if let ParamShape::Resource { .. } = self {
            let model = resource_model_ident(harness_ident);
            return Some(quote! {
                let #model = ::verus_spec_check_vstd_ext::exec_mem_contents_from_option(
                    #harness_ident.clone(),
                );
            });
        }
        // Order materialized once (stable, so the later live iterator matches); before requires filters.
        if let ParamShape::IterState {
            kind,
            elem,
            val_elem,
            ..
        } = self
        {
            let c = format_ident!("__vcheck_iter_c_{}", harness_ident);
            let cur = format_ident!("__vcheck_iter_cur_{}", harness_ident);
            let order = format_ident!("__vcheck_iter_order_{}", harness_ident);
            let (rest, pre_rest) = iter_rest_idents(harness_ident);
            let t = kind.item_type(elem, val_elem.as_ref());
            let make_iter = kind.make_iter(&c);
            let items = kind.owned_items(make_iter.clone());
            return Some(quote! {
                let #c = #harness_ident.0.clone();
                let #order: ::std::vec::Vec<#t> = #items.collect();
                let #cur: usize = if #order.len() == 0 {
                    0
                } else {
                    #harness_ident.1 % (#order.len() + 1)
                };
                let #pre_rest: ::std::vec::Vec<_> = #make_iter.skip(#cur).collect();
                let #rest = #pre_rest.clone();
            });
        }
        let inner = match self {
            ParamShape::MutRef(inner) => inner,
            _ => return None,
        };
        let snap = format_ident!("__vcheck_pre_{}", harness_ident);
        // `VecDeque::clone` never terminates on boundary-length ZST deques; the helper is O(1) for them.
        if matches!(inner.as_ref(), ParamShape::OwnedVecDeque(_)) {
            return Some(quote! {
                let #snap = ::verus_spec_check::__vcheck_vecdeque_snapshot(&#harness_ident);
            });
        }
        // Non-Clone shapes are rejected earlier by emit_harness.
        Some(quote! {
            let #snap = #harness_ident.clone();
        })
    }

    /// Post-call `let` resolving an iterator's `remaining()` prophecy by draining it, like a returned borrow.
    pub fn prophecy_resolution_let(&self, harness_ident: &Ident) -> Option<TokenStream2> {
        let ParamShape::IterState { by_mut: true, .. } = self else {
            return None;
        };
        let it = format_ident!("__vcheck_it_{}", harness_ident);
        let (rest, _) = iter_rest_idents(harness_ident);
        Some(quote! {
            let #rest: ::std::vec::Vec<_> = #it.collect();
        })
    }

    /// Contract forms of `<id>.remaining()` (the resolved prophecy post-call) and `old(<id>).remaining()`.
    pub fn remaining_forms(&self, harness_ident: &Ident) -> Option<(TokenStream2, TokenStream2)> {
        let ParamShape::IterState { .. } = self else {
            return None;
        };
        let (rest, pre_rest) = iter_rest_idents(harness_ident);
        Some((quote! { #rest.as_slice() }, quote! { #pre_rest.as_slice() }))
    }

    /// Spec-side view type for synthesised helper spec fns; unqualified so the engine recognises `Seq`/`Map`/etc.
    pub fn spec_type(&self) -> TokenStream2 {
        match self {
            ParamShape::Primitive(ty) => quote! { #ty },
            ParamShape::RefPrimitive(ty) => quote! { #ty },
            ParamShape::OpaqueConcretize(_) => quote! { int },
            ParamShape::OwnedVec(e) | ParamShape::Slice(e) | ParamShape::OwnedVecDeque(e) => {
                let inner = e.spec_type();
                quote! { Seq<#inner> }
            }
            ParamShape::OwnedArray(e, _) | ParamShape::RefArray(e, _) => {
                let inner = e.spec_type();
                quote! { Seq<#inner> }
            }
            ParamShape::OwnedOption(e) => {
                let inner = e.spec_type();
                quote! { Option<#inner> }
            }
            ParamShape::OwnedResult(t, e) => {
                let tt = t.spec_type();
                let et = e.spec_type();
                quote! { Result<#tt, #et> }
            }
            ParamShape::OwnedHashMap(k, v) => {
                let kt = k.spec_type();
                let vt = v.spec_type();
                quote! { Map<#kt, #vt> }
            }
            ParamShape::OwnedHashSet(e) => {
                let inner = e.spec_type();
                quote! { Set<#inner> }
            }
            ParamShape::OwnedBTreeMap(k, v) => {
                let kt = k.spec_type();
                let vt = v.spec_type();
                quote! { Map<#kt, #vt> }
            }
            ParamShape::OwnedBTreeSet(e) => {
                let inner = e.spec_type();
                quote! { Set<#inner> }
            }
            ParamShape::OwnedMultiset(e) => {
                let inner = e.spec_type();
                quote! { Multiset<#inner> }
            }
            ParamShape::RefUserType(n) | ParamShape::OwnedUserType(n) => quote! { #n },
            ParamShape::RefStr | ParamShape::OwnedString => {
                quote! { Seq<char> }
            }
            ParamShape::MutRef(inner) => inner.spec_type(),
            ParamShape::Resource { value_ty, .. } => quote! { MemContents<#value_ty> },
            // Unit keeps the synthetic signature well-formed.
            ParamShape::ResourceHandle { .. } => quote! { () },
            // No spec value for a closure; unit keeps synthetic signatures well-formed.
            ParamShape::PredFn(_) => quote! { () },
            ParamShape::IterState {
                kind,
                elem,
                val_elem,
                ..
            } => {
                let item = kind.item_type(elem, val_elem.as_ref());
                quote! { (int, Seq<#item>) }
            }
        }
    }
}

/// Strip a leading `Exec` if the rest names a user type.
pub fn strip_exec_prefix<'a>(name: &'a str, user_types: &HashSet<String>) -> Option<&'a str> {
    if let Some(rest) = name.strip_prefix("Exec") {
        if user_types.contains(rest) {
            return Some(rest);
        }
    }
    None
}

pub fn classify_param_elem(ty: &Type, user_types: &HashSet<String>) -> Result<ParamElem, Error> {
    // Peel macro-substitution hygiene wrappers.
    let ty = match ty {
        Type::Group(g) => g.elem.as_ref(),
        Type::Paren(p) => p.elem.as_ref(),
        _ => ty,
    };
    // Unit enables ZST containers like `Vec<()>`, where max-length containers cost O(1) memory.
    if matches!(ty, Type::Tuple(t) if t.elems.is_empty()) {
        return Ok(ParamElem::Primitive(ty.clone()));
    }
    if let Type::Path(tp) = ty {
        if tp.qself.is_none() && tp.path.segments.len() == 1 {
            let seg = &tp.path.segments[0];
            let name = seg.ident.to_string();
            if user_types.contains(&name) && matches!(seg.arguments, PathArguments::None) {
                return Ok(ParamElem::UserType(seg.ident.clone()));
            }
            if let Some(stripped) = strip_exec_prefix(&name, user_types) {
                if matches!(seg.arguments, PathArguments::None) {
                    return Ok(ParamElem::UserType(Ident::new(stripped, seg.ident.span())));
                }
            }
            if is_primitive_like(&name) {
                return Ok(ParamElem::Primitive(ty.clone()));
            }
            // Unknown capitalized name: external user type, resolved by trait lookup across files.
            if matches!(seg.arguments, PathArguments::None)
                && name.chars().next().is_some_and(|c| c.is_uppercase())
            {
                return Ok(ParamElem::UserType(seg.ident.clone()));
            }
        }
    }
    Err(Error::new_spanned(
        ty,
        "verus_spec_check: nested element must be a primitive or a user-defined struct/enum",
    ))
}

/// Lenient `Err` element of a returned `Result`: the payload is never sampled or compared, only the variant.
pub fn classify_return_result_err_elem(ty: &Type, user_types: &HashSet<String>) -> ParamElem {
    match classify_param_elem(ty, user_types) {
        Ok(elem) => elem,
        Err(_) => {
            let ty = match ty {
                Type::Group(g) => g.elem.as_ref(),
                Type::Paren(p) => p.elem.as_ref(),
                other => other,
            };
            ParamElem::Primitive(ty.clone())
        }
    }
}

/// `Tracked<PointsTo<V>>` (optionally `&`/`&mut`, any module path) to `(V, mode)`.
pub fn tracked_points_to_resource(ty: &Type) -> Option<(Type, ResourceMode)> {
    let tp = match ty {
        Type::Path(tp) if tp.qself.is_none() => tp,
        _ => return None,
    };
    let seg = tp.path.segments.last()?;
    if seg.ident != "Tracked" {
        return None;
    }
    let inner = match &seg.arguments {
        PathArguments::AngleBracketed(ab) if ab.args.len() == 1 => match &ab.args[0] {
            verus_syn::GenericArgument::Type(t) => t,
            _ => return None,
        },
        _ => return None,
    };
    let (perm_ty, mode) = match inner {
        Type::Reference(r) => (
            r.elem.as_ref(),
            if r.mutability.is_some() {
                ResourceMode::MutRef
            } else {
                ResourceMode::Ref
            },
        ),
        other => (other, ResourceMode::Owned),
    };
    let ptp = match perm_ty {
        Type::Path(ptp) if ptp.qself.is_none() => ptp,
        _ => return None,
    };
    let pseg = ptp.path.segments.last()?;
    if pseg.ident != "PointsTo" {
        return None;
    }
    match &pseg.arguments {
        PathArguments::AngleBracketed(ab) if ab.args.len() == 1 => match &ab.args[0] {
            verus_syn::GenericArgument::Type(v) => Some((v.clone(), mode)),
            _ => None,
        },
        _ => None,
    }
}

pub fn pptr_handle_value_ty(ty: &Type) -> Option<Type> {
    let tp = match ty {
        Type::Path(tp) if tp.qself.is_none() => tp,
        _ => return None,
    };
    let seg = tp.path.segments.last()?;
    if seg.ident != "PPtr" {
        return None;
    }
    match &seg.arguments {
        PathArguments::AngleBracketed(ab) if ab.args.len() == 1 => match &ab.args[0] {
            verus_syn::GenericArgument::Type(v) => Some(v.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// Inner ident of the Verus `Tracked(name)` permission pattern.
pub fn tracked_pat_inner_ident(pat: &Pat) -> Option<Ident> {
    if let Pat::TupleStruct(ts) = pat {
        if ts
            .path
            .segments
            .last()
            .map(|s| s.ident == "Tracked")
            .unwrap_or(false)
            && ts.elems.len() == 1
        {
            if let Pat::Ident(pi) = &ts.elems[0] {
                return Some(pi.ident.clone());
            }
        }
    }
    None
}

pub fn resource_model_ident(perm: &Ident) -> Ident {
    format_ident!("__vcheck_model_{}", perm)
}
pub fn resource_guard_ident(perm: &Ident) -> Ident {
    format_ident!("__vcheck_guard_{}", perm)
}
pub fn resource_post_model_ident(perm: &Ident) -> Ident {
    format_ident!("__vcheck_post_model_{}", perm)
}
/// Items left in an iterator: live, and as of the call.
fn iter_rest_idents(iter: &Ident) -> (Ident, Ident) {
    (
        format_ident!("__vcheck_iter_rest_{}", iter),
        format_ident!("__vcheck_iter_pre_rest_{}", iter),
    )
}

/// `impl Fn(&T) -> bool` to classified `T`; `None` if not that shape, `Some(Err)` if `T` is unsupported.
pub fn pred_fn_elem(
    it: &verus_syn::TypeImplTrait,
    user_types: &HashSet<String>,
) -> Option<Result<ParamElem, Error>> {
    for bound in &it.bounds {
        if let verus_syn::TypeParamBound::Trait(tb) = bound {
            let seg = tb.path.segments.last()?;
            if seg.ident != "Fn" {
                continue;
            }
            let verus_syn::PathArguments::Parenthesized(pargs) = &seg.arguments else {
                continue;
            };
            if pargs.inputs.len() != 1 {
                continue;
            }
            let Type::Reference(arg_ref) = &pargs.inputs[0] else {
                continue;
            };
            if arg_ref.mutability.is_some() {
                continue;
            }
            let verus_syn::ReturnType::Type(_, _, _, out_ty) = &pargs.output else {
                continue;
            };
            let is_bool = matches!(
                out_ty.as_ref(),
                Type::Path(tp) if tp.qself.is_none()
                    && tp.path.segments.len() == 1
                    && tp.path.segments[0].ident == "bool"
            );
            if !is_bool {
                continue;
            }
            return Some(classify_param_elem(&arg_ref.elem, user_types));
        }
    }
    None
}

pub fn classify_param_type(ty: &Type, user_types: &HashSet<String>) -> Result<ParamShape, Error> {
    // Peel hygiene wrappers so macro-expanded `$uN` types (e.g. in `num_specs!`) classify.
    let ty = match ty {
        Type::Group(g) => g.elem.as_ref(),
        Type::Paren(p) => p.elem.as_ref(),
        _ => ty,
    };
    if let Some((value_ty, mode)) = tracked_points_to_resource(ty) {
        return Ok(ParamShape::Resource {
            value_ty: Box::new(value_ty),
            mode,
            handle_ident: None,
            tier: None,
        });
    }
    if let Some(value_ty) = pptr_handle_value_ty(ty) {
        return Ok(ParamShape::ResourceHandle {
            value_ty: Box::new(value_ty),
            tier: ResourceTier::Pptr,
        });
    }
    // Raw pointer handle, the `raw_ptr` tier; unpaired ones get the pairing diagnostic.
    if let Type::Ptr(type_ptr) = ty {
        return Ok(ParamShape::ResourceHandle {
            value_ty: Box::new((*type_ptr.elem).clone()),
            tier: ResourceTier::Raw,
        });
    }
    match ty {
        // Bare `()` from `#[vcheck(T = ())]` for ZST length-boundary testing.
        Type::Tuple(t) if t.elems.is_empty() => {
            return Ok(ParamShape::Primitive(ty.clone()));
        }
        Type::Array(arr) => {
            let elem = classify_param_elem(&arr.elem, user_types)?;
            return Ok(ParamShape::OwnedArray(elem, arr.len.clone()));
        }
        // Only a unary borrowed arg returning `bool`; other Fn shapes fall to the unsupported diagnostic.
        Type::ImplTrait(it) => {
            if let Some(elem) = pred_fn_elem(it, user_types) {
                return Ok(ParamShape::PredFn(elem?));
            }
            return Err(Error::new_spanned(
                ty,
                "verus_spec_check: unsupported `impl Trait` parameter. The only \
                 supported form is a predicate `impl Fn(&T) -> bool` (sampled \
                 from the `VcheckPred` family; see verus_spec_check_runtime::pred).",
            ));
        }
        Type::Reference(type_ref) => {
            let is_mut = type_ref.mutability.is_some();
            if is_mut {
                if let Type::Slice(slice) = type_ref.elem.as_ref() {
                    let elem = classify_param_elem(&slice.elem, user_types)?;
                    return Ok(ParamShape::MutRef(Box::new(ParamShape::Slice(elem))));
                }
                if let Type::Array(arr) = type_ref.elem.as_ref() {
                    let elem = classify_param_elem(&arr.elem, user_types)?;
                    return Ok(ParamShape::MutRef(Box::new(ParamShape::OwnedArray(
                        elem,
                        arr.len.clone(),
                    ))));
                }
                if let Some(shape) = iter_param_shape(&type_ref.elem, true, user_types) {
                    return shape;
                }
                if let Type::Path(tp) = type_ref.elem.as_ref() {
                    if tp.qself.is_none() && tp.path.segments.len() == 1 {
                        let name = tp.path.segments[0].ident.to_string();
                        if name == "str" {
                            return Err(Error::new_spanned(
                                ty,
                                "verus_spec_check: `&mut str` parameters are not supported. \
Pass the data by `&mut String` so the harness can snapshot it.",
                            ));
                        }
                    }
                }
                // `&mut T` samples the owned `T` and passes `&mut <id>`.
                let inner_owned: Type = (*type_ref.elem).clone();
                let inner_shape = classify_param_type(&inner_owned, user_types)?;
                // Only shapes that round-trip via clone+snapshot.
                match &inner_shape {
                    ParamShape::OwnedVec(_)
                    | ParamShape::OwnedVecDeque(_)
                    | ParamShape::OwnedHashMap(_, _)
                    | ParamShape::OwnedHashSet(_)
                    | ParamShape::OwnedBTreeMap(_, _)
                    | ParamShape::OwnedBTreeSet(_)
                    | ParamShape::OwnedString
                    | ParamShape::OwnedOption(_)
                    | ParamShape::OwnedResult(_, _)
                    | ParamShape::OwnedUserType(_)
                    | ParamShape::Primitive(_)
                    | ParamShape::Slice(_)
                    | ParamShape::OwnedArray(_, _) => {}
                    _ => {
                        return Err(Error::new_spanned(
                            ty,
                            "verus_spec_check: `&mut <T>` is supported for owned shapes \
(Vec, HashMap, HashSet, String, Option, user type, primitive). The inner type \
here doesn't fit; pass an owned form instead.",
                        ));
                    }
                }
                return Ok(ParamShape::MutRef(Box::new(inner_shape)));
            }
            if let Type::Slice(slice) = type_ref.elem.as_ref() {
                let elem = classify_param_elem(&slice.elem, user_types)?;
                return Ok(ParamShape::Slice(elem));
            }
            if let Type::Array(arr) = type_ref.elem.as_ref() {
                let elem = classify_param_elem(&arr.elem, user_types)?;
                return Ok(ParamShape::RefArray(elem, arr.len.clone()));
            }
            // Before the user-type path, since `str` isn't capitalized.
            if let Type::Path(tp) = type_ref.elem.as_ref() {
                if tp.qself.is_none() && tp.path.segments.len() == 1 {
                    let seg = &tp.path.segments[0];
                    let name = seg.ident.to_string();
                    if name == "str" && matches!(seg.arguments, PathArguments::None) {
                        return Ok(ParamShape::RefStr);
                    }
                }
            }
            // `&String` falls through to its own sampling path.
            {
                let inner = match type_ref.elem.as_ref() {
                    Type::Group(g) => g.elem.as_ref(),
                    Type::Paren(p) => p.elem.as_ref(),
                    other => other,
                };
                if let Type::Path(tp) = inner {
                    if tp.qself.is_none() && tp.path.segments.len() == 1 {
                        let seg = &tp.path.segments[0];
                        let name = seg.ident.to_string();
                        if matches!(seg.arguments, PathArguments::None)
                            && is_primitive_like(&name)
                            && name != "String"
                            // Spec-only types cannot be sampled.
                            && name != "nat"
                            && name != "int"
                            && name != "real"
                        {
                            return Ok(ParamShape::RefPrimitive(inner.clone()));
                        }
                    }
                }
            }
            if let Type::Path(tp) = type_ref.elem.as_ref() {
                if tp.qself.is_none() && tp.path.segments.len() == 1 {
                    let seg = &tp.path.segments[0];
                    let name = seg.ident.to_string();
                    if is_concretize_type(&name) && matches!(seg.arguments, PathArguments::None) {
                        return Ok(ParamShape::OpaqueConcretize(seg.ident.clone()));
                    }
                }
            }
            if let Type::Path(tp) = type_ref.elem.as_ref() {
                if tp.qself.is_none() && tp.path.segments.len() == 1 {
                    let seg = &tp.path.segments[0];
                    let name = seg.ident.to_string();
                    if user_types.contains(&name) && matches!(seg.arguments, PathArguments::None) {
                        return Ok(ParamShape::RefUserType(seg.ident.clone()));
                    }
                    if let Some(stripped) = strip_exec_prefix(&name, user_types) {
                        if matches!(seg.arguments, PathArguments::None) {
                            return Ok(ParamShape::RefUserType(Ident::new(
                                stripped,
                                seg.ident.span(),
                            )));
                        }
                    }
                }
            }
            // Likely a user type from another module.
            if let Type::Path(tp) = type_ref.elem.as_ref() {
                if tp.qself.is_none() && tp.path.segments.len() == 1 {
                    let seg = &tp.path.segments[0];
                    let name = seg.ident.to_string();
                    if name.chars().next().is_some_and(|c| c.is_uppercase()) {
                        return Err(Error::new_spanned(
                            ty,
                            format!(
                                "verus_spec_check: `&{name}` refers to a type that is not defined \
                                 inside this verus_spec_check_unverified! block.\n\n\
                                 The macro can only build a proptest strategy for types it can \
                                 see between its own braces; it cannot reach a `struct`/`enum` \
                                 declared in another module or file. Move `{name}` (and the \
                                 spec fns its contract uses) into this block to test against it.",
                                name = name
                            ),
                        ));
                    }
                }
            }
            Err(Error::new_spanned(
                ty,
                "verus_spec_check: unsupported reference parameter type. Supported: `&[E]` and \
                 `&UserType`. For `&Container<E>` (e.g. `&Vec<T>`, `&Option<T>`), supply \
                 the parameter by value (`Container<E>`) at the harness layer; the \
                 trusted body can still borrow internally.",
            ))
        }
        Type::Path(tp) if tp.qself.is_none() && !tp.path.segments.is_empty() => {
            let seg = tp.path.segments.last().unwrap();
            let name = seg.ident.to_string();
            let is_single_seg = tp.path.segments.len() == 1;
            if let Some(shape) = iter_param_shape(ty, false, user_types) {
                return shape;
            }
            if let Some(container) = Container::recognize(ty, seg)? {
                let elem = |t: &Type| classify_param_elem(t, user_types);
                return Ok(match container {
                    Container::Vec(t) => ParamShape::OwnedVec(elem(t)?),
                    Container::VecDeque(t) => ParamShape::OwnedVecDeque(elem(t)?),
                    Container::Option(t) => ParamShape::OwnedOption(elem(t)?),
                    Container::Result(t, e) => ParamShape::OwnedResult(elem(t)?, elem(e)?),
                    Container::HashMap(k, v) => ParamShape::OwnedHashMap(elem(k)?, elem(v)?),
                    Container::HashSet(t) => ParamShape::OwnedHashSet(elem(t)?),
                    Container::BTreeMap(k, v) => ParamShape::OwnedBTreeMap(elem(k)?, elem(v)?),
                    Container::BTreeSet(t) => ParamShape::OwnedBTreeSet(elem(t)?),
                    Container::Multiset(t) => ParamShape::OwnedMultiset(elem(t)?),
                });
            }
            match name.as_str() {
                "String" if is_single_seg => Ok(ParamShape::OwnedString),
                _ => {
                    if is_single_seg
                        && is_concretize_type(&name)
                        && matches!(seg.arguments, PathArguments::None)
                    {
                        return Ok(ParamShape::OpaqueConcretize(seg.ident.clone()));
                    }
                    if is_single_seg
                        && user_types.contains(&name)
                        && matches!(seg.arguments, PathArguments::None)
                    {
                        return Ok(ParamShape::OwnedUserType(seg.ident.clone()));
                    }
                    if is_single_seg {
                        if let Some(stripped) = strip_exec_prefix(&name, user_types) {
                            if matches!(seg.arguments, PathArguments::None) {
                                return Ok(ParamShape::OwnedUserType(Ident::new(
                                    stripped,
                                    seg.ident.span(),
                                )));
                            }
                        }
                    }
                    if is_single_seg && is_primitive_like(&name) {
                        return Ok(ParamShape::Primitive(ty.clone()));
                    }
                    Err(Error::new_spanned(
                        ty,
                        format!(
                            "verus_spec_check: unsupported parameter type `{}`. Supported: primitives, \
                             `Vec<E>`, `&[E]`, `Option<E>`, `HashMap<K, V>`, `HashSet<E>`, \
                             `Multiset<E>`, `&UserType`, and user-defined types.",
                            name
                        ),
                    ))
                }
            }
        }
        _ => Err(Error::new_spanned(
            ty,
            "verus_spec_check: unsupported parameter type.",
        )),
    }
}

/// A std collection iterator with its type arguments; `None` for other types.
fn iter_param_shape(
    ty: &Type,
    by_mut: bool,
    user_types: &HashSet<String>,
) -> Option<Result<ParamShape, Error>> {
    let Type::Path(tp) = ty else { return None };
    let seg = tp.path.segments.last()?;
    if user_types.contains(&seg.ident.to_string()) {
        return None;
    }
    let kind = IterKind::recognize(&tp.path)?;
    let args = &seg.arguments;
    let (elem, val_elem) = if kind.is_map() {
        let (k, v) = first_two_type_args(args)?;
        (k, Some(v))
    } else {
        (first_type_arg(args)?, None)
    };
    let val_elem = val_elem.map(|v| classify_param_elem(v, user_types)).transpose();
    Some(classify_param_elem(elem, user_types).and_then(|elem| {
        Ok(ParamShape::IterState {
            kind,
            elem,
            val_elem: val_elem?,
            by_mut,
        })
    }))
}

/// A std/vstd container recognized by its last path segment, with its type arguments.
pub enum Container<'a> {
    Vec(&'a Type),
    VecDeque(&'a Type),
    Option(&'a Type),
    Result(&'a Type, &'a Type),
    HashMap(&'a Type, &'a Type),
    HashSet(&'a Type),
    BTreeMap(&'a Type, &'a Type),
    BTreeSet(&'a Type),
    Multiset(&'a Type),
}

impl<'a> Container<'a> {
    /// `None` for non-containers; an error when a container lacks its type arguments.
    pub fn recognize(ty: &Type, seg: &'a verus_syn::PathSegment) -> Result<Option<Self>, Error> {
        let name = seg.ident.to_string();
        let one = |make: fn(&'a Type) -> Self| {
            first_type_arg(&seg.arguments).map(make).ok_or_else(|| {
                Error::new_spanned(ty, format!("verus_spec_check: expected {name}<T> with a type argument"))
            })
        };
        let two = |make: fn(&'a Type, &'a Type) -> Self| {
            first_two_type_args(&seg.arguments)
                .map(|(a, b)| make(a, b))
                .ok_or_else(|| {
                    Error::new_spanned(
                        ty,
                        format!("verus_spec_check: expected {name}<_, _> with two type arguments"),
                    )
                })
        };
        Ok(Some(match name.as_str() {
            "Vec" => one(Container::Vec)?,
            "VecDeque" => one(Container::VecDeque)?,
            "Option" => one(Container::Option)?,
            "Result" => two(Container::Result)?,
            "HashMap" => two(Container::HashMap)?,
            "HashSet" => one(Container::HashSet)?,
            "BTreeMap" => two(Container::BTreeMap)?,
            "BTreeSet" => one(Container::BTreeSet)?,
            "Multiset" => one(Container::Multiset)?,
            _ => return Ok(None),
        }))
    }
}

fn is_ordering(ty: &Type) -> bool {
    matches!(ty, Type::Path(tp) if tp.path.segments.last().is_some_and(|s| s.ident == "Ordering"))
}

pub fn first_type_arg(args: &PathArguments) -> Option<&Type> {
    if let PathArguments::AngleBracketed(ab) = args {
        for a in &ab.args {
            if let GenericArgument::Type(t) = a {
                return Some(t);
            }
        }
    }
    None
}

pub fn first_two_type_args(args: &PathArguments) -> Option<(&Type, &Type)> {
    if let PathArguments::AngleBracketed(ab) = args {
        let mut tys = ab.args.iter().filter_map(|a| match a {
            GenericArgument::Type(t) => Some(t),
            _ => None,
        });
        let a = tys.next()?;
        let b = tys.next()?;
        return Some((a, b));
    }
    None
}

pub fn is_primitive_like(name: &str) -> bool {
    matches!(
        name,
        "bool"
            | "char"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "f32"
            | "f64"
            | "String"
            // Spec integers, lowered to runtime u64/i128 in contracts.
            | "nat"
            | "int"
            // Spec-only, never sampled as a parameter.
            | "real"
    )
}

#[derive(Clone, Debug)]
pub enum ReturnShape {
    Unit,
    Primitive,
    OwnedVec(ParamElem),
    OwnedVecDeque(ParamElem),
    OwnedArray(ParamElem),
    OwnedOption(ParamElem),
    OwnedResult(ParamElem, ParamElem),
    OwnedHashMap,
    OwnedHashSet,
    OwnedBTreeMap,
    OwnedBTreeSet,
    OwnedMultiset,
    /// Opaque `VcheckConcretize` return; `view(ret)` lowers to `ret.vcheck_realize()`.
    OpaqueConcretize(Ident),
    OwnedUserType(Ident),
    RefPrimitive(Type),
    RefSlice(ParamElem),
    /// `&mut [T]`, snapshotted into a `Vec<T>` right after the call so the borrow ends early.
    MutRefSlice(ParamElem),
    RefArray(ParamElem),
    MutRefArray(ParamElem),
    RefUserType(Ident),
    RefStr,
    OwnedString,
    /// `Ordering` under any path prefix, compared via `PartialEq`.
    OwnedOrdering,
    /// `Option<Ordering>` (`partial_cmp`), compared directly, never sampled.
    OwnedOptionOrdering,
    /// 2-tuple return; larger arities are rejected.
    Tuple2(Box<ReturnShape>, Box<ReturnShape>),
    /// Std collection iterator, drained into a `Vec` right after the call to resolve `remaining()`.
    Iter,
}

pub fn classify_return(
    ret: &ReturnType,
    user_types: &HashSet<String>,
    self_ty_for_method: Option<&Ident>,
) -> Result<ReturnShape, Error> {
    let ty = match ret {
        ReturnType::Default => return Ok(ReturnShape::Unit),
        ReturnType::Type(_, _, _, ty) => ty,
    };
    // Substitute `Self` so `fn make() -> Self` classifies as the user type.
    let mut owner;
    let ty_ref: &Type = if let Some(self_ty) = self_ty_for_method {
        owner = (**ty).clone();
        replace_self_ty(&mut owner, self_ty);
        &owner
    } else {
        ty.as_ref()
    };
    // Peel hygiene wrappers so macro-expanded `$uN` returns classify.
    let ty_ref: &Type = match ty_ref {
        Type::Group(g) => g.elem.as_ref(),
        Type::Paren(p) => p.elem.as_ref(),
        _ => ty_ref,
    };
    match ty_ref {
        Type::Array(arr) => {
            let elem = classify_param_elem(&arr.elem, user_types)?;
            return Ok(ReturnShape::OwnedArray(elem));
        }
        Type::Reference(type_ref) => {
            if let Type::Slice(slice) = type_ref.elem.as_ref() {
                let elem = classify_param_elem(&slice.elem, user_types)?;
                return Ok(if type_ref.mutability.is_some() {
                    ReturnShape::MutRefSlice(elem)
                } else {
                    ReturnShape::RefSlice(elem)
                });
            }
            if let Type::Array(arr) = type_ref.elem.as_ref() {
                let elem = classify_param_elem(&arr.elem, user_types)?;
                return Ok(if type_ref.mutability.is_some() {
                    ReturnShape::MutRefArray(elem)
                } else {
                    ReturnShape::RefArray(elem)
                });
            }
            if let Type::Path(tp) = type_ref.elem.as_ref() {
                if tp.qself.is_none() && tp.path.segments.len() == 1 {
                    let seg = &tp.path.segments[0];
                    let name = seg.ident.to_string();
                    if name == "str" && matches!(seg.arguments, PathArguments::None) {
                        return Ok(ReturnShape::RefStr);
                    }
                }
            }
            if let Type::Path(tp) = type_ref.elem.as_ref() {
                if tp.qself.is_none() && tp.path.segments.len() == 1 {
                    let seg = &tp.path.segments[0];
                    let name = seg.ident.to_string();
                    if user_types.contains(&name) && matches!(seg.arguments, PathArguments::None) {
                        return Ok(ReturnShape::RefUserType(seg.ident.clone()));
                    }
                    if is_primitive_like(&name) {
                        return Ok(ReturnShape::RefPrimitive((*type_ref.elem).clone()));
                    }
                    if name.chars().next().is_some_and(|c| c.is_uppercase()) {
                        return Ok(ReturnShape::RefUserType(seg.ident.clone()));
                    }
                }
            }
            Err(Error::new_spanned(
                ty,
                "verus_spec_check: unsupported reference return type. Supported: \
`&T` for primitives, `&[T]`, and `&UserType`.",
            ))
        }
        Type::Path(tp) if tp.qself.is_none() && !tp.path.segments.is_empty() => {
            // Last segment, so qualified `alloc::vec::Vec<T>` etc. also match.
            let seg = tp.path.segments.last().unwrap();
            let name = seg.ident.to_string();
            // Multi-segment paths would need resolution to be user types.
            let is_single_seg = tp.path.segments.len() == 1;
            if IterKind::recognize(&tp.path).is_some() && !user_types.contains(&name) {
                return Ok(ReturnShape::Iter);
            }
            if let Some(container) = Container::recognize(ty, seg)? {
                let elem = |t: &Type| classify_param_elem(t, user_types);
                return Ok(match container {
                    Container::Vec(t) => ReturnShape::OwnedVec(elem(t)?),
                    Container::VecDeque(t) => ReturnShape::OwnedVecDeque(elem(t)?),
                    // `Ordering` is not a `ParamElem` but needs no deep-view as a return.
                    Container::Option(t) if is_ordering(t) => ReturnShape::OwnedOptionOrdering,
                    Container::Option(t) => ReturnShape::OwnedOption(elem(t)?),
                    // `Err` payload is never generated or compared, so classify it leniently.
                    Container::Result(t, e) => {
                        ReturnShape::OwnedResult(elem(t)?, classify_return_result_err_elem(e, user_types))
                    }
                    Container::HashMap(..) => ReturnShape::OwnedHashMap,
                    Container::HashSet(_) => ReturnShape::OwnedHashSet,
                    Container::BTreeMap(..) => ReturnShape::OwnedBTreeMap,
                    Container::BTreeSet(_) => ReturnShape::OwnedBTreeSet,
                    Container::Multiset(_) => ReturnShape::OwnedMultiset,
                });
            }
            match name.as_str() {
                "String" => Ok(ReturnShape::OwnedString),
                // Any path prefix, since the canonical form varies across vstd specs.
                "Ordering" => Ok(ReturnShape::OwnedOrdering),
                _ => {
                    if is_single_seg && is_concretize_type(&name) {
                        Ok(ReturnShape::OpaqueConcretize(seg.ident.clone()))
                    } else if is_single_seg && user_types.contains(&name) {
                        Ok(ReturnShape::OwnedUserType(seg.ident.clone()))
                    } else if is_single_seg && is_primitive_like(&name) {
                        Ok(ReturnShape::Primitive)
                    } else if is_single_seg && name.chars().next().is_some_and(|c| c.is_uppercase())
                    {
                        Ok(ReturnShape::OwnedUserType(seg.ident.clone()))
                    } else {
                        Err(Error::new_spanned(
                            ty,
                            format!(
                                "verus_spec_check: unsupported return type `{}`. Supported: \
primitives, `Vec<E>`, `Option<E>`, `HashMap<K, V>`, `HashSet<E>`, `Multiset<E>`, \
and user-defined types (including `Self` inside an impl).",
                                name
                            ),
                        ))
                    }
                }
            }
        }
        Type::Tuple(tt) if tt.elems.is_empty() => Ok(ReturnShape::Unit),
        Type::Tuple(tt) if tt.elems.len() == 2 => {
            // Each element is classified as its own return type.
            let mut iter = tt.elems.iter();
            let a = iter.next().unwrap();
            let b = iter.next().unwrap();
            let synth_a = ReturnType::Type(
                verus_syn::Token![->](proc_macro2::Span::call_site()),
                None,
                None,
                Box::new(a.clone()),
            );
            let synth_b = ReturnType::Type(
                verus_syn::Token![->](proc_macro2::Span::call_site()),
                None,
                None,
                Box::new(b.clone()),
            );
            let sa = classify_return(&synth_a, user_types, self_ty_for_method)?;
            let sb = classify_return(&synth_b, user_types, self_ty_for_method)?;
            Ok(ReturnShape::Tuple2(Box::new(sa), Box::new(sb)))
        }
        Type::Tuple(_) => Err(Error::new_spanned(
            ty,
            "verus_spec_check: tuple returns of arity > 2 are not yet supported. \
             Restructure the spec to return a 2-tuple or a struct.",
        )),
        _ => Err(Error::new_spanned(
            ty,
            "verus_spec_check: unsupported return type. Supported: primitives, `Vec<E>`, \
`Option<E>`, `HashMap<K, V>`, `HashSet<E>`, `Multiset<E>`, and user-defined types \
(including `Self` inside an impl).",
        )),
    }
}

/// Replace every `Self` type path with the concrete impl type.
pub fn replace_self_ty(ty: &mut Type, self_ty: &Ident) {
    use verus_syn::visit_mut::{self, VisitMut};
    struct R<'a> {
        self_ty: &'a Ident,
    }
    impl<'a> VisitMut for R<'a> {
        fn visit_type_path_mut(&mut self, tp: &mut verus_syn::TypePath) {
            if tp.qself.is_none() && !tp.path.segments.is_empty() {
                if tp.path.segments[0].ident == "Self" {
                    let span = tp.path.segments[0].ident.span();
                    tp.path.segments[0].ident = Ident::new(&self.self_ty.to_string(), span);
                }
            }
            visit_mut::visit_type_path_mut(self, tp);
        }
    }
    let mut r = R { self_ty };
    r.visit_type_mut(ty);
}

#[cfg(test)]
mod real_acceptance_tests {
    //! `real` classifies at spec use sites but is never sampled as a parameter.

    use super::is_primitive_like;

    #[test]
    fn real_is_primitive_like_alongside_int_and_nat() {
        assert!(is_primitive_like("real"));
        assert!(is_primitive_like("int"));
        assert!(is_primitive_like("nat"));
    }

    #[test]
    fn non_spec_types_are_not_primitive_like() {
        assert!(!is_primitive_like("Foo"));
        assert!(!is_primitive_like("Seq"));
    }
}
