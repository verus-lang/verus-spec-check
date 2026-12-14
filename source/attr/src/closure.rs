use super::*;

/// Two disagreeing instantiations of one sibling item.
#[derive(Debug)]
pub struct InstantiationConflict {
    pub item_idx: usize,
    pub item_name: String,
    pub first: Subst,
    pub second: Subst,
}

pub struct ClosureResult {
    pub chosen: HashMap<usize, Subst>,
    pub conflicts: Vec<InstantiationConflict>,
}

/// Missing positional args inherit the caller's binding by name (no turbofish needed).
pub fn subst_from_args(params: &[Ident], args: &[Type], caller_subst: &Subst) -> Subst {
    let mut map = HashMap::new();
    for (i, p) in params.iter().enumerate() {
        let key = p.to_string();
        if let Some(a) = args.get(i) {
            let mut resolved = a.clone();
            substitute_type(&mut resolved, caller_subst);
            map.insert(key, resolved);
        } else if let Some(t) = caller_subst.map.get(&key) {
            map.insert(key, t.clone());
        }
    }
    // Const generics have no positional binding yet, so inherit the caller's.
    let consts = caller_subst.consts.clone();
    Subst { map, consts }
}

/// Like `compute_closure` but tracks per-item substs so generic items monomorphize.
pub fn compute_closure_with_substs(
    seeds: Vec<(String, Vec<Type>, Subst)>,
    externally_provided: &HashSet<String>,
    items: &[Item],
    index: &SiblingIndex,
) -> ClosureResult {
    let mut chosen: HashMap<usize, Subst> = HashMap::new();
    let mut conflicts: Vec<InstantiationConflict> = Vec::new();
    let mut chosen_types: HashSet<String> = HashSet::new();
    let mut worklist: Vec<(String, Vec<Type>, Subst)> = seeds;
    let mut seen: HashSet<(String, String)> = HashSet::new();

    while let Some((name, args, caller)) = worklist.pop() {
        // Resource-native names go through the linear-resource path, never folded.
        if is_resource_native_ident(&name) {
            continue;
        }
        // exec_spec lowers routed carriers (Seq/Set/Map/Multiset) itself; never fold them.
        if is_routed_spec_carrier(&name) {
            continue;
        }
        let resolved_args: Vec<Type> = args
            .iter()
            .map(|t| resolve_type_under(t, &caller))
            .collect();
        let key = (name.clone(), {
            let s = Subst {
                map: caller.map.clone(),
                consts: caller.consts.clone(),
            };
            s.render()
        });
        if !seen.insert(key) {
            continue;
        }

        // An `external_vcheck_provide!` stub overrides sibling folding.
        if externally_provided.contains(&name) {
            continue;
        }

        if let Some(&def_idx) = index.type_defs.get(&name) {
            let params = index
                .type_params_by_idx
                .get(&def_idx)
                .cloned()
                .unwrap_or_default();
            let new_subst = subst_from_args(&params, &resolved_args, &caller);
            record_subst(
                def_idx,
                &name,
                new_subst.clone(),
                &mut chosen,
                &mut conflicts,
            );
            chosen_types.insert(name.clone());
            let mut refs = Vec::<(String, Vec<Type>)>::new();
            collect_type_field_typed_refs(&items[def_idx], &mut refs);
            for (n, a) in refs {
                worklist.push((n, a, new_subst.clone()));
            }
            if let Some(impl_idxs) = index.type_impls.get(&name) {
                for &ix in impl_idxs {
                    let impl_params = index
                        .type_params_by_idx
                        .get(&ix)
                        .cloned()
                        .unwrap_or_default();
                    let impl_subst = derive_impl_subst(&impl_params, &items[ix], &new_subst);
                    record_subst(
                        ix,
                        &format!("{} impl block", name),
                        impl_subst.clone(),
                        &mut chosen,
                        &mut conflicts,
                    );
                    let mut impl_refs = Vec::<(String, Vec<Type>)>::new();
                    collect_impl_spec_typed_refs(&items[ix], &mut impl_refs);
                    for (n, a) in impl_refs {
                        worklist.push((n, a, impl_subst.clone()));
                    }
                }
            }
        }

        if let Some(&fn_idx) = index.free_fns.get(&name) {
            let params = index
                .type_params_by_idx
                .get(&fn_idx)
                .cloned()
                .unwrap_or_default();
            let new_subst = subst_from_args(&params, &resolved_args, &caller);
            record_subst(
                fn_idx,
                &name,
                new_subst.clone(),
                &mut chosen,
                &mut conflicts,
            );
            let mut refs = Vec::<(String, Vec<Type>)>::new();
            collect_fn_spec_typed_refs(&items[fn_idx], &mut refs);
            for (n, a) in refs {
                worklist.push((n, a, new_subst.clone()));
            }
        }

        if let Some(owners) = index.method_owners.get(&name) {
            for owner in owners {
                // Method sites have no type args, so propagate the caller's subst.
                worklist.push((owner.clone(), Vec::new(), caller.clone()));
            }
        }
    }

    ClosureResult { chosen, conflicts }
}

pub fn record_subst(
    idx: usize,
    name: &str,
    new_subst: Subst,
    chosen: &mut HashMap<usize, Subst>,
    conflicts: &mut Vec<InstantiationConflict>,
) {
    match chosen.get(&idx) {
        Some(old) if old.agrees_with(&new_subst) => {}
        Some(old) => {
            conflicts.push(InstantiationConflict {
                item_idx: idx,
                item_name: name.to_string(),
                first: old.clone(),
                second: new_subst,
            });
        }
        None => {
            chosen.insert(idx, new_subst);
        }
    }
}

/// Matches impl Self type-args positionally; falls back to name-based pass-through.
pub fn derive_impl_subst(impl_params: &[Ident], impl_item: &Item, type_subst: &Subst) -> Subst {
    let Item::Impl(im) = impl_item else {
        return type_subst.clone();
    };
    if let Type::Path(tp) = im.self_ty.as_ref() {
        if tp.qself.is_none() && tp.path.segments.len() == 1 {
            let seg = &tp.path.segments[0];
            if let PathArguments::AngleBracketed(ab) = &seg.arguments {
                let args: Vec<&GenericArgument> = ab.args.iter().collect();
                let mut map = HashMap::new();
                let type_keys: Vec<String> = {
                    let mut k: Vec<String> = type_subst.map.keys().cloned().collect();
                    k.sort();
                    k
                };
                let mut concrete_for_pos: Vec<Option<Type>> = Vec::new();
                for arg in &args {
                    match arg {
                        GenericArgument::Type(Type::Path(p))
                            if p.qself.is_none()
                                && p.path.segments.len() == 1
                                && matches!(p.path.segments[0].arguments, PathArguments::None) =>
                        {
                            let n = p.path.segments[0].ident.to_string();
                            concrete_for_pos.push(type_subst.map.get(&n).cloned());
                        }
                        _ => concrete_for_pos.push(None),
                    }
                }
                let _ = type_keys;
                for (p, opt) in impl_params.iter().zip(concrete_for_pos) {
                    if let Some(t) = opt {
                        map.insert(p.to_string(), t);
                    }
                }
                return Subst {
                    map,
                    consts: type_subst.consts.clone(),
                };
            }
        }
    }
    let mut map = HashMap::new();
    for p in impl_params {
        if let Some(t) = type_subst.map.get(&p.to_string()) {
            map.insert(p.to_string(), t.clone());
        }
    }
    Subst {
        map,
        consts: type_subst.consts.clone(),
    }
}

/// Transitive closure of sibling items (types, inherent impls, spec fns) reached from the seeds.
pub fn compute_closure(
    seed_idents: HashSet<String>,
    externally_provided: &HashSet<String>,
    items: &[Item],
    index: &SiblingIndex,
) -> HashSet<usize> {
    let mut chosen: HashSet<usize> = HashSet::new();
    let mut chosen_types: HashSet<String> = HashSet::new();
    let mut worklist: Vec<String> = seed_idents.into_iter().collect();
    let mut seen_idents: HashSet<String> = HashSet::new();

    while let Some(name) = worklist.pop() {
        if !seen_idents.insert(name.clone()) {
            continue;
        }

        // Resource-native names go through the linear-resource path, never folded.
        if is_resource_native_ident(&name) {
            continue;
        }
        if is_routed_spec_carrier(&name) {
            continue;
        }

        // A provide stub short-circuits so a spec fn depending on cross-module fns can still be reached.
        if externally_provided.contains(&name) {
            continue;
        }

        if let Some(&def_idx) = index.type_defs.get(&name) {
            if chosen.insert(def_idx) {
                let mut refs = HashSet::new();
                collect_type_field_idents(&items[def_idx], &mut refs);
                worklist.extend(refs);
            }
            chosen_types.insert(name.clone());
            if let Some(impl_idxs) = index.type_impls.get(&name) {
                for &ix in impl_idxs {
                    if chosen.insert(ix) {
                        let mut refs = HashSet::new();
                        collect_impl_spec_idents(&items[ix], &mut refs);
                        worklist.extend(refs);
                    }
                }
            }
        }

        if let Some(&fn_idx) = index.free_fns.get(&name) {
            if chosen.insert(fn_idx) {
                let mut refs = HashSet::new();
                collect_fn_spec_idents(&items[fn_idx], &mut refs);
                worklist.extend(refs);
            }
        }

        if let Some(owners) = index.method_owners.get(&name) {
            for owner in owners {
                if !seen_idents.contains(owner) {
                    worklist.push(owner.clone());
                }
            }
        }
    }

    chosen
}
