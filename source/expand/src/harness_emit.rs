use super::*;

pub struct HarnessOutput {
    pub harness_tokens: TokenStream2,
    pub synthetic_spec_fns: Vec<TokenStream2>,
    /// Ensures with unlowerable antecedents; coverage reports them as indeterminate.
    pub unlowerable_ensures: Vec<(usize, &'static str)>,
}

#[derive(Clone, Debug)]
enum EnsuresEngagement {
    Always,
    /// Lowered antecedent, evaluated after the call.
    Predicate(TokenStream2),
    Unlowerable { reason: &'static str },
}

const INLINE_QUANTIFIER_ENGAGEMENT_REASON: &str =
    "inline quantified antecedent has no runtime engagement lowering";

fn mutable_return_snapshot_let(shape: &ReturnShape, binding: &Ident) -> TokenStream2 {
    match shape {
        ReturnShape::MutRefSlice(_) | ReturnShape::MutRefArray(_) => quote! {
            let #binding = #binding.to_vec();
        },
        ReturnShape::Tuple2(left, right)
            if matches!(
                left.as_ref(),
                ReturnShape::MutRefSlice(_) | ReturnShape::MutRefArray(_)
            ) && matches!(
                right.as_ref(),
                ReturnShape::MutRefSlice(_) | ReturnShape::MutRefArray(_)
            ) =>
        {
            quote! {
                let (__vcheck_return_left, __vcheck_return_right) = #binding;
                let #binding = (
                    __vcheck_return_left.to_vec(),
                    __vcheck_return_right.to_vec(),
                );
            }
        }
        _ => TokenStream2::new(),
    }
}

#[derive(Clone, Debug)]
struct StrengtheningProbe {
    suggestion: String,
    check: TokenStream2,
}

fn return_contains_mutable_slice(shape: &ReturnShape) -> bool {
    match shape {
        ReturnShape::MutRefSlice(_) | ReturnShape::MutRefArray(_) => true,
        ReturnShape::Tuple2(left, right) => {
            return_contains_mutable_slice(left) || return_contains_mutable_slice(right)
        }
        _ => false,
    }
}

fn return_is_mutable_slice_pair(shape: &ReturnShape) -> bool {
    matches!(
        shape,
        ReturnShape::Tuple2(left, right)
            if matches!(
                left.as_ref(),
                ReturnShape::MutRefSlice(_) | ReturnShape::MutRefArray(_)
            ) && matches!(
                right.as_ref(),
                ReturnShape::MutRefSlice(_) | ReturnShape::MutRefArray(_)
            )
    )
}

fn normalized_clause_text(expr: &Expr) -> String {
    quote!(#expr)
        .to_string()
        .chars()
        .filter(|ch| !ch.is_whitespace())
        .collect()
}

fn build_strengthening_probes(
    param_idents: &[Ident],
    param_shapes: &[ParamShape],
    return_shape: &ReturnShape,
    result_binding: &Ident,
    ensures: &[Expr],
) -> Vec<StrengtheningProbe> {
    if !return_contains_mutable_slice(return_shape) {
        return Vec::new();
    }
    let source: Vec<String> = ensures.iter().map(normalized_clause_text).collect();
    let mut probes = Vec::new();
    let mutable_sequences: Vec<&Ident> = param_idents
        .iter()
        .zip(param_shapes)
        .filter_map(|(ident, shape)| match shape {
            ParamShape::MutRef(inner)
                if matches!(
                    inner.as_ref(),
                    ParamShape::OwnedVec(_) | ParamShape::Slice(_)
                ) =>
            {
                Some(ident)
            }
            _ => None,
        })
        .collect();

    for ident in &mutable_sequences {
        let compact_direct = format!("final({ident}).len()==old({ident}).len()");
        let compact_view = format!("final({ident})@==old({ident})@");
        if source
            .iter()
            .any(|clause| clause.contains(&compact_direct) || clause.contains(&compact_view))
        {
            continue;
        }
        let pre = format_ident!("__vcheck_pre_{}", ident);
        probes.push(StrengtheningProbe {
            suggestion: format!("final({ident}).len() == old({ident}).len()"),
            check: quote! { #ident.len() == #pre.len() },
        });
    }

    if return_is_mutable_slice_pair(return_shape) {
        if let Some(mid) = param_idents
            .iter()
            .zip(param_shapes)
            .find_map(|(ident, shape)| match shape {
                ParamShape::Primitive(ty)
                    if ident == "mid" && quote!(#ty).to_string() == "usize" =>
                {
                    Some(ident)
                }
                _ => None,
            })
        {
            let claimed = source.iter().any(|clause| {
                clause.contains(&format!("final({result_binding}.0)"))
                    && clause.contains(".len()")
                    && clause.contains(&mid.to_string())
            });
            if !claimed {
                probes.push(StrengtheningProbe {
                    suggestion: format!("final({result_binding}.0).len() == {mid}"),
                    check: quote! { #result_binding.0.len() == #mid },
                });
            }
        }
        for ident in mutable_sequences {
            let pre = format_ident!("__vcheck_pre_{}", ident);
            let claimed = source.iter().any(|clause| {
                clause.contains(&format!("final({result_binding}.0)"))
                    && clause.contains(&format!("final({result_binding}.1)"))
                    && clause.contains(&format!("old({ident})"))
                    && clause.contains(".len()")
            });
            if !claimed {
                probes.push(StrengtheningProbe {
                    suggestion: format!(
                        "final({result_binding}.0).len() + final({result_binding}.1).len() == old({ident}).len()"
                    ),
                    check: quote! {
                        #result_binding.0.len() + #result_binding.1.len() == #pre.len()
                    },
                });
            }
        }
    }
    probes
}

pub fn ghost_wrapper_name(ty: &Type) -> Option<&'static str> {
    let tp = match ty {
        Type::Path(tp) if tp.qself.is_none() => tp,
        Type::Reference(r) => return ghost_wrapper_name(&r.elem),
        _ => return None,
    };
    if tp.path.segments.is_empty() {
        return None;
    }
    let seg = tp.path.segments.last().unwrap();
    match seg.ident.to_string().as_str() {
        "Tracked" => Some("Tracked"),
        "Ghost" => Some("Ghost"),
        "Proof" => Some("Proof"),
        _ => None,
    }
}

pub fn element_strategy_for_shape(shape: &ParamShape) -> Option<TokenStream2> {
    let elem_ty = sequence_elem(shape)?.harness_type();
    Some(quote! { <#elem_ty as ::verus_spec_check::VcheckStrategy>::vcheck_strategy() })
}

/// Bolero analogue of [`element_strategy_for_shape`]; also returns the element type.
pub fn element_gen_for_shape(shape: &ParamShape) -> Option<(TokenStream2, TokenStream2)> {
    let elem_ty = sequence_elem(shape)?.harness_type();
    let gen = quote! { <#elem_ty as ::verus_spec_check::VcheckGen>::vcheck_gen() };
    Some((elem_ty, gen))
}

/// Element of a Vec, slice, or array param (through `&mut`).
fn sequence_elem(shape: &ParamShape) -> Option<&ParamElem> {
    // `VecDeque` excluded: it would get a mismatched `Vec` builder; deques use the top-level generator.
    match shape {
        ParamShape::OwnedVec(e) | ParamShape::Slice(e) => Some(e),
        ParamShape::OwnedArray(e, _) | ParamShape::RefArray(e, _) => Some(e),
        ParamShape::MutRef(inner) => sequence_elem(inner),
        _ => None,
    }
}

/// Lengths fixed by `p@.len() == N` requires, to pre-size strategies so `prop_assume!` rarely rejects.
pub fn scan_fixed_length_constraints(sig: &verus_syn::Signature) -> HashMap<String, usize> {
    use verus_syn::{BinOp, ExprBinary, ExprLit, Lit};
    let mut out: HashMap<String, usize> = HashMap::new();
    let Some(req) = &sig.spec.requires else {
        return out;
    };

    // Bare ident only, conservative.
    fn extract_param_len(expr: &Expr) -> Option<String> {
        let Expr::MethodCall(mc) = expr else {
            return None;
        };
        if mc.method != "len" || !mc.args.is_empty() {
            return None;
        }
        match mc.receiver.as_ref() {
            Expr::View(v) => ident_of_expr(&v.expr),
            Expr::MethodCall(inner) if inner.method == "deep_view" && inner.args.is_empty() => {
                ident_of_expr(&inner.receiver)
            }
            _ => None,
        }
    }

    fn extract_usize_lit(expr: &Expr) -> Option<usize> {
        if let Expr::Lit(ExprLit {
            lit: Lit::Int(li), ..
        }) = expr
        {
            li.base10_parse::<usize>().ok()
        } else {
            None
        }
    }

    fn walk(e: &Expr, out: &mut HashMap<String, usize>) {
        match e {
            Expr::Binary(ExprBinary {
                op: BinOp::Eq(_),
                left,
                right,
                ..
            }) => {
                if let (Some(name), Some(n)) = (extract_param_len(left), extract_usize_lit(right)) {
                    out.entry(name).or_insert(n);
                }
                if let (Some(name), Some(n)) = (extract_param_len(right), extract_usize_lit(left)) {
                    out.entry(name).or_insert(n);
                }
            }
            Expr::Binary(ExprBinary {
                op: BinOp::And(_),
                left,
                right,
                ..
            }) => {
                walk(left, out);
                walk(right, out);
            }
            Expr::BigAnd(b) => {
                for inner in &b.exprs {
                    walk(&inner.expr, out);
                }
            }
            Expr::Paren(p) => walk(&p.expr, out),
            _ => {}
        }
    }

    for e in req.exprs.exprs.iter() {
        walk(e, &mut out);
    }
    out
}

/// Index params bounded by a collection length; sampled up to the collection max to cut rejects.
pub fn scan_index_bound_constraints(sig: &verus_syn::Signature) -> HashMap<String, usize> {
    use verus_syn::{BinOp, ExprBinary};
    let mut out: HashMap<String, usize> = HashMap::new();
    let Some(req) = &sig.spec.requires else {
        return out;
    };
    const DEFAULT_MAX: usize = 16;

    fn extract_param_name(expr: &Expr) -> Option<String> {
        ident_of_expr(expr)
    }

    fn extract_usize_literal(expr: &Expr) -> Option<usize> {
        if let Expr::Lit(verus_syn::ExprLit {
            lit: verus_syn::Lit::Int(li),
            ..
        }) = expr
        {
            return li.base10_parse::<usize>().ok();
        }
        None
    }

    fn is_collection_len(expr: &Expr) -> bool {
        if let Expr::MethodCall(mc) = expr {
            if mc.method == "len" && mc.args.is_empty() {
                let receiver = mc.receiver.as_ref();
                if matches!(receiver, Expr::View(_)) {
                    return true;
                }
                if let Expr::MethodCall(inner) = receiver {
                    if (inner.method == "deep_view" || inner.method == "view")
                        && inner.args.is_empty()
                    {
                        return true;
                    }
                }
                if ident_of_expr(receiver).is_some() {
                    return true;
                }
            }
        }
        false
    }

    fn walk(e: &Expr, out: &mut HashMap<String, usize>) {
        match e {
            Expr::Binary(ExprBinary {
                op, left, right, ..
            }) => {
                let bound = match op {
                    BinOp::Lt(_) | BinOp::Le(_) => Some(DEFAULT_MAX),
                    _ => None,
                };
                if let Some(b) = bound {
                    if let Some(name) = extract_param_name(left) {
                        if is_collection_len(right) {
                            out.entry(name.clone()).or_insert(b);
                        }
                        // Cap at the literal so prop_assume! doesn't reject.
                        if let Some(lit) = extract_usize_literal(right) {
                            let cap = match op {
                                BinOp::Lt(_) => lit.saturating_sub(1),
                                _ => lit,
                            };
                            out.entry(name).or_insert(cap);
                        }
                    }
                    // `0 <= i < s.len()` parses as `(0 <= i) < s.len()`.
                    if let Some(rightmost) = rightmost_chain_param(left) {
                        if is_collection_len(right) {
                            out.entry(rightmost.clone()).or_insert(b);
                        }
                        if let Some(lit) = extract_usize_literal(right) {
                            let cap = match op {
                                BinOp::Lt(_) => lit.saturating_sub(1),
                                _ => lit,
                            };
                            out.entry(rightmost).or_insert(cap);
                        }
                    }
                    walk(left, out);
                }
                if matches!(op, BinOp::And(_)) {
                    walk(left, out);
                    walk(right, out);
                }
            }
            Expr::BigAnd(b) => {
                for inner in &b.exprs {
                    walk(&inner.expr, out);
                }
            }
            Expr::Paren(p) => walk(&p.expr, out),
            _ => {}
        }
    }

    fn rightmost_chain_param(e: &Expr) -> Option<String> {
        match e {
            Expr::Binary(b) => {
                if matches!(
                    b.op,
                    BinOp::Lt(_) | BinOp::Le(_) | BinOp::Gt(_) | BinOp::Ge(_)
                ) {
                    extract_param_name(&b.right)
                } else {
                    None
                }
            }
            Expr::Paren(p) => rightmost_chain_param(&p.expr),
            _ => None,
        }
    }

    /// Gives `i` the bound of `j` for `i <= j`, to a fixed point.
    fn walk_transitive(e: &Expr, out: &mut HashMap<String, usize>) {
        fn walk_once(e: &Expr, out: &mut HashMap<String, usize>) -> bool {
            let mut changed = false;
            match e {
                Expr::Binary(ExprBinary {
                    op, left, right, ..
                }) => {
                    if matches!(op, BinOp::Lt(_) | BinOp::Le(_)) {
                        if let (Some(li), Some(ri)) =
                            (extract_param_name(left), extract_param_name(right))
                        {
                            if let Some(&b) = out.get(&ri) {
                                if !out.contains_key(&li) {
                                    out.insert(li, b);
                                    changed = true;
                                }
                            }
                        }
                        if let Some(inner_rightmost) = rightmost_chain_param(left) {
                            if let Some(ri) = extract_param_name(right) {
                                if let Some(&b) = out.get(&ri) {
                                    if !out.contains_key(&inner_rightmost) {
                                        out.insert(inner_rightmost, b);
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                    if matches!(op, BinOp::And(_)) {
                        changed |= walk_once(left, out);
                        changed |= walk_once(right, out);
                    }
                    if matches!(op, BinOp::Lt(_) | BinOp::Le(_)) {
                        changed |= walk_once(left, out);
                    }
                }
                Expr::BigAnd(b) => {
                    for inner in &b.exprs {
                        changed |= walk_once(&inner.expr, out);
                    }
                }
                Expr::Paren(p) => {
                    changed |= walk_once(&p.expr, out);
                }
                _ => {}
            }
            changed
        }
        loop {
            if !walk_once(e, out) {
                break;
            }
        }
    }

    for e in req.exprs.exprs.iter() {
        walk(e, &mut out);
    }
    for e in req.exprs.exprs.iter() {
        walk_transitive(e, &mut out);
    }
    out
}

#[derive(Clone, Debug)]
pub enum HarnessFlavor {
    Regular,
    /// `#[vcheck_cov_mutate]` runner returning `Killed`/`Survived`.
    MutantRunner {
        runner_name: Ident,
        /// Always a free fn, with a `self_value` param for methods.
        mutant_call_fn: Ident,
    },
    /// `#[vcheck_cov_fuzz]` runner: fuzzes the instrumented twin and records ensures engagement without asserting ensures.
    CovFuzzRunner {
        runner_name: Ident,
        /// Free fn; methods take a `self_value` param.
        twin_call_fn: Ident,
        hits_static: Ident,
        /// Arm i set when a spec-engaged execution reached it.
        covered_static: Ident,
        /// Arm i set when reached with no known engagement but an unlowerable antecedent.
        indeterminate_static: Ident,
        /// Per-execution scratch, merged into `covered_static` when engaged.
        scratch_static: Ident,
    },
    /// External (`assume_specification`) cov-fuzz target: outer-process recorder of engaged genomes plus an instrumented replay test.
    CovExtRecorder {
        recorder_name: Ident,
        replay_test_name: Ident,
        target_id: TokenStream2,
        /// Strips nonselected target calls from rescue side binaries before codegen.
        compile_selector: String,
    },
    /// `#[vcheck] assert(P)` checker: the checker fn's panic is the failure signal, no ensures asserted.
    InlineAssertChecker {
        checker_fn: Ident,
        test_name: Ident,
    },
}

/// Also used by the kani report to match harness names.
pub fn vcheck_harness_name(target: &ContractTarget) -> String {
    match target {
        ContractTarget::Method {
            self_ty, method, ..
        } => {
            format!("vcheck_{}_{}", self_ty, method.sig.ident)
        }
        ContractTarget::FreeFn { item_fn, .. } => format!("vcheck_{}", item_fn.sig.ident),
    }
}

pub fn emit_harness(
    target: &ContractTarget,
    spec_fn_names: &HashSet<String>,
    user_types: &HashSet<String>,
    when_used_as_spec_redirect: &HashMap<String, String>,
    clause_counter: &mut u64,
) -> Result<HarnessOutput, Error> {
    emit_harness_with_flavor(
        target,
        spec_fn_names,
        user_types,
        when_used_as_spec_redirect,
        clause_counter,
        HarnessFlavor::Regular,
    )
}

pub fn emit_harness_with_flavor(
    target: &ContractTarget,
    spec_fn_names: &HashSet<String>,
    user_types: &HashSet<String>,
    when_used_as_spec_redirect: &HashMap<String, String>,
    clause_counter: &mut u64,
    flavor: HarnessFlavor,
) -> Result<HarnessOutput, Error> {
    let (sig, fn_name, is_method, self_ty_for_method): (
        &verus_syn::Signature,
        &Ident,
        bool,
        Option<Ident>,
    ) = match target {
        ContractTarget::FreeFn { item_fn, .. } => (&item_fn.sig, &item_fn.sig.ident, false, None),
        ContractTarget::Method {
            self_ty, method, ..
        } => (&method.sig, &method.sig.ident, true, Some(self_ty.clone())),
    };
    let miri_ignore_attr: TokenStream2 = if target.config().miri_skip {
        quote! { #[cfg_attr(miri, ignore)] }
    } else {
        TokenStream2::new()
    };

    let backend = target.config().backend;

    // kani 0.67 doesn't treat `#[test]` fns as harnesses; inert outside `--cfg kani`.
    let kani_proof_attr: TokenStream2 = if matches!(
        target.config().bolero_mode,
        Some(crate::vcheck_attr::VcheckBoleroMode::Kani)
    ) {
        match target.config().kani.unwind {
            Some(n) => {
                let n = proc_macro2::Literal::u32_unsuffixed(n);
                quote! { #[cfg_attr(kani, kani::proof)] #[cfg_attr(kani, kani::unwind(#n))] }
            }
            None => quote! { #[cfg_attr(kani, kani::proof)] },
        }
    } else {
        TokenStream2::new()
    };
    // `collection_max = N` bounds the lengths of the collections that the generators of a
    // Kani harness produce, so it is set before the harness builds them. Kani checks each
    // harness on its own, so the bound does not leak into other harnesses; outside Kani,
    // where the harnesses share a process, it is not set.
    let kani_preamble: TokenStream2 = match target.config().kani.collection_max {
        Some(n)
            if matches!(
                target.config().bolero_mode,
                Some(crate::vcheck_attr::VcheckBoleroMode::Kani)
            ) =>
        {
            let n = proc_macro2::Literal::usize_unsuffixed(n as usize);
            quote! { #[cfg(kani)] ::verus_spec_check::bolero_gen::__set_collection_max(#n); }
        }
        _ => TokenStream2::new(),
    };

    // Ghost/tracked params have no runtime value; reject with a clear diagnostic.
    for p in &sig.inputs {
        if let FnArgKind::Typed(pat_type) = &p.kind {
            if let Some(wrapper) = ghost_wrapper_name(&pat_type.ty) {
                match tracked_points_to_resource(&pat_type.ty) {
                    Some((_, ResourceMode::Ref | ResourceMode::MutRef)) => continue,
                    Some((_, ResourceMode::Owned)) => {
                        return Err(Error::new_spanned(
                            &pat_type.ty,
                            "verus_spec_check: owned `Tracked<PointsTo<V>>` parameters are not \
supported yet",
                        ));
                    }
                    None => {}
                }
                return Err(Error::new_spanned(
                    &pat_type.ty,
                    format!(
                        "verus_spec_check: this parameter has type `{wrapper}<...>`, which carries \
ghost/permission state that doesn't exist at runtime. Property-based testing requires \
sample-able runtime values, so methods that take `Tracked<...>` / `Ghost<...>` / \
`Proof<...>` parameters can't be harnessed.\n\
\n\
Exception: `Tracked<&PointsTo<V>>` (paired with a `PPtr<V>` parameter) is materialized \
from a sampled memory model.\n\
\n\
If you want to test the runtime-observable behavior, factor it into a wrapper fn that \
takes only ordinary types and add `#[vcheck]` to that wrapper instead.",
                        wrapper = wrapper
                    ),
                ));
            }
        }
    }
    if let ReturnType::Type(_, _, _, ty) = &sig.output {
        if let Some(wrapper) = ghost_wrapper_name(ty) {
            return Err(Error::new_spanned(
                ty,
                format!(
                    "verus_spec_check: this function returns `{wrapper}<...>`, which carries \
ghost/permission state that doesn't exist at runtime. Property-based testing requires \
the return value to be a sample-able runtime value.",
                    wrapper = wrapper
                ),
            ));
        }
    }

    let vcheck_fn_name = format_ident!("{}", vcheck_harness_name(target));

    // Methods bind `self` as a `RefUserType`.
    let mut param_idents = Vec::new();
    let mut param_shapes = Vec::new();
    let mut self_ident: Option<Ident> = None;
    for p in &sig.inputs {
        match &p.kind {
            FnArgKind::Receiver(rcv) => {
                if !is_method {
                    return Err(Error::new_spanned(
                        p,
                        "verus_spec_check: free fns cannot have a `self` receiver",
                    ));
                }
                if rcv.reference.is_none() {
                    return Err(Error::new_spanned(
                        p,
                        "verus_spec_check: only `&self` and `&mut self` are supported (no owned `self`)",
                    ));
                }
                let is_mut = rcv.mutability.is_some();
                let self_ty = self_ty_for_method.as_ref().unwrap();
                // External self types resolve their strategy by trait across files.
                let user_name_str = self_ty.to_string();
                let canonical_user_name =
                    user_name_str.strip_prefix("Exec").unwrap_or(&user_name_str);
                let canonical_user_ident = Ident::new(canonical_user_name, self_ty.span());
                let synth_self = Ident::new("self_value", proc_macro2::Span::call_site());
                param_idents.push(synth_self.clone());
                let receiver_shape = if is_mut {
                    ParamShape::MutRef(Box::new(ParamShape::OwnedUserType(canonical_user_ident)))
                } else {
                    ParamShape::RefUserType(canonical_user_ident)
                };
                param_shapes.push(receiver_shape);
                self_ident = Some(synth_self);
            }
            FnArgKind::Typed(pat_type) => {
                let ident = match pat_to_ident(&pat_type.pat) {
                    Some(id) => id,
                    // Contract ident lives inside `Tracked(perm)`; only resource types reach here.
                    None => match tracked_pat_inner_ident(&pat_type.pat) {
                        Some(id) if tracked_points_to_resource(&pat_type.ty).is_some() => id,
                        _ => {
                            return Err(Error::new_spanned(
                                &pat_type.pat,
                                "verus_spec_check: parameters must be simple `name: Type` patterns \
(or `Tracked(name): Tracked<&PointsTo<V>>` for permission parameters)",
                            ));
                        }
                    },
                };
                let mut owner_ty;
                let ty_for_classify: &Type = if let Some(self_ty) = self_ty_for_method.as_ref() {
                    owner_ty = (*pat_type.ty).clone();
                    replace_self_ty(&mut owner_ty, self_ty);
                    &owner_ty
                } else {
                    pat_type.ty.as_ref()
                };
                let shape = classify_param_type(ty_for_classify, user_types)?;
                param_idents.push(ident);
                param_shapes.push(shape);
            }
        }
    }

    let resource_models = pair_resource_params(&param_idents, &mut param_shapes)?;
    let resource_modes: HashMap<String, ResourceMode> = param_idents
        .iter()
        .zip(param_shapes.iter())
        .filter_map(|(id, shape)| match shape {
            ParamShape::Resource { mode, .. } => Some((id.to_string(), *mode)),
            _ => None,
        })
        .collect();
    let mut resource_post_plan = ResourcePostPlan::default();

    // `old(<id>)` only differs from `<id>` for `&mut` params.
    let mut tables = ClauseTables {
        when_used_as_spec_redirect: when_used_as_spec_redirect.clone(),
        ..ClauseTables::default()
    };
    for (id, shape) in param_idents.iter().zip(param_shapes.iter()) {
        if matches!(shape, ParamShape::PredFn(_)) {
            tables.sampled_pred_idents.insert(id.to_string());
        }
        tables.param_call_form.insert(id.to_string(), shape.call_form_for_deep_view(id));
        if let Some(snap) = shape.pre_call_view_snapshot(id) {
            tables.pre_view_for.insert(id.to_string(), snap);
        }
        let inner: &ParamShape = match shape {
            ParamShape::MutRef(i) => i.as_ref(),
            other => other,
        };
        if let ParamShape::RefUserType(t) | ParamShape::OwnedUserType(t) = inner {
            tables.user_typed_idents.insert(id.to_string(), t.clone());
        }
        // Owned bindings are borrowed where spec fns take `&` (`&String` deref-coerces to `&str`).
        if matches!(
            inner,
            ParamShape::OwnedString
                | ParamShape::RefStr
                | ParamShape::OwnedVec(_)
                | ParamShape::OwnedOption(_)
                | ParamShape::OwnedResult(_, _)
                | ParamShape::OwnedHashMap(_, _)
                | ParamShape::OwnedHashSet(_)
                | ParamShape::OwnedBTreeMap(_, _)
                | ParamShape::OwnedBTreeSet(_)
        ) {
            tables.auto_borrow_idents.insert(id.to_string(), quote! { &#id });
        }
        let kind = match inner {
            ParamShape::OwnedHashMap(_, _) => Some(MapSetKind::Map),
            ParamShape::OwnedHashSet(_) => Some(MapSetKind::Set),
            ParamShape::OwnedBTreeMap(_, _) => Some(MapSetKind::Map),
            ParamShape::OwnedBTreeSet(_) => Some(MapSetKind::Set),
            _ => None,
        };
        if let Some(k) = kind {
            tables.map_set_shaped_idents.insert(id.to_string(), k);
            if matches!(shape, ParamShape::MutRef(_)) {
                tables.map_set_shaped_idents.insert(format!("__vcheck_pre_{}", id), k);
            }
        }
    }
    let _ = &self_ident;

    let return_shape = classify_return(&sig.output, user_types, self_ty_for_method.as_ref())?;
    let return_ident = match target {
        ContractTarget::FreeFn { item_fn, .. } => return_ident_of(item_fn),
        ContractTarget::Method { method, .. } => {
            if let ReturnType::Type(_, _, output_pat, _) = &method.sig.output {
                if let Some(boxed) = output_pat.as_ref() {
                    pat_to_ident(&boxed.1)
                } else {
                    None
                }
            } else {
                None
            }
        }
    };
    if let Some(id) = return_ident.as_ref() {
        let kind = match &return_shape {
            ReturnShape::OwnedHashMap | ReturnShape::OwnedBTreeMap => Some(MapSetKind::Map),
            ReturnShape::OwnedHashSet | ReturnShape::OwnedBTreeSet => Some(MapSetKind::Set),
            _ => None,
        };
        if let Some(kind) = kind {
            tables.map_set_shaped_idents.insert(id.to_string(), kind);
        }
    }

    let param_specs: Vec<(Ident, TokenStream2)> = param_idents
        .iter()
        .zip(param_shapes.iter())
        .map(|(id, shape)| (id.clone(), shape.spec_type()))
        .collect();

    let mut synthetic_spec_fns: Vec<TokenStream2> = Vec::new();
    let mut rewritten_requires: Vec<TokenStream2> = Vec::new();
    let mut rewritten_ensures: Vec<TokenStream2> = Vec::new();

    let process_clause = |clause_expr: &Expr,
                          synthetic_spec_fns: &mut Vec<TokenStream2>,
                          counter: &mut u64|
     -> TokenStream2 {
        let mut clause_expr = clause_expr.clone();
        if let Some(self_id) = &self_ident {
            replace_self_with_ident(&mut clause_expr, self_id);
        }

        // Runs before the quantifier lift, which can't compile closure-typed preds.
        if !tables.sampled_pred_idents.is_empty() {
            rewrite_pred_bounded_quantifiers(&mut clause_expr, &tables.sampled_pred_idents);
        }

        if contains_quantifier(&clause_expr) {
            let (synth, replacement) = match lift_quantified_clause(
                &clause_expr,
                fn_name,
                counter,
                &param_specs,
                return_ident.as_ref(),
                &return_shape,
            ) {
                Ok(lifted) => lifted,
                Err(err) => return err.to_compile_error(),
            };
            synthetic_spec_fns.push(synth);
            let mut replacement_expr: Expr =
                verus_syn::parse2(replacement).expect("synthetic clause must parse");
            let synth_name_str = if let Expr::Call(c) = &replacement_expr {
                if let Expr::Path(p) = c.func.as_ref() {
                    p.path.segments.last().map(|s| s.ident.to_string())
                } else {
                    None
                }
            } else {
                None
            };
            let mut combined_specs = spec_fn_names.clone();
            if let Some(n) = synth_name_str {
                combined_specs.insert(n);
            }
            let mut rw = ContractRewriter::new(
                &combined_specs,
                &tables,
                return_ident.clone(),
                return_shape.clone(),
            );
            rw.visit_expr_mut(&mut replacement_expr);
            quote! { #replacement_expr }
        } else {
            let mut e = clause_expr;
            let mut rw = ContractRewriter::new(
                spec_fn_names,
                &tables,
                return_ident.clone(),
                return_shape.clone(),
            );
            rw.visit_expr_mut(&mut e);
            quote! { #e }
        }
    };

    // Paired with source exprs so the audit stays aligned when the resource pre-pass drops clauses.
    let mut ensures_src_for_audit: Vec<Expr> = Vec::new();
    let mut skipped_unobservable_ensures = 0usize;

    // Unsupported antecedents stay `Unlowerable`; treating them as engaged would over-credit coverage.
    let mut ensures_engagement: Vec<EnsuresEngagement> = Vec::new();

    if let Some(req) = &sig.spec.requires {
        for e in req.exprs.exprs.iter() {
            let e = match rewrite_resource_clause(
                e,
                &resource_models,
                &resource_modes,
                false,
                &mut resource_post_plan,
            )? {
                ResourceClauseDisposition::Keep(e) => e,
                ResourceClauseDisposition::Skip | ResourceClauseDisposition::Directive => {
                    continue;
                }
            };
            rewritten_requires.push(process_clause(&e, &mut synthetic_spec_fns, clause_counter));
        }
    }
    if let Some(ens) = &sig.spec.ensures {
        for e in ens.exprs.exprs.iter() {
            let rewritten = match rewrite_resource_clause(
                e,
                &resource_models,
                &resource_modes,
                true,
                &mut resource_post_plan,
            )? {
                ResourceClauseDisposition::Keep(e) => e,
                ResourceClauseDisposition::Skip => {
                    // Counted so the all-skipped vacuity check can fire.
                    skipped_unobservable_ensures += 1;
                    continue;
                }
                ResourceClauseDisposition::Directive => {
                    // Tags assert nothing, so they count toward the vacuity check.
                    skipped_unobservable_ensures += 1;
                    continue;
                }
            };
            ensures_src_for_audit.push(e.clone());
            // Split before lowering erases `==>`; quantified antecedents degrade to always-engaged so engagement never breaks compilation.
            match engagement_antecedent(&rewritten) {
                Err(reason) => {
                    ensures_engagement.push(EnsuresEngagement::Unlowerable { reason });
                }
                Ok(Some(ante)) => {
                    let lowered = process_clause(&ante, &mut synthetic_spec_fns, clause_counter);
                    ensures_engagement.push(EnsuresEngagement::Predicate(lowered));
                }
                Ok(None) => {
                    ensures_engagement.push(EnsuresEngagement::Always);
                }
            }
            rewritten_ensures.push(process_clause(
                &rewritten,
                &mut synthetic_spec_fns,
                clause_counter,
            ));
        }
    }

    // All ensures dropped as ghost bookkeeping means the harness asserts nothing.
    if skipped_unobservable_ensures > 0 && rewritten_ensures.is_empty() {
        return Err(Error::new_spanned(
            fn_name,
            "verus_spec_check: every ensures clause of this fn projects only ghost \
handle-identity state (`pptr()` / `addr()`) or post-state tags, which the harness \
discharges by construction / consumes as observation directives.",
        ));
    }

    for name in &resource_post_plan.needs_post_value {
        if resource_post_plan.post_tag.get(name) == Some(&ResourcePostTag::Uninit) {
            return Err(Error::new_spanned(
                fn_name,
                format!(
                    "verus_spec_check: the ensures clauses project `final({name}).value()` but \
also claim `final({name}).is_uninit()` — there is no post-state value to read back \
from uninitialized memory."
                ),
            ));
        }
    }

    let mut post_call_bindings: Vec<TokenStream2> = Vec::new();
    for (id, shape) in param_idents.iter().zip(param_shapes.iter()) {
        let ParamShape::Resource {
            value_ty,
            mode: ResourceMode::MutRef,
            tier,
            ..
        } = shape
        else {
            continue;
        };
        let name = id.to_string();
        let guard = resource_guard_ident(id);
        match resource_post_plan.post_tag.get(&name) {
            Some(ResourcePostTag::Init) => {
                post_call_bindings.push(quote! { #guard.mark_init(); });
            }
            Some(ResourcePostTag::Uninit) => {
                post_call_bindings.push(quote! { #guard.mark_uninit(); });
            }
            // Frame heuristic: a wrong guess is Miri-visible (leak or double-drop).
            None => {}
        }
        if resource_post_plan.needs_post_value.contains(&name) {
            let post_model = resource_post_model_ident(id);
            let v = crate::syntax::Vstd(id.span());
            let tier = tier.expect("tier set by pairing");
            let take_op = match tier {
                ResourceTier::Pptr => quote! {
                    |__vcheck_h: #v::simple_pptr::PPtr<#value_ty>| {
                        __vcheck_h.take(#v::prelude::Tracked::assume_new())
                    }
                },
                ResourceTier::Raw => quote! {
                    |__vcheck_h: *mut #value_ty| {
                        #v::raw_ptr::ptr_mut_read(
                            __vcheck_h,
                            #v::prelude::Tracked::assume_new(),
                        )
                    }
                },
            };
            post_call_bindings.push(quote! {
                let #post_model = #guard.read_back(#take_op);
            });
        }
    }

    // Reject vacuous ensures lowerings (empty, literal, or tautological) that would pass silently.
    let wrapper_body_call: Option<TokenStream2> = extract_wrapper_body_call(target);
    // Zip with `ensures_src_for_audit`, not the source ensures: the resource pre-pass may drop clauses.
    for (src_expr, rewritten) in ensures_src_for_audit.iter().zip(rewritten_ensures.iter()) {
        audit_rewritten_ensures(src_expr, rewritten, wrapper_body_call.as_ref())?;
    }

    // Unspecified real ops (÷0, non-finite float->real) must skip, not assert.
    let uses_real = rewritten_requires
        .iter()
        .chain(rewritten_ensures.iter())
        .any(|ts| ts.to_string().contains("__vcheck_real"));

    let proptest_requires_stmts: Vec<TokenStream2> = rewritten_requires
        .iter()
        .map(|r| {
            if uses_real {
                quote! {{
                    ::verus_spec_check::__vcheck_real::reset_defined();
                    let __vcheck_req = { #r };
                    ::verus_spec_check::proptest::prop_assume!(
                        ::verus_spec_check::__vcheck_real::is_defined() && __vcheck_req,
                        "requires clause rejected"
                    );
                }}
            } else {
                quote! { ::verus_spec_check::proptest::prop_assume!(#r, "requires clause rejected"); }
            }
        })
        .collect();
    let proptest_ensures_stmts: Vec<TokenStream2> = rewritten_ensures
        .iter()
        .map(|e| {
            if uses_real {
                quote! {{
                    ::verus_spec_check::__vcheck_real::reset_defined();
                    let __vcheck_ens = { #e };
                    if ::verus_spec_check::__vcheck_real::is_defined() {
                        ::verus_spec_check::proptest::prop_assert!(__vcheck_ens, "ensures clause failed");
                    }
                }}
            } else {
                quote! { ::verus_spec_check::proptest::prop_assert!(#e, "ensures clause failed"); }
            }
        })
        .collect();
    // requires lowers to `kani::assume` under Kani, else a counted skip so the vacuity check can fire.
    let bolero_requires_stmts: Vec<TokenStream2> = rewritten_requires
        .iter()
        .map(|r| {
            if uses_real {
                quote! {{
                    ::verus_spec_check::__vcheck_real::reset_defined();
                    let __vcheck_req = { #r };
                    if !(::verus_spec_check::__vcheck_real::is_defined() && __vcheck_req) {
                        #[cfg(not(kani))]
                        __VCHECK_SKIPPED.fetch_add(1, ::core::sync::atomic::Ordering::Relaxed);
                        return;
                    }
                }}
            } else {
                quote! {
                    #[cfg(kani)]
                    ::kani::assume({ #r });
                    #[cfg(not(kani))]
                    if !(#r) {
                        __VCHECK_SKIPPED.fetch_add(1, ::core::sync::atomic::Ordering::Relaxed);
                        return;
                    }
                }
            }
        })
        .collect();
    // Function-local statics avoid closure captures (engine closure bounds, `UnwindSafe`).
    let bolero_has_skip_path = !rewritten_requires.is_empty() || uses_real;
    let (bolero_vacuity_statics, bolero_tested_incr, bolero_vacuity_check) = if bolero_has_skip_path
    {
        (
            quote! {
                #[cfg(not(kani))]
                static __VCHECK_TESTED: ::core::sync::atomic::AtomicU64 =
                    ::core::sync::atomic::AtomicU64::new(0);
                #[cfg(not(kani))]
                static __VCHECK_SKIPPED: ::core::sync::atomic::AtomicU64 =
                    ::core::sync::atomic::AtomicU64::new(0);
            },
            quote! {
                #[cfg(not(kani))]
                __VCHECK_TESTED.fetch_add(1, ::core::sync::atomic::Ordering::Relaxed);
            },
            quote! {
                #[cfg(not(kani))]
                {
                    let __vcheck_tested =
                        __VCHECK_TESTED.load(::core::sync::atomic::Ordering::Relaxed);
                    let __vcheck_skipped =
                        __VCHECK_SKIPPED.load(::core::sync::atomic::Ordering::Relaxed);
                    ::core::assert!(
                        !(__vcheck_tested == 0 && __vcheck_skipped > 0),
                        "verus_spec_check: vacuous bolero harness: all {} sampled inputs were \
            rejected by `requires` (or skipped as unspecified-`real` cases), so no contract check ever \
            ran. Narrow the input generator or run this contract on the proptest backend \
            (`mode = \"proptest\"`), whose reject tracking tolerates sparse preconditions.",
                        __vcheck_skipped
                    );
                }
            },
        )
    } else {
        (
            TokenStream2::new(),
            TokenStream2::new(),
            TokenStream2::new(),
        )
    };
    let bolero_ensures_stmts: Vec<TokenStream2> = rewritten_ensures
        .iter()
        .map(|e| {
            if uses_real {
                quote! {{
                    ::verus_spec_check::__vcheck_real::reset_defined();
                    let __vcheck_ens = { #e };
                    if ::verus_spec_check::__vcheck_real::is_defined() {
                        ::core::assert!(__vcheck_ens, "ensures clause failed");
                    }
                }}
            } else {
                quote! { ::core::assert!(#e, "ensures clause failed"); }
            }
        })
        .collect();

    let fixed_lengths: HashMap<String, usize> = scan_fixed_length_constraints(sig);
    let index_bounds: HashMap<String, usize> = scan_index_bound_constraints(sig);
    // `VcheckSeqSample`'s `Debug` avoids walking `usize::MAX` ZST elements when proptest prints a failure.
    fn seq_sample_wrapped(shape: &ParamShape) -> bool {
        fn vecish(s: &ParamShape) -> bool {
            matches!(
                s,
                ParamShape::OwnedVec(_) | ParamShape::OwnedVecDeque(_) | ParamShape::Slice(_)
            )
        }
        match shape {
            ParamShape::MutRef(inner) => vecish(inner),
            s => vecish(s),
        }
    }
    fn finish_decl(lhs: TokenStream2, strategy: TokenStream2, wrap: bool) -> TokenStream2 {
        if wrap {
            quote! {
                ::verus_spec_check::VcheckSeqSample(#lhs) in
                    ::verus_spec_check::proptest::strategy::Strategy::prop_map(
                        #strategy,
                        ::verus_spec_check::VcheckSeqSample,
                    )
            }
        } else {
            quote! { #lhs in #strategy }
        }
    }
    let strategy_decls: Vec<TokenStream2> = param_idents
        .iter()
        .zip(param_shapes.iter())
        .map(|(id, shape)| {
            let ty = shape.harness_type();
            let wrap = seq_sample_wrapped(shape);
            // `mut` only where mutated, to avoid spurious warnings.
            let lhs_id: TokenStream2 = if matches!(shape, ParamShape::MutRef(_)) {
                quote! { mut #id }
            } else {
                quote! { #id }
            };
            // Placeholder shadowed by the paired permission's `guard.handle()`.
            if matches!(shape, ParamShape::ResourceHandle { .. }) {
                return quote! {
                    #lhs_id in ::verus_spec_check::proptest::strategy::Just(())
                };
            }
            // Precedes fixed_lengths since the size is structural; also covers `&mut [E; N]`.
            let array_shape: Option<(&ParamElem, &Expr)> = match shape {
                ParamShape::OwnedArray(e, len) | ParamShape::RefArray(e, len) => {
                    Some((e, len))
                }
                ParamShape::MutRef(inner) => match inner.as_ref() {
                    ParamShape::OwnedArray(e, len) => Some((e, len)),
                    _ => None,
                },
                _ => None,
            };
            if let Some((_elem, len)) = array_shape {
                if let Some(elem_strategy) = element_strategy_for_shape(shape) {
                    return finish_decl(
                        lhs_id,
                        quote! {
                            ::verus_spec_check::proptest::collection::vec(#elem_strategy, (#len)..=(#len))
                        },
                        wrap,
                    );
                }
            }
            if let Some(&len) = fixed_lengths.get(&id.to_string()) {
                if let Some(elem_strategy) = element_strategy_for_shape(shape) {
                    return finish_decl(
                        lhs_id,
                        quote! {
                            ::verus_spec_check::proptest::collection::vec(#elem_strategy, #len..=#len)
                        },
                        wrap,
                    );
                }
            }
            // Only for `usize` params; otherwise the range has the wrong type.
            if let Some(&max) = index_bounds.get(&id.to_string()) {
                if let ParamShape::Primitive(ty) = shape {
                    if quote!(#ty).to_string() == "usize" {
                        return quote! {
                            #lhs_id in (0usize..=#max)
                        };
                    }
                }
            }
            finish_decl(lhs_id, quote! { ::verus_spec_check::vcheck_strategy::<#ty>() }, wrap)
        })
        .collect();
    // For flavors driving `TestRunner::run`, which can't use `pat in strategy`.
    let runner_bind_pats: Vec<TokenStream2> = param_idents
        .iter()
        .zip(param_shapes.iter())
        .map(|(id, shape)| {
            if seq_sample_wrapped(shape) {
                quote! { ::verus_spec_check::VcheckSeqSample(mut #id) }
            } else {
                quote! { mut #id }
            }
        })
        .collect();

    let bolero_gen_exprs: Vec<TokenStream2> = param_idents
        .iter()
        .zip(param_shapes.iter())
        .map(|(id, shape)| {
            let ty = shape.harness_type();
            if matches!(shape, ParamShape::ResourceHandle { .. }) {
                return quote! { ::verus_spec_check::bolero_generator::constant(()) };
            }
            // `Vec<elem_ty>` base satisfies bolero's collection builder bound.
            let array_shape: Option<&Expr> = match shape {
                ParamShape::OwnedArray(_, len) | ParamShape::RefArray(_, len) => Some(len),
                ParamShape::MutRef(inner) => match inner.as_ref() {
                    ParamShape::OwnedArray(_, len) => Some(len),
                    _ => None,
                },
                _ => None,
            };
            if let Some(len) = array_shape {
                if let Some((elem_ty, elem_gen)) = element_gen_for_shape(shape) {
                    return quote! {
                        ::verus_spec_check::bolero_generator::prelude::produce::<::std::vec::Vec<#elem_ty>>()
                            .with().len((#len)..=(#len)).values(#elem_gen)
                    };
                }
            }
            if let Some(&len) = fixed_lengths.get(&id.to_string()) {
                if let Some((elem_ty, elem_gen)) = element_gen_for_shape(shape) {
                    return quote! {
                        ::verus_spec_check::bolero_generator::prelude::produce::<::std::vec::Vec<#elem_ty>>()
                            .with().len(#len..=#len).values(#elem_gen)
                    };
                }
            }
            if let Some(&max) = index_bounds.get(&id.to_string()) {
                if let ParamShape::Primitive(pty) = shape {
                    if quote!(#pty).to_string() == "usize" {
                        return quote! { (0usize..=#max) };
                    }
                }
            }
            quote! { ::verus_spec_check::vcheck_gen::<#ty>() }
        })
        .collect();

    let bolero_bindings: Vec<TokenStream2> = param_idents
        .iter()
        .zip(param_shapes.iter())
        .map(|(id, shape)| {
            if matches!(shape, ParamShape::MutRef(_)) {
                quote! { mut #id }
            } else {
                quote! { #id }
            }
        })
        .collect();

    // Tuple only for 2+ params, avoiding reliance on 1-tuple ValueGenerator support.
    let (bolero_generator_expr, bolero_closure_pat): (TokenStream2, TokenStream2) =
        match bolero_gen_exprs.len() {
            0 => (
                quote! { ::verus_spec_check::bolero_generator::constant(()) },
                quote! { () },
            ),
            1 => {
                let g = &bolero_gen_exprs[0];
                let b = &bolero_bindings[0];
                (quote! { #g }, quote! { #b })
            }
            _ => (
                quote! { ( #(#bolero_gen_exprs),* ) },
                quote! { ( #(#bolero_bindings),* ) },
            ),
        };

    // Arrays need a stable storage location for the borrow.
    let mut pre_call_bindings: Vec<TokenStream2> = Vec::new();
    let mut prebinding_idents: Vec<Option<Ident>> = Vec::new();
    for (id, shape) in param_idents.iter().zip(param_shapes.iter()) {
        if let Some((bound, stmt)) = shape.pre_call_binding(id) {
            pre_call_bindings.push(stmt);
            prebinding_idents.push(Some(bound));
        } else {
            prebinding_idents.push(None);
        }
    }

    // Prime preds before the call to expose contracts over-assuming pred determinism; after requires so rejects don't advance pred state.
    {
        let ensures_text = rewritten_ensures
            .iter()
            .map(|t| t.to_string())
            .collect::<Vec<_>>()
            .join(" ");
        let mentions = |ident: &Ident| {
            let name = ident.to_string();
            ensures_text
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .any(|w| w == name)
        };
        for (pid, pshape) in param_idents.iter().zip(param_shapes.iter()) {
            let ParamShape::PredFn(pelem) = pshape else {
                continue;
            };
            if !mentions(pid) {
                continue;
            }
            let pred_elem_ty = pelem.harness_type().to_string();
            for (cid, cshape) in param_idents.iter().zip(param_shapes.iter()) {
                let inner = match cshape {
                    ParamShape::MutRef(i) => i.as_ref(),
                    other => other,
                };
                let celem = match inner {
                    ParamShape::OwnedVec(e)
                    | ParamShape::Slice(e)
                    | ParamShape::OwnedVecDeque(e)
                    | ParamShape::OwnedHashSet(e)
                    | ParamShape::OwnedBTreeSet(e) => Some(e),
                    _ => None,
                };
                let Some(ce) = celem else { continue };
                if ce.harness_type().to_string() != pred_elem_ty {
                    continue;
                }
                pre_call_bindings.push(quote! {
                    for __vcheck_prime_e in (#cid).iter() {
                        let _ = #pid.call(__vcheck_prime_e);
                    }
                });
            }
        }
    }

    // Snapshot before other pre-call bindings so it holds the original value.
    let mut pre_state_lets: Vec<TokenStream2> = Vec::new();
    for (id, shape) in param_idents.iter().zip(param_shapes.iter()) {
        if let Some(stmt) = shape.pre_state_let(id) {
            pre_state_lets.push(stmt);
        }
    }

    let real_call_args: Vec<TokenStream2> = param_idents
        .iter()
        .zip(param_shapes.iter())
        .zip(prebinding_idents.iter())
        .map(|((id, shape), prebound)| shape.arg_with_optional_prebinding(id, prebound.as_ref()))
        .collect();

    let result_binding = return_ident
        .clone()
        .unwrap_or_else(|| Ident::new("__vcheck_result", Span::call_site()));
    let strengthening_probes = build_strengthening_probes(
        &param_idents,
        &param_shapes,
        &return_shape,
        &result_binding,
        &ensures_src_for_audit,
    );

    let real_call: TokenStream2 = match &flavor {
        HarnessFlavor::Regular => {
            if is_method {
                let self_ty = self_ty_for_method.as_ref().unwrap();
                quote! { super::#self_ty::#fn_name(#(#real_call_args),*) }
            } else {
                quote! { super::#fn_name(#(#real_call_args),*) }
            }
        }
        HarnessFlavor::MutantRunner { mutant_call_fn, .. } => {
            quote! { #mutant_call_fn(#(#real_call_args),*) }
        }
        HarnessFlavor::CovFuzzRunner { twin_call_fn, .. } => {
            quote! { #twin_call_fn(#(#real_call_args),*) }
        }
        HarnessFlavor::CovExtRecorder { .. } => {
            quote! { super::#fn_name(#(#real_call_args),*) }
        }
        HarnessFlavor::InlineAssertChecker { checker_fn, .. } => {
            quote! { #checker_fn(#(#real_call_args),*) }
        }
    };

    let return_snapshot_let = mutable_return_snapshot_let(&return_shape, &result_binding);
    let result_let = match &return_shape {
        ReturnShape::Unit => quote! {
            #real_call;
            let #result_binding: () = ();
            let _ = &#result_binding;
        },
        _ => quote! {
            let #result_binding = #real_call;
            #return_snapshot_let
        },
    };

    let harness_tokens = match &flavor {
        HarnessFlavor::Regular if matches!(backend, crate::vcheck_attr::VcheckBackend::Bolero) => {
            let bolero_check_body = quote_spanned! { fn_name.span() =>
                #bolero_vacuity_statics
                ::verus_spec_check::bolero::check!()
                    .with_generator(#bolero_generator_expr)
                    .cloned()
                    .for_each(|#bolero_closure_pat| {
                        #(#pre_state_lets)*
                        #(#bolero_requires_stmts)*
                        #bolero_tested_incr
                        #(#pre_call_bindings)*
                        #result_let
                        #(#post_call_bindings)*
                        // Literal message avoids the `{`/`}` format-string hazard.
                        #(#bolero_ensures_stmts)*
                    });
                // A green run that never evaluated the contract is worse than a red one.
                #bolero_vacuity_check
            };
            // Under plain `cargo test`, fuzz mode runs the coverage-guided loop instead of bolero's random engine.
            if matches!(
                target.config().bolero_mode,
                Some(crate::vcheck_attr::VcheckBoleroMode::Fuzz)
            ) {
                emit_fuzz_mode_harness(FuzzModeHarnessInputs {
                    target,
                    fn_name,
                    vcheck_fn_name: &vcheck_fn_name,
                    miri_ignore_attr: &miri_ignore_attr,
                    bolero_check_body: &bolero_check_body,
                    bolero_generator_expr: &bolero_generator_expr,
                    bolero_closure_pat: &bolero_closure_pat,
                    rewritten_requires: &rewritten_requires,
                    rewritten_ensures: &rewritten_ensures,
                    ensures_src_for_audit: &ensures_src_for_audit,
                    uses_real,
                    pre_state_lets: &pre_state_lets,
                    pre_call_bindings: &pre_call_bindings,
                    post_call_bindings: &post_call_bindings,
                    real_call_args: &real_call_args,
                    return_shape: &return_shape,
                    result_binding: &result_binding,
                })
            } else {
                quote_spanned! { fn_name.span() =>
                    #kani_proof_attr
                    #[test]
                    #miri_ignore_attr
                    fn #vcheck_fn_name() {
                        #kani_preamble
                        #bolero_check_body
                    }
                }
            }
        }
        HarnessFlavor::Regular => {
            // proptest! requires at least one binder.
            let strategy_decls_with_fallback: Vec<TokenStream2> = if strategy_decls.is_empty() {
                vec![quote! {
                    __vcheck_unused in ::verus_spec_check::proptest::strategy::Just(())
                }]
            } else {
                strategy_decls.clone()
            };
            quote_spanned! { fn_name.span() =>
                proptest! {
                    #![proptest_config(::verus_spec_check::proptest::test_runner::Config {
                        // High ceiling so large PROPTEST_CASES work; `PROPTEST_MAX_GLOBAL_REJECTS` still overrides.
                        max_global_rejects: 1_000_000,
                        ..::verus_spec_check::proptest::test_runner::Config::default()
                    })]

                    #[test]
                    #miri_ignore_attr
                    fn #vcheck_fn_name(
                        #(#strategy_decls_with_fallback),*
                    ) {
                        // Snapshot first so requires and ensures can use `old(<id>)`.
                        #(#pre_state_lets)*
                        // Literal format string: cond text may contain `{`/`}`.
                        #(#proptest_requires_stmts)*
                        #(#pre_call_bindings)*
                        #result_let
                        #(#post_call_bindings)*
                        #(#proptest_ensures_stmts)*
                    }
                }
            }
        }
        HarnessFlavor::MutantRunner { runner_name, .. } => {
            // `Inconclusive` when every sample is rejected by `prop_assume!`.
            let strategy_exprs: Vec<TokenStream2> = strategy_decls
                .iter()
                .map(|decl| {
                    extract_strategy_expr(decl)
                })
                .collect();
            let bindings: Vec<&TokenStream2> = runner_bind_pats.iter().collect();
            quote_spanned! { fn_name.span() =>
                #[allow(non_snake_case, unused_variables, unused_mut, dead_code)]
                pub(super) fn #runner_name() -> ::verus_spec_check::cov_mutate::MutantOutcome {
                    use ::verus_spec_check::cov_mutate::MutantOutcome;
                    use ::verus_spec_check::proptest::test_runner::{Config, TestCaseError, TestRunner};
                    use ::verus_spec_check::proptest::strategy::Strategy;
                    let cfg = Config {
                        cases: 64,
                        max_global_rejects: 65536,
                        // Mutants are expected to fail; don't persist.
                        failure_persistence: None,
                        ..Config::default()
                    };
                    let mut runner = TestRunner::new(cfg);
                    let strategy = ( #( (#strategy_exprs) ,)* );
                    let killed = ::std::cell::Cell::new(false);
                    let assumed_at_least_once =
                        ::std::cell::Cell::new(false);
                    let run_result = runner.run(&strategy, |( #( #bindings , )* )| {
                        #(#pre_state_lets)*
                        #(if !{ #rewritten_requires } {
                            return Err(TestCaseError::reject(
                                "pre-condition rejected",
                            ));
                        })*
                        assumed_at_least_once.set(true);
                        #(#pre_call_bindings)*
                        #result_let
                        #(#post_call_bindings)*
                        #(if !{ #rewritten_ensures } {
                            killed.set(true);
                            return Err(TestCaseError::fail(
                                "ensures clause violated by mutant",
                            ));
                        })*
                        Ok(())
                    });
                    // A panic in the mutant body (caught as `Err`) also kills it.
                    if killed.get() || run_result.is_err() {
                        MutantOutcome::Killed
                    } else if !assumed_at_least_once.get() {
                        MutantOutcome::Inconclusive
                    } else {
                        MutantOutcome::Survived
                    }
                }
            }
        }
        HarnessFlavor::CovFuzzRunner {
            runner_name,
            hits_static,
            covered_static,
            indeterminate_static,
            scratch_static,
            ..
        } => {
            // Guidance bits are search feedback only; panicking executions earn no covered credit.
            let known_engagement_evals: Vec<TokenStream2> = ensures_engagement
                .iter()
                .filter_map(|engagement| match engagement {
                    EnsuresEngagement::Always => Some(quote! { true }),
                    EnsuresEngagement::Predicate(expr) if uses_real => Some(quote! {{
                        ::verus_spec_check::__vcheck_real::reset_defined();
                        let __vcheck_e = { #expr };
                        ::verus_spec_check::__vcheck_real::is_defined() && __vcheck_e
                    }}),
                    EnsuresEngagement::Predicate(expr) => Some(quote! { { #expr } }),
                    EnsuresEngagement::Unlowerable { .. } => None,
                })
                .collect();
            let has_unlowerable_engagement = ensures_engagement
                .iter()
                .any(|engagement| matches!(engagement, EnsuresEngagement::Unlowerable { .. }));
            let engaged_let = if known_engagement_evals.is_empty() {
                quote! { let __vcheck_engaged = false; }
            } else {
                quote! { let __vcheck_engaged = #( ( #known_engagement_evals ) )||*; }
            };
            let indeterminate_let = quote! {
                let __vcheck_engagement_indeterminate =
                    !__vcheck_engaged && #has_unlowerable_engagement;
            };
            let n_req = rewritten_requires.len();
            let requires_stmts: Vec<TokenStream2> = rewritten_requires
                .iter()
                .enumerate()
                .map(|(j, r)| {
                    if uses_real {
                        quote! {{
                            ::verus_spec_check::__vcheck_real::reset_defined();
                            let __vcheck_req = { #r };
                            if ::verus_spec_check::__vcheck_real::is_defined() && __vcheck_req {
                                __VCHECK_COVF_GUIDE[#j].store(
                                    true, ::core::sync::atomic::Ordering::Relaxed);
                            } else {
                                return ::verus_spec_check::cov_fuzz::ExecOutcome::Skipped;
                            }
                        }}
                    } else {
                        quote! {
                            if { #r } {
                                __VCHECK_COVF_GUIDE[#j].store(
                                    true, ::core::sync::atomic::Ordering::Relaxed);
                            } else {
                                return ::verus_spec_check::cov_fuzz::ExecOutcome::Skipped;
                            }
                        }
                    }
                })
                .collect();
            let n_probes = strengthening_probes.len();
            let probe_stmts: Vec<TokenStream2> = strengthening_probes
                .iter()
                .enumerate()
                .map(|(index, probe)| {
                    let check = &probe.check;
                    quote! {
                        __vcheck_probe_checks[#index] += 1;
                        if !(#check) {
                            __vcheck_probe_violations[#index] += 1;
                        }
                    }
                })
                .collect();
            let probe_results: Vec<TokenStream2> = strengthening_probes
                .iter()
                .enumerate()
                .map(|(index, probe)| {
                    let suggestion = &probe.suggestion;
                    quote! {
                        ::verus_spec_check::cov_fuzz::CovFuzzProbeResult {
                            suggestion: #suggestion,
                            checks: __vcheck_probe_checks[#index],
                            violations: __vcheck_probe_violations[#index],
                        }
                    }
                })
                .collect();
            quote_spanned! { fn_name.span() =>
                #[allow(non_snake_case, unused_variables, unused_mut, dead_code)]
                pub(super) fn #runner_name() -> ::verus_spec_check::cov_fuzz::CovFuzzRunStats {
                    use ::verus_spec_check::bolero_generator::ValueGenerator;
                    // Const-item repetition: AtomicBool isn't Copy.
                    #[allow(clippy::declare_interior_mutable_const)]
                    const __VCHECK_COVF_FALSE: ::core::sync::atomic::AtomicBool =
                        ::core::sync::atomic::AtomicBool::new(false);
                    static __VCHECK_COVF_GUIDE:
                        [::core::sync::atomic::AtomicBool; #n_req] =
                        [__VCHECK_COVF_FALSE; #n_req];
                    static __VCHECK_COVF_RUN_LOCK: ::std::sync::Mutex<()> =
                        ::std::sync::Mutex::new(());
                    let _vcheck_run_guard = __VCHECK_COVF_RUN_LOCK
                        .lock()
                        .unwrap_or_else(|poisoned| poisoned.into_inner());
                    for __vcheck_bit in #hits_static.iter()
                        .chain(#covered_static.iter())
                        .chain(#indeterminate_static.iter())
                        .chain(#scratch_static.iter())
                        .chain(__VCHECK_COVF_GUIDE.iter())
                    {
                        __vcheck_bit.store(false, ::core::sync::atomic::Ordering::Relaxed);
                    }
                    let __vcheck_gen = #bolero_generator_expr;
                    let __vcheck_opts = ::core::default::Default::default();
                    let mut __vcheck_probe_checks = [0u64; #n_probes];
                    let mut __vcheck_probe_violations = [0u64; #n_probes];
                    let mut __vcheck_stats = ::verus_spec_check::cov_fuzz::coverage_guided_loop(
                        &[
                            &#hits_static[..],
                            &#covered_static[..],
                            &#indeterminate_static[..],
                            &__VCHECK_COVF_GUIDE[..],
                        ],
                        &mut |__vcheck_bytes: &[u8]| {
                            let mut __vcheck_driver =
                                ::verus_spec_check::bolero_generator::driver::ByteSliceDriver::new(
                                    __vcheck_bytes,
                                    &__vcheck_opts,
                                );
                            let ::core::option::Option::Some(#bolero_closure_pat) =
                                ValueGenerator::generate(&__vcheck_gen, &mut __vcheck_driver)
                            else {
                                return ::verus_spec_check::cov_fuzz::ExecOutcome::Invalid;
                            };
                            #(#pre_state_lets)*
                            #(#requires_stmts)*
                            // A prior panicked execution may have left bits set.
                            for __vcheck_s in #scratch_static.iter() {
                                __vcheck_s.store(false, ::core::sync::atomic::Ordering::Relaxed);
                            }
                            #(#pre_call_bindings)*
                            #result_let
                            #(#post_call_bindings)*
                            // Must run after mutable return borrows are snapshotted.
                            #(#probe_stmts)*
                            #engaged_let
                            #indeterminate_let
                            if __vcheck_engaged {
                                for (__vcheck_s, __vcheck_c) in
                                    #scratch_static.iter().zip(#covered_static.iter())
                                {
                                    if __vcheck_s.load(::core::sync::atomic::Ordering::Relaxed) {
                                        __vcheck_c.store(
                                            true,
                                            ::core::sync::atomic::Ordering::Relaxed,
                                        );
                                    }
                                }
                            } else if __vcheck_engagement_indeterminate {
                                for (__vcheck_s, __vcheck_i) in
                                    #scratch_static.iter().zip(#indeterminate_static.iter())
                                {
                                    if __vcheck_s.load(::core::sync::atomic::Ordering::Relaxed) {
                                        __vcheck_i.store(
                                            true,
                                            ::core::sync::atomic::Ordering::Relaxed,
                                        );
                                    }
                                }
                            }
                            let _ = &#result_binding;
                            ::verus_spec_check::cov_fuzz::ExecOutcome::Tested
                        },
                    );
                    __vcheck_stats.probes = ::std::vec![#(#probe_results),*];
                    __vcheck_stats
                }
            }
        }
        HarnessFlavor::CovExtRecorder {
            recorder_name,
            replay_test_name,
            target_id,
            compile_selector,
        } => {
            // Separate fn keeps big quote! temporaries off this deep-recursion frame (2 MiB debug test stack).
            emit_covext_recorder_harness(CovExtRecorderInputs {
                fn_name,
                recorder_name,
                replay_test_name,
                target_id,
                compile_selector,
                rewritten_requires: &rewritten_requires,
                ensures_engagement: &ensures_engagement,
                strengthening_probes: &strengthening_probes,
                uses_real,
                bolero_generator_expr: &bolero_generator_expr,
                bolero_closure_pat: &bolero_closure_pat,
                pre_state_lets: &pre_state_lets,
                pre_call_bindings: &pre_call_bindings,
                post_call_bindings: &post_call_bindings,
                result_let: &result_let,
                result_binding: &result_binding,
            })
        }
        HarnessFlavor::InlineAssertChecker { test_name, .. }
            if matches!(backend, crate::vcheck_attr::VcheckBackend::Bolero) =>
        {
            quote_spanned! { fn_name.span() =>
                #kani_proof_attr
                #[test]
                #miri_ignore_attr
                fn #test_name() {
                    #kani_preamble
                    #bolero_vacuity_statics
                    ::verus_spec_check::bolero::check!()
                        .with_generator(#bolero_generator_expr)
                        .cloned()
                        .for_each(|#bolero_closure_pat| {
                            #(#pre_state_lets)*
                            #(#bolero_requires_stmts)*
                            #bolero_tested_incr
                            #(#pre_call_bindings)*
                            #result_let
                            // Guard transitions keep `&mut` permission teardown sound.
                            #(#post_call_bindings)*
                            let _ = &#result_binding;
                        });
                    #bolero_vacuity_check
                }
            }
        }
        HarnessFlavor::InlineAssertChecker { test_name, .. } => {
            quote_spanned! { fn_name.span() =>
                proptest! {
                    #![proptest_config(::verus_spec_check::proptest::test_runner::Config {
                        max_global_rejects: 1_000_000,
                        ..::verus_spec_check::proptest::test_runner::Config::default()
                    })]

                    #[test]
                    #miri_ignore_attr
                    fn #test_name(
                        #(#strategy_decls),*
                    ) {
                        #(#pre_state_lets)*
                        #(::verus_spec_check::proptest::prop_assume!(#rewritten_requires, "requires clause rejected");)*
                        #(#pre_call_bindings)*
                        #result_let
                        // Guard transitions keep `&mut` permission teardown sound.
                        #(#post_call_bindings)*
                        let _ = &#result_binding;
                    }
                }
            }
        }
    };

    let unlowerable_ensures: Vec<(usize, &'static str)> = ensures_engagement
        .iter()
        .enumerate()
        .filter_map(|(clause, engagement)| match engagement {
            EnsuresEngagement::Unlowerable { reason } => Some((clause, *reason)),
            EnsuresEngagement::Always | EnsuresEngagement::Predicate(_) => None,
        })
        .collect();

    Ok(HarnessOutput {
        harness_tokens,
        synthetic_spec_fns,
        unlowerable_ensures,
    })
}

/// Hoisted out of `emit_harness_with_flavor` to keep its stack frame small.
struct CovExtRecorderInputs<'a> {
    fn_name: &'a Ident,
    recorder_name: &'a Ident,
    replay_test_name: &'a Ident,
    target_id: &'a TokenStream2,
    compile_selector: &'a str,
    rewritten_requires: &'a [TokenStream2],
    ensures_engagement: &'a [EnsuresEngagement],
    strengthening_probes: &'a [StrengtheningProbe],
    uses_real: bool,
    bolero_generator_expr: &'a TokenStream2,
    bolero_closure_pat: &'a TokenStream2,
    pre_state_lets: &'a [TokenStream2],
    pre_call_bindings: &'a [TokenStream2],
    post_call_bindings: &'a [TokenStream2],
    result_let: &'a TokenStream2,
    result_binding: &'a Ident,
}

fn emit_covext_recorder_harness(inputs: CovExtRecorderInputs<'_>) -> TokenStream2 {
    let CovExtRecorderInputs {
        fn_name,
        recorder_name,
        replay_test_name,
        target_id,
        compile_selector,
        rewritten_requires,
        ensures_engagement,
        strengthening_probes,
        uses_real,
        bolero_generator_expr,
        bolero_closure_pat,
        pre_state_lets,
        pre_call_bindings,
        post_call_bindings,
        result_let,
        result_binding,
    } = inputs;
    let n_req = rewritten_requires.len();
    let recorder_requires_stmts: Vec<TokenStream2> = rewritten_requires
        .iter()
        .enumerate()
        .map(|(j, r)| {
            if uses_real {
                quote! {{
                    ::verus_spec_check::__vcheck_real::reset_defined();
                    let __vcheck_req = { #r };
                    if ::verus_spec_check::__vcheck_real::is_defined() && __vcheck_req {
                        __VCHECK_COVEXT_GUIDE[#j].store(
                            true, ::core::sync::atomic::Ordering::Relaxed);
                    } else {
                        return ::verus_spec_check::cov_fuzz::RecordOutcome::Skipped;
                    }
                }}
            } else {
                quote! {
                    if { #r } {
                        __VCHECK_COVEXT_GUIDE[#j].store(
                            true, ::core::sync::atomic::Ordering::Relaxed);
                    } else {
                        return ::verus_spec_check::cov_fuzz::RecordOutcome::Skipped;
                    }
                }
            }
        })
        .collect();
    // Cheap insurance against decode drift.
    let replay_requires_stmts: Vec<TokenStream2> = rewritten_requires
        .iter()
        .map(|r| {
            if uses_real {
                quote! {{
                    ::verus_spec_check::__vcheck_real::reset_defined();
                    let __vcheck_req = { #r };
                    if !(::verus_spec_check::__vcheck_real::is_defined() && __vcheck_req) {
                        panic!("cov_fuzz replay drift: recorded genome no longer satisfies requires");
                    }
                }}
            } else {
                quote! {
                    if !{ #r } {
                        panic!("cov_fuzz replay drift: recorded genome no longer satisfies requires");
                    }
                }
            }
        })
        .collect();
    let n_ens = ensures_engagement.len();
    let engagement_stmts: Vec<TokenStream2> = ensures_engagement
        .iter()
        .enumerate()
        .map(|(j, engagement)| {
            let eval = match engagement {
                EnsuresEngagement::Always => Some(quote! { true }),
                EnsuresEngagement::Predicate(expr) if uses_real => Some(quote! {{
                    ::verus_spec_check::__vcheck_real::reset_defined();
                    let __vcheck_e = { #expr };
                    ::verus_spec_check::__vcheck_real::is_defined() && __vcheck_e
                }}),
                EnsuresEngagement::Predicate(expr) => Some(quote! { { #expr } }),
                EnsuresEngagement::Unlowerable { .. } => None,
            };
            match eval {
                Some(eval) => quote! {
                    if #eval {
                        __VCHECK_COVEXT_ENGAGE[#j].store(
                            true, ::core::sync::atomic::Ordering::Relaxed);
                        __vcheck_clauses.set(#j);
                    }
                },
                None => TokenStream2::new(),
            }
        })
        .collect();
    let unlowerable_entries: Vec<TokenStream2> = ensures_engagement
        .iter()
        .enumerate()
        .filter_map(|(clause, engagement)| match engagement {
            EnsuresEngagement::Unlowerable { reason } => Some(quote! {
                ::verus_spec_check::cov_fuzz::VcheckCovFuzzUnlowerableClause {
                    clause: #clause,
                    reason: #reason,
                }
            }),
            EnsuresEngagement::Always | EnsuresEngagement::Predicate(_) => None,
        })
        .collect();
    let n_probes = strengthening_probes.len();
    let probe_stmts: Vec<TokenStream2> = strengthening_probes
        .iter()
        .enumerate()
        .map(|(index, probe)| {
            let check = &probe.check;
            quote! {
                __vcheck_probe_checks[#index] += 1;
                if !(#check) {
                    __vcheck_probe_violations[#index] += 1;
                }
            }
        })
        .collect();
    let probe_results: Vec<TokenStream2> = strengthening_probes
        .iter()
        .enumerate()
        .map(|(index, probe)| {
            let suggestion = &probe.suggestion;
            quote! {
                ::verus_spec_check::cov_fuzz::CovFuzzProbeResult {
                    suggestion: #suggestion,
                    checks: __vcheck_probe_checks[#index],
                    violations: __vcheck_probe_violations[#index],
                }
            }
        })
        .collect();
    quote_spanned! { fn_name.span() =>
        #[allow(non_snake_case, unused_variables, unused_mut, dead_code)]
        pub(super) fn #recorder_name() -> ::verus_spec_check::cov_fuzz::CovExtRecording {
            use ::verus_spec_check::bolero_generator::ValueGenerator;
            #[allow(clippy::declare_interior_mutable_const)]
            const __VCHECK_COVEXT_FALSE: ::core::sync::atomic::AtomicBool =
                ::core::sync::atomic::AtomicBool::new(false);
            static __VCHECK_COVEXT_GUIDE:
                [::core::sync::atomic::AtomicBool; #n_req] =
                [__VCHECK_COVEXT_FALSE; #n_req];
            static __VCHECK_COVEXT_ENGAGE:
                [::core::sync::atomic::AtomicBool; #n_ens] =
                [__VCHECK_COVEXT_FALSE; #n_ens];
            for __vcheck_bit in __VCHECK_COVEXT_GUIDE.iter().chain(__VCHECK_COVEXT_ENGAGE.iter()) {
                __vcheck_bit.store(false, ::core::sync::atomic::Ordering::Relaxed);
            }
            let __vcheck_gen = #bolero_generator_expr;
            let __vcheck_opts = ::core::default::Default::default();
            let mut __vcheck_probe_checks = [0u64; #n_probes];
            let mut __vcheck_probe_violations = [0u64; #n_probes];
            let mut __vcheck_recording = ::verus_spec_check::cov_fuzz::covext_record_loop(
                &[&__VCHECK_COVEXT_GUIDE[..], &__VCHECK_COVEXT_ENGAGE[..]],
                #n_ens,
                &mut |__vcheck_bytes: &[u8]| {
                    let mut __vcheck_driver =
                        ::verus_spec_check::bolero_generator::driver::ByteSliceDriver::new(
                            __vcheck_bytes,
                            &__vcheck_opts,
                        );
                    let ::core::option::Option::Some(#bolero_closure_pat) =
                        ValueGenerator::generate(&__vcheck_gen, &mut __vcheck_driver)
                    else {
                        return ::verus_spec_check::cov_fuzz::RecordOutcome::Invalid;
                    };
                    #(#pre_state_lets)*
                    #(#recorder_requires_stmts)*
                    #(#pre_call_bindings)*
                    #result_let
                    #(#post_call_bindings)*
                    #(#probe_stmts)*
                    let mut __vcheck_clauses =
                        ::verus_spec_check::cov_fuzz::ClauseMask::new(#n_ens);
                    #(#engagement_stmts)*
                    let _ = &#result_binding;
                    ::verus_spec_check::cov_fuzz::RecordOutcome::Tested {
                        clauses: __vcheck_clauses,
                    }
                },
            );
            __vcheck_recording.unlowerable_clauses =
                ::std::vec![#(#unlowerable_entries),*];
            __vcheck_recording.probes = ::std::vec![#(#probe_results),*];
            __vcheck_recording
        }

        #[test]
        #[cfg_attr(miri, ignore)]
        #[allow(non_snake_case, unused_variables, unused_mut)]
        fn #replay_test_name() {
            use ::verus_spec_check::bolero_generator::ValueGenerator;
            // Compile-time rescue gating keeps the coverage map small enough for llvm-cov export.
            const __VCHECK_RESCUE_SELECTED: bool =
                match ::core::option_env!("VERUS_SPEC_CHECK_COVEXT_RESCUE_SELECTORS") {
                    ::core::option::Option::None => true,
                    ::core::option::Option::Some(list) =>
                        ::verus_spec_check::cov_fuzz::covext_rescue_selector_enabled(
                            list,
                            #compile_selector,
                        ),
                };
            if !__VCHECK_RESCUE_SELECTED {
                return;
            }
            // Selected runs fail closed on artifact errors.
            let __vcheck_genomes = match
                ::verus_spec_check::cov_fuzz::covext_replay_genomes(#target_id)
            {
                ::core::result::Result::Ok(::core::option::Option::Some(genomes)) => genomes,
                ::core::result::Result::Ok(::core::option::Option::None) => return,
                ::core::result::Result::Err(error) => panic!("{error}"),
            };
            let __vcheck_gen = #bolero_generator_expr;
            let __vcheck_opts = ::core::default::Default::default();
            for __vcheck_g in __vcheck_genomes {
                let mut __vcheck_driver =
                    ::verus_spec_check::bolero_generator::driver::ByteSliceDriver::new(
                        &__vcheck_g,
                        &__vcheck_opts,
                    );
                let ::core::option::Option::Some(#bolero_closure_pat) =
                    ValueGenerator::generate(&__vcheck_gen, &mut __vcheck_driver)
                else {
                    panic!("cov_fuzz replay drift: recorded genome no longer decodes");
                };
                #(#pre_state_lets)*
                #(#replay_requires_stmts)*
                #(#pre_call_bindings)*
                #result_let
                #(#post_call_bindings)*
                let _ = &#result_binding;
            }
            ::verus_spec_check::cov_fuzz::covext_mark_replay_complete(#target_id)
                .unwrap_or_else(|error| panic!("{error}"));
        }
    }
}

fn engagement_antecedent(clause: &Expr) -> Result<Option<Expr>, &'static str> {
    match implication_antecedent_conj(clause) {
        Some(antecedent) if contains_quantifier(&antecedent) => {
            Err(INLINE_QUANTIFIER_ENGAGEMENT_REASON)
        }
        other => Ok(other),
    }
}

/// Antecedents of `A ==> B ==> C` as `A && B`, `None` if not an implication; must run before lowering erases `==>`.
fn implication_antecedent_conj(clause: &Expr) -> Option<Expr> {
    // Missing the Group case would over-report coverage.
    fn unparen(mut e: &Expr) -> &Expr {
        loop {
            match e {
                Expr::Paren(p) => e = &p.expr,
                Expr::Group(g) => e = &g.expr,
                _ => return e,
            }
        }
    }
    let mut antes: Vec<Expr> = Vec::new();
    let mut cur = unparen(clause);
    loop {
        match cur {
            Expr::Binary(b) if matches!(b.op, verus_syn::BinOp::Imply(_)) => {
                antes.push((*b.left).clone());
                cur = unparen(&b.right);
            }
            Expr::Binary(b) if matches!(b.op, verus_syn::BinOp::Exply(_)) => {
                antes.push((*b.right).clone());
                cur = unparen(&b.left);
            }
            _ => break,
        }
    }
    let mut antes = antes.into_iter();
    let first = antes.next()?;
    Some(antes.fold(first, |conj, a| {
        verus_syn::parse_quote! { (#conj) && (#a) }
    }))
}

pub fn extract_strategy_expr(decl: &TokenStream2) -> TokenStream2 {
    let mut iter = decl.clone().into_iter();
    let mut saw_in = false;
    let mut tail = TokenStream2::new();
    for tt in iter.by_ref() {
        if let proc_macro2::TokenTree::Ident(id) = &tt {
            if id == "in" {
                saw_in = true;
                break;
            }
        }
    }
    if !saw_in {
        return decl.clone();
    }
    for tt in iter {
        tail.extend(std::iter::once(tt));
    }
    tail
}

/// Hygienic rename, since `exec_spec` companions name their own return `res`.
pub fn rename_ident_in_expr(expr: &mut Expr, from: &str, to: &Ident) {
    struct R<'a> {
        from: &'a str,
        to: &'a Ident,
    }
    impl<'a> VisitMut for R<'a> {
        fn visit_expr_path_mut(&mut self, p: &mut ExprPath) {
            for seg in p.path.segments.iter_mut() {
                if seg.ident == self.from {
                    seg.ident = self.to.clone();
                }
            }
            verus_syn::visit_mut::visit_expr_path_mut(self, p);
        }
    }
    let mut r = R { from, to };
    r.visit_expr_mut(expr);
}

pub fn collect_old_call_params(expr: &Expr) -> Vec<String> {
    struct F {
        names: Vec<String>,
    }
    impl<'a> Visit<'a> for F {
        fn visit_expr_call(&mut self, c: &'a ExprCall) {
            if let Expr::Path(p) = c.func.as_ref() {
                if p.path.is_ident("old") && c.args.len() == 1 {
                    if let Some(name) = ident_of_expr(&c.args[0]) {
                        if !self.names.contains(&name) {
                            self.names.push(name);
                        }
                    }
                }
            }
            verus_syn::visit::visit_expr_call(self, c);
        }
    }
    let mut f = F { names: Vec::new() };
    f.visit_expr(expr);
    f.names
}

pub fn rewrite_old_call_to_ident(expr: &mut Expr, param: &str, alias: &Ident) {
    struct R<'a> {
        param: &'a str,
        alias: &'a Ident,
    }
    impl<'a> VisitMut for R<'a> {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            if let Expr::Call(c) = e {
                if let Expr::Path(p) = c.func.as_ref() {
                    if p.path.is_ident("old")
                        && c.args.len() == 1
                        && ident_of_expr(&c.args[0]).as_deref() == Some(self.param)
                    {
                        let alias = self.alias;
                        *e = verus_syn::parse_quote! { #alias };
                        return;
                    }
                }
            }
            verus_syn::visit_mut::visit_expr_mut(self, e);
        }
    }
    let mut r = R { param, alias };
    r.visit_expr_mut(expr);
}

pub fn replace_self_with_ident(expr: &mut Expr, replacement: &Ident) {
    struct R<'a> {
        replacement: &'a Ident,
    }
    impl<'a> VisitMut for R<'a> {
        fn visit_expr_path_mut(&mut self, p: &mut ExprPath) {
            for seg in p.path.segments.iter_mut() {
                if seg.ident == "self" {
                    seg.ident = self.replacement.clone();
                }
            }
            verus_syn::visit_mut::visit_expr_path_mut(self, p);
        }
    }
    let mut r = R { replacement };
    r.visit_expr_mut(expr);
}

pub(crate) struct FuzzModeHarnessInputs<'a> {
    pub target: &'a ContractTarget,
    pub fn_name: &'a Ident,
    pub vcheck_fn_name: &'a Ident,
    pub miri_ignore_attr: &'a TokenStream2,
    pub bolero_check_body: &'a TokenStream2,
    pub bolero_generator_expr: &'a TokenStream2,
    pub bolero_closure_pat: &'a TokenStream2,
    pub rewritten_requires: &'a [TokenStream2],
    pub rewritten_ensures: &'a [TokenStream2],
    /// So failure reports show the user's own clause text.
    pub ensures_src_for_audit: &'a [Expr],
    pub uses_real: bool,
    pub pre_state_lets: &'a [TokenStream2],
    pub pre_call_bindings: &'a [TokenStream2],
    pub post_call_bindings: &'a [TokenStream2],
    pub real_call_args: &'a [TokenStream2],
    pub return_shape: &'a ReturnShape,
    pub result_binding: &'a Ident,
}

/// `mode = "fuzz"` test: bolero `check!()` under engine cfgs, else an in-process coverage-guided loop over an instrumented twin.
pub(crate) fn emit_fuzz_mode_harness(inputs: FuzzModeHarnessInputs<'_>) -> TokenStream2 {
    let FuzzModeHarnessInputs {
        target,
        fn_name,
        vcheck_fn_name,
        miri_ignore_attr,
        bolero_check_body,
        bolero_generator_expr,
        bolero_closure_pat,
        rewritten_requires,
        rewritten_ensures,
        ensures_src_for_audit,
        uses_real,
        pre_state_lets,
        pre_call_bindings,
        post_call_bindings,
        real_call_args,
        return_shape,
        result_binding,
    } = inputs;

    const PER_FN_MAX_BRANCHES: usize = 128;

    let name_suffix = match target {
        ContractTarget::Method { self_ty, .. } => format!("{}_{}", self_ty, fn_name),
        ContractTarget::FreeFn { .. } => fn_name.to_string(),
    };
    let twin_ident = format_ident!("__vcheck_fuzz_fn_{}", name_suffix);
    let marker_ident = format_ident!("__vcheck_fuzzmark_{}", name_suffix);
    let hits_ident = format_ident!("__VCHECK_FUZZ_HITS_{}", name_suffix);
    let false_const_ident = format_ident!("__VCHECK_FUZZ_FALSE_{}", name_suffix);

    let (sites, instrumented_body, _hit_cap) = match target {
        ContractTarget::FreeFn { item_fn, .. } => crate::vcheck_instrument::instrument_branches(
            item_fn.block.as_ref(),
            &marker_ident,
            PER_FN_MAX_BRANCHES,
        ),
        ContractTarget::Method { method, .. } => crate::vcheck_instrument::instrument_branches(
            &method.block,
            &marker_ident,
            PER_FN_MAX_BRANCHES,
        ),
    };
    let n_sites = sites.len();
    let twin_ts = match target {
        ContractTarget::FreeFn { item_fn, .. } => {
            emit_mutant_fn_freefn(item_fn, &twin_ident, &instrumented_body)
        }
        ContractTarget::Method {
            self_ty, method, ..
        } => emit_mutant_fn_method(self_ty, method, &twin_ident, &instrumented_body),
    };

    let n_req = rewritten_requires.len();
    let fuzz_requires_stmts: Vec<TokenStream2> = rewritten_requires
        .iter()
        .enumerate()
        .map(|(j, r)| {
            if uses_real {
                quote! {{
                    ::verus_spec_check::__vcheck_real::reset_defined();
                    let __vcheck_req = { #r };
                    if ::verus_spec_check::__vcheck_real::is_defined() && __vcheck_req {
                        __VCHECK_FUZZ_GUIDE[#j].store(
                            true, ::core::sync::atomic::Ordering::Relaxed);
                    } else {
                        return ::verus_spec_check::cov_fuzz::ContractExec::Skipped;
                    }
                }}
            } else {
                quote! {
                    if { #r } {
                        __VCHECK_FUZZ_GUIDE[#j].store(
                            true, ::core::sync::atomic::Ordering::Relaxed);
                    } else {
                        return ::verus_spec_check::cov_fuzz::ContractExec::Skipped;
                    }
                }
            }
        })
        .collect();

    let fuzz_ensures_stmts: Vec<TokenStream2> = rewritten_ensures
        .iter()
        .zip(ensures_src_for_audit.iter())
        .map(|(e, src)| {
            let clause_txt = format!("ensures clause failed: `{}`", quote!(#src));
            if uses_real {
                quote! {{
                    ::verus_spec_check::__vcheck_real::reset_defined();
                    let __vcheck_ens = { #e };
                    if ::verus_spec_check::__vcheck_real::is_defined() && !__vcheck_ens {
                        return ::verus_spec_check::cov_fuzz::ContractExec::Failed(#clause_txt);
                    }
                }}
            } else {
                quote! {
                    if !(#e) {
                        return ::verus_spec_check::cov_fuzz::ContractExec::Failed(#clause_txt);
                    }
                }
            }
        })
        .collect();

    let fuzz_call = quote! { #twin_ident(#(#real_call_args),*) };
    let fuzz_return_snapshot = mutable_return_snapshot_let(return_shape, result_binding);
    let fuzz_result_let = match return_shape {
        ReturnShape::Unit => quote! {
            #fuzz_call;
            let #result_binding: () = ();
            let _ = &#result_binding;
        },
        _ => quote! {
            let #result_binding = #fuzz_call;
            #fuzz_return_snapshot
        },
    };

    let fn_name_str = match target {
        ContractTarget::Method { self_ty, .. } => format!("{}::{}", self_ty, fn_name),
        ContractTarget::FreeFn { .. } => fn_name.to_string(),
    };

    quote_spanned! { fn_name.span() =>
        // Const-item repetition: AtomicBool isn't Copy.
        #[allow(clippy::declare_interior_mutable_const)]
        const #false_const_ident: ::core::sync::atomic::AtomicBool =
            ::core::sync::atomic::AtomicBool::new(false);
        static #hits_ident: [::core::sync::atomic::AtomicBool; #n_sites] =
            [#false_const_ident; #n_sites];
        #[allow(non_snake_case, dead_code)]
        pub(super) fn #marker_ident(__vcheck_i: usize) {
            if let ::core::option::Option::Some(__vcheck_b) = #hits_ident.get(__vcheck_i) {
                __vcheck_b.store(true, ::core::sync::atomic::Ordering::Relaxed);
            }
        }
        #twin_ts

        #[test]
        #[allow(unexpected_cfgs)]
        #miri_ignore_attr
        fn #vcheck_fn_name() {
            // Exactly the cfgs bolero's dispatch keys on.
            #[cfg(any(
                fuzzing_libfuzzer,
                fuzzing_afl,
                fuzzing_honggfuzz,
                fuzzing_random,
                kani
            ))]
            {
                #bolero_check_body
            }
            #[cfg(not(any(
                fuzzing_libfuzzer,
                fuzzing_afl,
                fuzzing_honggfuzz,
                fuzzing_random,
                kani
            )))]
            {
                use ::verus_spec_check::bolero_generator::ValueGenerator;
                #[allow(clippy::declare_interior_mutable_const)]
                const __VCHECK_FUZZ_FALSE: ::core::sync::atomic::AtomicBool =
                    ::core::sync::atomic::AtomicBool::new(false);
                static __VCHECK_FUZZ_GUIDE:
                    [::core::sync::atomic::AtomicBool; #n_req] =
                    [__VCHECK_FUZZ_FALSE; #n_req];
                let __vcheck_gen = #bolero_generator_expr;
                let __vcheck_opts = ::core::default::Default::default();
                let mut __vcheck_exec = |__vcheck_bytes: &[u8]|
                    -> ::verus_spec_check::cov_fuzz::ContractExec
                {
                    let mut __vcheck_driver =
                        ::verus_spec_check::bolero_generator::driver::ByteSliceDriver::new(
                            __vcheck_bytes,
                            &__vcheck_opts,
                        );
                    let ::core::option::Option::Some(#bolero_closure_pat) =
                        ValueGenerator::generate(&__vcheck_gen, &mut __vcheck_driver)
                    else {
                        return ::verus_spec_check::cov_fuzz::ContractExec::Invalid;
                    };
                    #(#pre_state_lets)*
                    #(#fuzz_requires_stmts)*
                    #(#pre_call_bindings)*
                    #fuzz_result_let
                    #(#post_call_bindings)*
                    let _ = &#result_binding;
                    #(#fuzz_ensures_stmts)*
                    ::verus_spec_check::cov_fuzz::ContractExec::Tested
                };
                match ::verus_spec_check::cov_fuzz::guided_contract_loop(
                    &[&#hits_ident[..], &__VCHECK_FUZZ_GUIDE[..]],
                    &mut __vcheck_exec,
                ) {
                    ::verus_spec_check::cov_fuzz::ContractVerdict::Passed(__vcheck_stats) => {
                        // Every input rejected means the contract was never evaluated.
                        ::core::assert!(
                            !(__vcheck_stats.tested == 0 && __vcheck_stats.executions > 0),
                            "verus_spec_check: vacuous fuzz harness: no sampled input ever \
    reached the contract check ({} skipped by `requires`, {} undecodable). Narrow the \
    input generator or weaken the precondition.",
                            __vcheck_stats.skipped,
                            __vcheck_stats.invalid
                        );
                    }
                    ::verus_spec_check::cov_fuzz::ContractVerdict::Failed {
                        genome: __vcheck_genome,
                        failure: __vcheck_failure,
                        stats: __vcheck_stats,
                    } => {
                        let mut __vcheck_driver =
                            ::verus_spec_check::bolero_generator::driver::ByteSliceDriver::new(
                                &__vcheck_genome,
                                &__vcheck_opts,
                            );
                        let __vcheck_decoded =
                            ValueGenerator::generate(&__vcheck_gen, &mut __vcheck_driver);
                        ::core::panic!(
                            "verus_spec_check: `mode = \"fuzz\"` found a contract violation \
    in `{}`\n  failure: {}\n  input:   {:?}\n  after {} executions ({} tested); the run \
    is deterministic — set VERUS_SPEC_CHECK_FUZZ_SEED to vary the search, \
    VERUS_SPEC_CHECK_FUZZ_BUDGET to extend it",
                            #fn_name_str,
                            __vcheck_failure,
                            __vcheck_decoded,
                            __vcheck_stats.executions,
                            __vcheck_stats.tested
                        );
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod engagement_tests {
    use super::*;

    fn implication(left: Expr, right: Expr) -> Expr {
        Expr::Binary(verus_syn::ExprBinary {
            attrs: Vec::new(),
            left: Box::new(left),
            op: verus_syn::BinOp::Imply(Default::default()),
            right: Box::new(right),
        })
    }

    #[test]
    fn inline_quantified_antecedent_is_unlowerable_not_always() {
        let closure: Expr = verus_syn::parse_quote! { |i: u8| i == i };
        let quantified = Expr::Unary(verus_syn::ExprUnary {
            attrs: Vec::new(),
            op: verus_syn::UnOp::Forall(Default::default()),
            expr: Box::new(closure),
        });
        let clause = implication(quantified, verus_syn::parse_quote! { true });
        assert_eq!(
            engagement_antecedent(&clause),
            Err(INLINE_QUANTIFIER_ENGAGEMENT_REASON)
        );
    }

    #[test]
    fn ordinary_implication_and_unconditional_clause_remain_distinct() {
        let implication = implication(
            verus_syn::parse_quote! { x > 0 },
            verus_syn::parse_quote! { true },
        );
        let unconditional: Expr = verus_syn::parse_quote! { x == x };
        assert!(matches!(engagement_antecedent(&implication), Ok(Some(_))));
        assert!(matches!(engagement_antecedent(&unconditional), Ok(None)));
    }
}
