//! Lifting of inline `forall`/`exists` quantifiers in contract clauses.

use super::*;

/// Lowers `contains`-guarded quantifiers over sampled predicates to `.iter().cloned().all/any` scans.
pub fn rewrite_pred_bounded_quantifiers(expr: &mut Expr, sampled_pred_idents: &HashSet<String>) {
    use verus_syn::{visit_mut, BinOp};
    struct R<'a> {
        preds: &'a HashSet<String>,
    }
    impl<'a> R<'a> {
        fn mentions_pred(&self, e: &Expr) -> bool {
            let toks = quote! { #e }.to_string();
            self.preds.iter().any(|p| {
                toks.split(|c: char| !c.is_alphanumeric() && c != '_')
                    .any(|w| w == p)
            })
        }
    }
    impl<'a> VisitMut for R<'a> {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            // recurse first so nested quantifiers rewrite inside-out
            visit_mut::visit_expr_mut(self, e);
            if let Expr::MethodCall(mc) = e {
                let m = mc.method.to_string();
                if (m == "all" || m == "any") && mc.args.len() == 1 {
                    if let Expr::Closure(cl) = &mc.args[0] {
                        if cl.inputs.len() == 1 && self.mentions_pred(&cl.body) {
                            let binder = cl.inputs[0].clone();
                            let mut body = (*cl.body).clone();
                            strip_trigger_attrs(&mut body);
                            let mut recv = (*mc.receiver).clone();
                            strip_trigger_attrs(&mut recv);
                            let method: Ident = format_ident!("{}", m);
                            *e = verus_syn::parse_quote! {
                                (#recv).iter().cloned().#method(|#binder| #body)
                            };
                            return;
                        }
                    }
                }
            }
            let Expr::Unary(u) = e else { return };
            let is_forall = matches!(u.op, UnOp::Forall(..));
            let is_exists = matches!(u.op, UnOp::Exists(..));
            if !is_forall && !is_exists {
                return;
            }
            let Expr::Closure(closure) = u.expr.as_ref() else {
                return;
            };
            if closure.inputs.len() != 1 {
                return;
            }
            let binder = closure.inputs[0].clone();
            let binder_ident = match &binder.pat {
                verus_syn::Pat::Type(pt) => match pt.pat.as_ref() {
                    verus_syn::Pat::Ident(pi) => pi.ident.to_string(),
                    _ => return,
                },
                verus_syn::Pat::Ident(pi) => pi.ident.to_string(),
                _ => return,
            };
            if !self.mentions_pred(&closure.body) {
                return;
            }
            let mut body: &Expr = &closure.body;
            loop {
                match body {
                    Expr::Paren(p) => body = &p.expr,
                    Expr::Group(g) => body = &g.expr,
                    _ => break,
                }
            }
            let Expr::Binary(bin) = body else { return };
            let op_ok = (is_forall && matches!(bin.op, BinOp::Imply(_)))
                || (is_exists && matches!(bin.op, BinOp::And(_)));
            if !op_ok {
                return;
            }
            let mut guard: &Expr = &bin.left;
            loop {
                match guard {
                    Expr::Paren(p) => guard = &p.expr,
                    Expr::Group(g) => guard = &g.expr,
                    _ => break,
                }
            }
            let Expr::MethodCall(mc) = guard else { return };
            if mc.method != "contains" || mc.args.len() != 1 {
                return;
            }
            let Some(arg_name) = ident_of_expr(&mc.args[0]) else {
                return;
            };
            if arg_name != binder_ident {
                return;
            }
            let seq_expr = (*mc.receiver).clone();
            let mut rest = (*bin.right).clone();
            strip_trigger_attrs(&mut rest);
            let mut seq_expr = seq_expr;
            strip_trigger_attrs(&mut seq_expr);
            let method: Ident = if is_forall {
                format_ident!("all")
            } else {
                format_ident!("any")
            };
            *e = verus_syn::parse_quote! {
                (#seq_expr).iter().cloned().#method(|#binder| #rest)
            };
        }
    }
    let mut r = R {
        preds: sampled_pred_idents,
    };
    r.visit_expr_mut(expr);
}

/// SMT trigger annotations don't compile in the runtime harness.
pub fn strip_trigger_attrs(expr: &mut Expr) {
    use verus_syn::visit_mut;
    struct S;
    impl VisitMut for S {
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            if let Some(attrs) = expr_attrs_mut(e) {
                attrs.retain(|a| {
                    let name = a.path().segments.last().map(|s| s.ident.to_string());
                    !matches!(name.as_deref(), Some("trigger") | Some("auto"))
                });
            }
            visit_mut::visit_expr_mut(self, e);
        }
    }
    S.visit_expr_mut(expr);
}

pub fn expr_attrs_mut(e: &mut Expr) -> Option<&mut Vec<verus_syn::Attribute>> {
    match e {
        Expr::MethodCall(x) => Some(&mut x.attrs),
        Expr::Call(x) => Some(&mut x.attrs),
        Expr::Binary(x) => Some(&mut x.attrs),
        Expr::Unary(x) => Some(&mut x.attrs),
        Expr::Paren(x) => Some(&mut x.attrs),
        Expr::Path(x) => Some(&mut x.attrs),
        Expr::Field(x) => Some(&mut x.attrs),
        Expr::Index(x) => Some(&mut x.attrs),
        Expr::View(x) => Some(&mut x.attrs),
        _ => None,
    }
}

pub fn contains_quantifier(expr: &Expr) -> bool {
    struct QFinder {
        found: bool,
    }
    impl<'a> Visit<'a> for QFinder {
        fn visit_expr_unary(&mut self, e: &'a ExprUnary) {
            if matches!(e.op, UnOp::Forall(..) | UnOp::Exists(..)) {
                self.found = true;
                return;
            }
            verus_syn::visit::visit_expr_unary(self, e);
        }
    }
    let mut f = QFinder { found: false };
    f.visit_expr(expr);
    f.found
}

/// Best effort: unsure idents count as free (worst case an unused param).
pub fn collect_free_idents(expr: &Expr, exclude_built_ins: bool) -> Vec<String> {
    struct Collector {
        bound: Vec<String>,
        free: Vec<String>,
        exclude_built_ins: bool,
    }
    impl Collector {
        fn is_built_in(&self, name: &str) -> bool {
            matches!(name, "true" | "false" | "Some" | "None" | "Ok" | "Err")
        }
    }
    impl<'a> Visit<'a> for Collector {
        fn visit_expr_closure(&mut self, c: &'a verus_syn::ExprClosure) {
            let snapshot = self.bound.len();
            for input in &c.inputs {
                collect_pat_binders(&input.pat, &mut self.bound);
            }
            verus_syn::visit::visit_expr(self, &c.body);
            self.bound.truncate(snapshot);
        }
        fn visit_expr_path(&mut self, p: &'a ExprPath) {
            if p.qself.is_none()
                && p.path.segments.len() == 1
                && matches!(p.path.segments[0].arguments, PathArguments::None)
            {
                let name = p.path.segments[0].ident.to_string();
                if !self.bound.contains(&name) {
                    if !(self.exclude_built_ins && self.is_built_in(&name)) {
                        if !self.free.contains(&name) {
                            self.free.push(name);
                        }
                    }
                }
            }
            verus_syn::visit::visit_expr_path(self, p);
        }
        fn visit_local(&mut self, l: &'a verus_syn::Local) {
            // init is visited in the old scope, before binding
            if let Some(init) = &l.init {
                verus_syn::visit::visit_expr(self, &init.expr);
            }
            collect_pat_binders(&l.pat, &mut self.bound);
        }
    }

    fn collect_pat_binders(pat: &Pat, bound: &mut Vec<String>) {
        match pat {
            Pat::Ident(pi) => bound.push(pi.ident.to_string()),
            Pat::Type(pt) => collect_pat_binders(&pt.pat, bound),
            Pat::Tuple(t) => {
                for p in &t.elems {
                    collect_pat_binders(p, bound);
                }
            }
            Pat::TupleStruct(ts) => {
                for p in &ts.elems {
                    collect_pat_binders(p, bound);
                }
            }
            Pat::Struct(s) => {
                for f in &s.fields {
                    collect_pat_binders(&f.pat, bound);
                }
            }
            _ => {}
        }
    }

    let mut c = Collector {
        bound: vec![],
        free: vec![],
        exclude_built_ins,
    };
    c.visit_expr(expr);
    c.free
}

/// Exec-side methods (exec_spec.rs list plus deep_view), not user spec fns.
pub fn is_known_runtime_method(name: &str) -> bool {
    matches!(
        name,
        "deep_view"
            | "len"
            | "dom"
            | "index"
            | "drop_first"
            | "drop_last"
            | "add"
            | "push"
            | "update"
            | "subrange"
            | "to_multiset"
            | "take"
            | "skip"
            | "last"
            | "first"
            | "count"
            | "is_prefix_of"
            | "is_suffix_of"
            | "contains"
            | "contains_key"
            | "get"
            | "index_of"
            | "index_of_first"
            | "index_of_last"
            | "insert"
            | "remove"
            | "intersect"
            | "union"
            | "difference"
            | "sub"
            | "unwrap"
            | "as_slice"
            | "clone"
    )
}

/// Only closure param types change, since exec_spec rejects `int`/`nat` quantifier binders.
pub fn rewrite_int_nat_in_quantifiers(expr: &mut Expr) {
    struct R;
    impl VisitMut for R {
        fn visit_expr_closure_mut(&mut self, c: &mut verus_syn::ExprClosure) {
            for input in c.inputs.iter_mut() {
                rewrite_pat_int_nat(&mut input.pat);
            }
            verus_syn::visit_mut::visit_expr_closure_mut(self, c);
        }
    }
    fn rewrite_pat_int_nat(pat: &mut verus_syn::Pat) {
        if let verus_syn::Pat::Type(pt) = pat {
            replace_int_nat_in_type(&mut pt.ty);
        }
    }
    fn replace_int_nat_in_type(ty: &mut Type) {
        if let Type::Path(tp) = ty {
            if tp.qself.is_none() && tp.path.segments.len() == 1 {
                let name = tp.path.segments[0].ident.to_string();
                if name == "int" {
                    *ty = verus_syn::parse_quote! { i64 };
                    return;
                }
                if name == "nat" {
                    *ty = verus_syn::parse_quote! { u64 };
                    return;
                }
            }
        }
    }
    R.visit_expr_mut(expr);
}

/// Lifts a quantified clause into `spec fn __vcheck_clause_<n>` and returns the fn plus its call.
pub fn lift_quantified_clause(
    clause: &Expr,
    exec_fn_name: &Ident,
    counter: &mut u64,
    param_specs: &[(Ident, TokenStream2)], // (name, spec_type) for each fn param
    return_ident: Option<&Ident>,
    return_shape: &ReturnShape,
) -> Result<(TokenStream2, TokenStream2), Error> {
    let clause_src = clause;
    let id = *counter;
    *counter += 1;
    let synth_name = format_ident!("__vcheck_clause_{}_{}", exec_fn_name, id);

    let mut clause = clause.clone();
    rewrite_int_nat_in_quantifiers(&mut clause);

    // exec_spec names its own return `res`, so a `res` binder would collide
    let ret_alias = format_ident!("__vcheck_ret_val");
    if let Some(ri) = return_ident {
        rename_ident_in_expr(&mut clause, &ri.to_string(), &ret_alias);
    }

    // a pure spec fn can't recover `&mut` pre-state, so `old(p)` becomes its own param
    let old_param_names = collect_old_call_params(&clause);
    let mut old_aliases: Vec<(String, Ident, TokenStream2)> = Vec::new();
    for name in &old_param_names {
        if let Some((orig, spec_ty)) = param_specs.iter().find(|(p, _)| &p.to_string() == name) {
            let alias = format_ident!("__vcheck_old_{}", name);
            rewrite_old_call_to_ident(&mut clause, name, &alias);
            old_aliases.push((alias.to_string(), orig.clone(), spec_ty.clone()));
        }
    }

    let mut record_roots: HashMap<String, (String, TokenStream2)> = HashMap::new();
    for (id, spec_ty) in param_specs {
        let ty_name = spec_ty.to_string();
        if is_exec_record(&ty_name) {
            record_roots.insert(id.to_string(), (ty_name, quote! { #id }));
        }
    }
    for (alias, orig, spec_ty) in &old_aliases {
        let ty_name = spec_ty.to_string();
        if is_exec_record(&ty_name) {
            record_roots.insert(alias.clone(), (ty_name, quote! { old(#orig) }));
        }
    }
    if let (Some(ri), ReturnShape::OwnedUserType(t) | ReturnShape::RefUserType(t)) =
        (return_ident, return_shape)
    {
        if is_exec_record(&t.to_string()) {
            record_roots.insert(ret_alias.to_string(), (t.to_string(), quote! { #ri }));
        }
    }

    let mut sig_params: Vec<(Ident, TokenStream2)> = Vec::new();
    let mut call_args: Vec<TokenStream2> = Vec::new();
    if !record_roots.is_empty() {
        let mut aliaser = RecordFieldAliaser {
            roots: &record_roots,
            aliases: Vec::new(),
        };
        aliaser.visit_expr_mut(&mut clause);
        for (alias, spec_ty, call_arg) in aliaser.aliases {
            sig_params.push((alias, spec_ty));
            call_args.push(call_arg);
        }
    }

    let free = collect_free_idents(&clause, /*exclude_built_ins=*/ true);
    if let Some(bare) = free.iter().find(|n| record_roots.contains_key(*n)) {
        let shown = bare
            .strip_prefix("__vcheck_old_")
            .map(|p| format!("old({p})"))
            .unwrap_or_else(|| {
                if *bare == ret_alias.to_string() {
                    return_ident.map(|r| r.to_string()).unwrap_or_default()
                } else {
                    bare.clone()
                }
            });
        return Err(Error::new_spanned(
            clause_src,
            format!(
                "verus_spec_check: inside forall/exists, `{shown}` has exec-only fields and can \
                 only be used through field projections such as `{shown}.field@`"
            ),
        ));
    }

    for free_name in &free {
        if let Some((alias, orig, spec_ty)) = old_aliases.iter().find(|(a, _, _)| a == free_name) {
            let alias_id = format_ident!("{}", alias);
            sig_params.push((alias_id, spec_ty.clone()));
            call_args.push(quote! { old(#orig).deep_view() });
            continue;
        }
        if let Some((id, spec_ty)) = param_specs.iter().find(|(p, _)| p == free_name) {
            sig_params.push((id.clone(), spec_ty.clone()));
            // the rewriter later strips `.deep_view()` per param shape
            call_args.push(quote! { #id.deep_view() });
            continue;
        }
        if let Some(ri) = return_ident {
            if free_name == &ret_alias.to_string() {
                let spec_ty = return_shape_to_spec_type(return_shape);
                sig_params.push((ret_alias.clone(), spec_ty));
                call_args.push(quote! { #ri.deep_view() });
                continue;
            }
        }
        // unbound free vars are likely module constants
    }

    let sig_param_decls = sig_params.iter().map(|(n, t)| quote! { #n: #t });

    let body = clause.clone();
    let synth_fn = quote! {
        spec fn #synth_name(#(#sig_param_decls),*) -> bool {
            #body
        }
    };

    let replacement = quote! { #synth_name(#(#call_args),*) };
    Ok((synth_fn, replacement))
}

/// Replaces exec record field chains with fresh alias idents.
struct RecordFieldAliaser<'a> {
    roots: &'a HashMap<String, (String, TokenStream2)>,
    aliases: Vec<(Ident, TokenStream2, TokenStream2)>,
}

impl<'a> RecordFieldAliaser<'a> {
    fn record_place(&self, e: &Expr) -> Option<(String, TokenStream2)> {
        match e {
            Expr::Paren(p) => self.record_place(&p.expr),
            Expr::Field(_) => {
                let (field_ty, cs) = self.field_chain(e)?;
                let user = exec_field_user_type(&field_ty)?.to_string();
                is_exec_record(&user).then_some((user, cs))
            }
            _ => self.roots.get(&ident_of_expr(e)?).cloned(),
        }
    }

    fn field_chain(&self, e: &Expr) -> Option<(Type, TokenStream2)> {
        let Expr::Field(f) = e else { return None };
        let (record, base_cs) = self.record_place(&f.base)?;
        let field_ty = exec_record_field_type(&record, &f.member)?;
        let member = &f.member;
        Some((field_ty, quote! { #base_cs.#member }))
    }

    fn alias_for(&mut self, field_ty: &Type, cs: TokenStream2) -> Option<Ident> {
        let spec_ty = exec_field_spec_type(field_ty)?;
        let call_arg = quote! { #cs.deep_view() };
        let key = call_arg.to_string();
        if let Some((a, _, _)) = self.aliases.iter().find(|(_, _, arg)| arg.to_string() == key) {
            return Some(a.clone());
        }
        let alias = format_ident!("__vcheck_fv_{}", self.aliases.len());
        self.aliases.push((alias.clone(), spec_ty, call_arg));
        Some(alias)
    }
}

impl<'a> VisitMut for RecordFieldAliaser<'a> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        let place = match e {
            Expr::View(v) => Some((*v.expr).clone()),
            Expr::MethodCall(mc)
                if (mc.method == "view" || mc.method == "deep_view") && mc.args.is_empty() =>
            {
                Some((*mc.receiver).clone())
            }
            Expr::Field(_) => Some(e.clone()),
            _ => None,
        };
        if let Some(place) = place {
            if let Some((field_ty, cs)) = self.field_chain(&place) {
                let nested_record = exec_field_user_type(&field_ty)
                    .is_some_and(|u| is_exec_record(&u.to_string()));
                if !nested_record {
                    if let Some(alias) = self.alias_for(&field_ty, cs) {
                        *e = verus_syn::parse_quote! { #alias };
                        return;
                    }
                }
            }
        }
        verus_syn::visit_mut::visit_expr_mut(self, e);
    }
}

pub fn return_shape_to_spec_type(shape: &ReturnShape) -> TokenStream2 {
    match shape {
        ReturnShape::Unit => quote! { () },
        ReturnShape::Primitive => quote! { _ }, // shouldn't happen in practice
        ReturnShape::OwnedVec(e)
        | ReturnShape::RefSlice(e)
        | ReturnShape::MutRefSlice(e)
        | ReturnShape::OwnedVecDeque(e) => {
            let inner = e.spec_type();
            quote! { Seq<#inner> }
        }
        ReturnShape::OwnedArray(e)
        | ReturnShape::RefArray(e)
        | ReturnShape::MutRefArray(e) => {
            let inner = e.spec_type();
            quote! { Seq<#inner> }
        }
        ReturnShape::OwnedOption(e) => {
            let inner = e.spec_type();
            quote! { Option<#inner> }
        }
        ReturnShape::OwnedResult(t, e) => {
            let tt = t.spec_type();
            let et = e.spec_type();
            quote! { Result<#tt, #et> }
        }
        ReturnShape::OwnedHashMap => quote! { Map<_, _> },
        ReturnShape::OwnedHashSet => quote! { Set<_> },
        ReturnShape::OwnedBTreeMap => quote! { Map<_, _> },
        ReturnShape::OwnedBTreeSet => quote! { Set<_> },
        ReturnShape::OwnedMultiset => quote! { Multiset<_> },
        ReturnShape::OwnedUserType(n) | ReturnShape::RefUserType(n) => quote! { #n },
        ReturnShape::RefPrimitive(t) => quote! { #t },
        ReturnShape::RefStr | ReturnShape::OwnedString => quote! { Seq<char> },
        ReturnShape::OwnedOrdering => quote! { ::core::cmp::Ordering },
        ReturnShape::OwnedOptionOrdering => quote! { Option<::core::cmp::Ordering> },
        ReturnShape::OpaqueConcretize(_) => quote! { int },
        ReturnShape::Tuple2(_, _) => quote! { (_, _) },
        ReturnShape::Iter => quote! { (int, Seq<_>) },
    }
}
