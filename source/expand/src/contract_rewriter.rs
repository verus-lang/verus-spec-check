//! Rewrites `requires`/`ensures` exprs into runtime Rust: strips views, renames spec fns,
//! and lowers `int`/`nat`/`real` to runtime helpers.

use super::*;

/// Routes `Map`/`Set` view ops to map/set companions instead of the `Seq` lowering.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum MapSetKind {
    Map,
    Set,
}

/// Per-harness lookup tables the rewriter consults, keyed by ident name.
#[derive(Default)]
pub struct ClauseTables {
    /// For `&mut` params this is the post-call view; see `pre_view_for`.
    pub param_call_form: HashMap<String, TokenStream2>,
    /// Only `&mut` params; otherwise `old(x)` is just `x`.
    pub pre_view_for: HashMap<String, TokenStream2>,
    /// Ident -> user type name, for inserting `ToExecModel::to_exec_model(&x)` conversions.
    pub user_typed_idents: HashMap<String, Ident>,
    /// Owned idents passed to spec fns that take a borrow, mapped to their borrow form.
    pub auto_borrow_idents: HashMap<String, TokenStream2>,
    /// `#[verifier::when_used_as_spec]` redirects: runtime fn name -> spec fn name.
    pub when_used_as_spec_redirect: HashMap<String, String>,
    pub map_set_shaped_idents: HashMap<String, MapSetKind>,
    /// `call_ensures` on these lowers to `.models(..)`; `call_requires` to `true`.
    pub sampled_pred_idents: HashSet<String>,
    /// Iterators' `remaining()` by receiver ident (`__vcheck_pre_<id>` for `old`); post-call state in ensures.
    pub remaining_form: HashMap<String, TokenStream2>,
}

pub struct ContractRewriter<'a> {
    pub spec_fn_names: &'a HashSet<String>,
    pub tables: &'a ClauseTables,
    pub return_ident: Option<Ident>,
    pub return_shape: ReturnShape,
    /// `let`-bound SpecInt idents, filled by `visit_local_mut`.
    pub spec_int_idents: HashSet<String>,
    /// `let`-bound SpecReal idents, filled by `visit_local_mut`.
    pub spec_real_idents: HashSet<String>,
    /// `external_vcheck_provide!` twins returning `int`/`nat` (companions return `SpecInt`).
    pub int_returning_provided: HashSet<String>,
}

impl<'a> ContractRewriter<'a> {
    pub fn new(
        spec_fn_names: &'a HashSet<String>,
        tables: &'a ClauseTables,
        return_ident: Option<Ident>,
        return_shape: ReturnShape,
    ) -> Self {
        ContractRewriter {
            spec_fn_names,
            tables,
            return_ident,
            return_shape,
            spec_int_idents: HashSet::new(),
            spec_real_idents: HashSet::new(),
            int_returning_provided: int_returning_provided_registry(),
        }
    }

    /// Looks through one `&`/`*`, lowered `@` views, and `old()` snapshots.
    fn resolve_mapset(&self, e: &Expr) -> Option<MapSetKind> {
        let inner: &Expr = match e {
            Expr::Reference(r) => r.expr.as_ref(),
            Expr::Unary(u) if matches!(u.op, UnOp::Deref(_)) => u.expr.as_ref(),
            other => other,
        };
        if let Some(kind) =
            ident_of_expr(inner).and_then(|n| self.tables.map_set_shaped_idents.get(&n).copied())
        {
            return Some(kind);
        }
        self.exec_field_type(inner)
            .and_then(|t| exec_field_mapset_kind(&t))
    }

    /// User type held by a place expression (param, snapshot, return, or record field).
    pub fn place_user_type(&self, e: &Expr) -> Option<Ident> {
        match e {
            Expr::Paren(p) => self.place_user_type(&p.expr),
            Expr::Unary(u) if matches!(u.op, UnOp::Deref(_)) => self.place_user_type(&u.expr),
            Expr::Field(_) => self.exec_field_type(e).and_then(|t| exec_field_user_type(&t)),
            _ => {
                let name = ident_of_expr(e)?;
                let base = name.strip_prefix("__vcheck_pre_").unwrap_or(&name);
                if let Some(t) = self.tables.user_typed_idents.get(base) {
                    return Some(t.clone());
                }
                if self.return_ident.as_ref().is_some_and(|r| *r == name) {
                    if let ReturnShape::OwnedUserType(t) | ReturnShape::RefUserType(t) =
                        &self.return_shape
                    {
                        return Some(t.clone());
                    }
                }
                None
            }
        }
    }

    /// Declared type of `<place>.<field>` when `<place>` is an exec record.
    pub fn exec_field_type(&self, e: &Expr) -> Option<Type> {
        let field = match e {
            Expr::Paren(p) => return self.exec_field_type(&p.expr),
            Expr::Field(f) => f,
            _ => return None,
        };
        let base_ty = self.place_user_type(&field.base)?.to_string();
        if !is_exec_record(&base_ty) {
            return None;
        }
        exec_record_field_type(&base_ty, &field.member)
    }

    /// Borrows `let`-bound SpecInt idents so helpers don't move them (BigInt isn't Copy).
    fn borrow_form_for_spec_int_ident(&self, e: &Expr) -> Expr {
        if let Some(name) = ident_of_expr(e) {
            if self.spec_int_idents.contains(&name) {
                let id = format_ident!("{}", name);
                return verus_syn::parse_quote! { &#id };
            }
        }
        e.clone()
    }

    /// Also counts `let`-bound SpecInt idents and looks through parens, blocks, and if tails.
    pub fn expr_tail_is_vcheck_int(&self, expr: &Expr) -> bool {
        let mut cur = expr;
        loop {
            match cur {
                Expr::Paren(p) => cur = p.expr.as_ref(),
                Expr::Block(b) => match b.block.stmts.last() {
                    Some(verus_syn::Stmt::Expr(e, None)) => cur = e,
                    _ => return false,
                },
                Expr::If(eif) => {
                    let then_has = match eif.then_branch.stmts.last() {
                        Some(verus_syn::Stmt::Expr(e, None)) => self.expr_tail_is_vcheck_int(e),
                        _ => false,
                    };
                    let else_has = match &eif.else_branch {
                        Some((_, e)) => self.expr_tail_is_vcheck_int(e),
                        None => false,
                    };
                    return then_has || else_has;
                }
                Expr::Call(c) => {
                    if let Expr::Path(ExprPath {
                        path, qself: None, ..
                    }) = c.func.as_ref()
                    {
                        if path.segments.len() == 1 {
                            let n = path.segments[0].ident.to_string();
                            if let Some(base) = n.strip_prefix("exec_") {
                                if self.int_returning_provided.contains(base) {
                                    return true;
                                }
                            }
                            if self.int_returning_provided.contains(&n) {
                                return true;
                            }
                        }
                    }
                    return is_call_to_vcheck_int_returning_int(cur);
                }
                // `vcheck_realize()` returns `SpecInt`
                Expr::MethodCall(mc) if mc.method == "vcheck_realize" => return true,
                Expr::Path(ExprPath {
                    path, qself: None, ..
                }) => {
                    if path.leading_colon.is_none()
                        && path.segments.len() == 1
                        && matches!(path.segments[0].arguments, PathArguments::None)
                    {
                        let name = path.segments[0].ident.to_string();
                        return self.spec_int_idents.contains(&name);
                    }
                    return false;
                }
                _ => return false,
            }
        }
    }

    fn expr_tail_is_vcheck_real(&self, expr: &Expr) -> bool {
        let mut cur = expr;
        loop {
            match cur {
                Expr::Paren(p) => cur = p.expr.as_ref(),
                Expr::Block(b) => match b.block.stmts.last() {
                    Some(verus_syn::Stmt::Expr(e, None)) => cur = e,
                    _ => return false,
                },
                Expr::If(eif) => {
                    let then_has = match eif.then_branch.stmts.last() {
                        Some(verus_syn::Stmt::Expr(e, None)) => self.expr_tail_is_vcheck_real(e),
                        _ => false,
                    };
                    let else_has = match &eif.else_branch {
                        Some((_, e)) => self.expr_tail_is_vcheck_real(e),
                        None => false,
                    };
                    return then_has || else_has;
                }
                Expr::Call(_) => return is_call_to_vcheck_real_returning_real(cur),
                Expr::Path(ExprPath {
                    path, qself: None, ..
                }) => {
                    if path.leading_colon.is_none()
                        && path.segments.len() == 1
                        && matches!(path.segments[0].arguments, PathArguments::None)
                    {
                        let name = path.segments[0].ident.to_string();
                        return self.spec_real_idents.contains(&name);
                    }
                    return false;
                }
                _ => return false,
            }
        }
    }

    /// `BigRational` isn't `Copy`, so pass `let`-bound reals by reference.
    fn borrow_form_for_spec_real_ident(&self, e: &Expr) -> Expr {
        if let Some(name) = ident_of_expr(e) {
            if self.spec_real_idents.contains(&name) {
                let id = format_ident!("{}", name);
                return verus_syn::parse_quote! { &#id };
            }
        }
        e.clone()
    }
}

impl<'a> VisitMut for ContractRewriter<'a> {
    fn visit_local_mut(&mut self, local: &mut verus_syn::Local) {
        // recurse first so the init is already lifted when inspected
        verus_syn::visit_mut::visit_local_mut(self, local);
        if let Some(init) = &local.init {
            if self.expr_tail_is_vcheck_int(&init.expr) {
                if let verus_syn::Pat::Ident(pi) = &local.pat {
                    self.spec_int_idents.insert(pi.ident.to_string());
                }
                if let verus_syn::Pat::Type(pt) = &local.pat {
                    if let verus_syn::Pat::Ident(pi) = pt.pat.as_ref() {
                        self.spec_int_idents.insert(pi.ident.to_string());
                    }
                }
            }
            if self.expr_tail_is_vcheck_real(&init.expr) {
                if let verus_syn::Pat::Ident(pi) = &local.pat {
                    self.spec_real_idents.insert(pi.ident.to_string());
                }
                if let verus_syn::Pat::Type(pt) = &local.pat {
                    if let verus_syn::Pat::Ident(pi) = pt.pat.as_ref() {
                        self.spec_real_idents.insert(pi.ident.to_string());
                    }
                }
            }
        }
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        // `real` literals lower to exact `SpecReal` constants (`0.1real` is 1/10, not f64)
        if let Expr::Lit(verus_syn::ExprLit { lit, .. }) = expr {
            let real_digits: Option<String> = match lit {
                verus_syn::Lit::Int(li) if li.suffix() == "real" => {
                    Some(li.base10_digits().to_string())
                }
                verus_syn::Lit::Float(lf) if lf.suffix() == "real" => {
                    Some(lf.base10_digits().to_string())
                }
                _ => None,
            };
            if let Some(digits) = real_digits {
                *expr = verus_syn::parse_quote! {
                    ::verus_spec_check::__vcheck_real::from_str(#digits)
                };
                return;
            }
        }

        // rustc rejects `0nat`/`5int` suffixes; operator lifting promotes to SpecInt as needed
        if let Expr::Lit(verus_syn::ExprLit {
            lit: verus_syn::Lit::Int(li),
            ..
        }) = expr
        {
            let suffix = li.suffix();
            if suffix == "nat" || suffix == "int" {
                let digits = li.base10_digits().to_string();
                let bare = verus_syn::LitInt::new(&digits, li.span());
                *expr = verus_syn::parse_quote! { #bare };
                return;
            }
        }

        // `final(x)` is bare `x`; `old(x)` becomes `__vcheck_pre_x`, resolved via `pre_view_for`
        if let Expr::Final(f) = expr {
            let inner = (*f.arg).clone();
            *expr = inner;
        }
        if let Expr::MethodCall(unref_mc) = expr {
            if unref_mc.method == "unref" && unref_mc.args.is_empty() {
                let receiver = &unref_mc.receiver;
                let new: Expr =
                    verus_syn::parse_quote! { ::verus_spec_check::__vcheck_unref(&#receiver) };
                *expr = new;
            }
        }
        // UFCS `IteratorSpec::f(&x)` is `x.f()`
        if let Expr::Call(call) = expr {
            let segs: Vec<&Ident> = match call.func.as_ref() {
                Expr::Path(p) => p.path.segments.iter().map(|s| &s.ident).collect(),
                _ => Vec::new(),
            };
            if let ([.., tr, method], 1) = (&segs[..], call.args.len()) {
                if *tr == "IteratorSpec" {
                    let recv = match &call.args[0] {
                        Expr::Reference(r) => r.expr.as_ref(),
                        other => other,
                    };
                    let new: Expr = verus_syn::parse_quote! { #recv.#method() };
                    *expr = new;
                }
            }
        }
        // full-key-sequence idiom; audited-unsound specs use it, so lowering exposes counterexamples
        if let Expr::Call(call) = expr {
            if let Expr::Path(ExprPath {
                path, qself: None, ..
            }) = call.func.as_ref()
            {
                let last = path.segments.last().map(|s| s.ident.to_string());
                if matches!(
                    last.as_deref(),
                    Some("into_iter_keys") | Some("into_iter_hash_keys")
                ) && call.args.len() == 1
                {
                    if let Some(name) = old_call_ident_through_wrappers(&call.args[0]) {
                        if let Some(pre) = self.tables.pre_view_for.get(&name) {
                            let p = pre.clone();
                            *expr = verus_syn::parse_quote! { ((#p).1) };
                            return;
                        }
                    }
                }
            }
        }
        if let Expr::Call(call) = expr {
            if let Expr::Path(ExprPath {
                path, qself: None, ..
            }) = call.func.as_ref()
            {
                if path.leading_colon.is_none()
                    && path.segments.len() == 1
                    && path.segments[0].ident == "old"
                    && call.args.len() == 1
                {
                    if let Some(name) = ident_of_expr(&call.args[0]) {
                        if self.tables.pre_view_for.contains_key(&name) {
                            let synth: Ident = format_ident!("__vcheck_pre_{}", name);
                            *expr = verus_syn::parse_quote! { #synth };
                        }
                    }
                }
            }
        }

        // `&&&`/`|||` nested in match/if; lowered before descent so each conjunct gets rewritten
        if let Expr::BigAnd(b) = expr {
            let exprs: Vec<Expr> = b.exprs.iter().map(|e| (*e.expr).clone()).collect();
            *expr = verus_syn::parse_quote! { ( #((#exprs))&&* ) };
        }
        if let Expr::BigOr(b) = expr {
            let exprs: Vec<Expr> = b.exprs.iter().map(|e| (*e.expr).clone()).collect();
            *expr = verus_syn::parse_quote! { ( #((#exprs))||* ) };
        }

        // borrowed `Default` lets inference pick HashMap vs BTreeMap; the generic lowering is an owned HashMap
        if let Expr::Binary(b) = expr {
            use verus_syn::BinOp;
            if matches!(b.op, BinOp::Eq(_) | BinOp::Ne(_)) {
                for side in [b.left.as_mut(), b.right.as_mut()] {
                    if is_map_set_empty_call(side) {
                        *side = verus_syn::parse_quote! {
                            &::core::default::Default::default()
                        };
                    }
                }
            }
        }

        // must run before the recursive descent, or comparison lifting hides the inner `Expr::Binary`
        if let Some(rewritten) = rewrite_chained_compare(expr) {
            *expr = rewritten;
            verus_syn::visit_mut::visit_expr_mut(self, expr);
            return;
        }

        // explicit `as int`/`as nat` operand: compare in SpecInt; must precede recursion, which strips casts
        if let Expr::Binary(b) = expr {
            use verus_syn::BinOp;
            let cmp_helper: Option<&'static str> = match &b.op {
                BinOp::Lt(_) => Some("lt"),
                BinOp::Le(_) => Some("le"),
                BinOp::Gt(_) => Some("gt"),
                BinOp::Ge(_) => Some("ge"),
                BinOp::Eq(_) => Some("eq"),
                BinOp::Ne(_) => Some("ne"),
                _ => None,
            };
            if let Some(h) = cmp_helper {
                let l_inner = spec_int_cast_inner(&b.left);
                let r_inner = spec_int_cast_inner(&b.right);
                if l_inner.is_some() || r_inner.is_some() {
                    let l = l_inner.unwrap_or_else(|| (*b.left).clone());
                    let r = r_inner.unwrap_or_else(|| (*b.right).clone());
                    let h_id = format_ident!("{}", h);
                    *expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_int::#h_id(#l, #r)
                    };
                    verus_syn::visit_mut::visit_expr_mut(self, expr);
                    return;
                }
            }
        }

        // children first; later arms rely on lowered operands
        verus_syn::visit_mut::visit_expr_mut(self, expr);

        // `*old(x)` / `*x` on `&mut` params: the bindings already hold the value
        if let Expr::Unary(u) = expr {
            if matches!(u.op, verus_syn::UnOp::Deref(_)) {
                if let Some(name) = ident_of_expr(&u.expr) {
                    let strip =
                        name.starts_with("__vcheck_pre_") || self.tables.param_call_form.contains_key(&name);
                    if strip {
                        let inner = (*u.expr).clone();
                        *expr = inner;
                    }
                }
            }
        }

        // strip `as int`/`as nat`; operator lifting promotes to SpecInt only when the math needs it
        if let Expr::Cast(cast) = expr {
            let mut ty_ref: &Type = cast.ty.as_ref();
            while let Type::Group(g) = ty_ref {
                ty_ref = g.elem.as_ref();
            }
            if let Type::Path(tp) = ty_ref {
                if tp.qself.is_none()
                    && tp.path.leading_colon.is_none()
                    && tp.path.segments.len() == 1
                {
                    let target = tp.path.segments[0].ident.to_string();
                    // must precede the `int`/`nat` strip
                    if target == "real" {
                        let inner = (*cast.expr).clone();
                        *expr = verus_syn::parse_quote! {
                            ::verus_spec_check::__vcheck_real::cast(#inner)
                        };
                        return;
                    }
                    if target == "int" && self.expr_tail_is_vcheck_real(&cast.expr) {
                        let inner = (*cast.expr).clone();
                        *expr = verus_syn::parse_quote! {
                            ::verus_spec_check::__vcheck_real::floor(#inner)
                        };
                        return;
                    }
                    if target == "nat" || target == "int" {
                        let inner = (*cast.expr).clone();
                        *expr = verus_syn::parse_quote! { (#inner) };
                        return;
                    }
                }
            }
        }

        if let Expr::MethodCall(ExprMethodCall {
            receiver,
            method,
            args,
            ..
        }) = expr
        {
            if method == "floor" && args.is_empty() && self.expr_tail_is_vcheck_real(receiver) {
                let recv = (**receiver).clone();
                *expr = verus_syn::parse_quote! {
                    ::verus_spec_check::__vcheck_real::floor(#recv)
                };
                return;
            }
        }

        let view_receiver: Option<Expr> = match expr {
            Expr::MethodCall(ExprMethodCall {
                receiver,
                method,
                args,
                ..
            }) if (method == "deep_view" || method == "view") && args.is_empty() => {
                Some((**receiver).clone())
            }
            Expr::View(v) => Some((*v.expr).clone()),
            _ => None,
        };
        if let Some(receiver_clone) = view_receiver {
            if let Some(ret_ident) = &self.return_ident {
                if expr_is_ident(&receiver_clone, ret_ident) {
                    *expr = self.rewrite_return_deep_view(ret_ident.clone());
                    return;
                }
                // mutable slice tuple members are rebound to owned Vec snapshots
                if let Expr::Field(field) = &receiver_clone {
                    if expr_is_ident(&field.base, ret_ident) {
                        if let ReturnShape::Tuple2(a, b) = &self.return_shape {
                            let elem = match &field.member {
                                verus_syn::Member::Unnamed(index) if index.index == 0 => {
                                    Some(a.as_ref())
                                }
                                verus_syn::Member::Unnamed(index) if index.index == 1 => {
                                    Some(b.as_ref())
                                }
                                _ => None,
                            };
                            if matches!(
                                elem,
                                Some(ReturnShape::MutRefSlice(_) | ReturnShape::MutRefArray(_))
                            ) {
                                let projection = receiver_clone.clone();
                                *expr = verus_syn::parse_quote! { #projection.as_slice() };
                                return;
                            }
                        }
                    }
                }
            }

            if let Some(name) = ident_of_expr(&receiver_clone) {
                if let Some(stripped) = name.strip_prefix("__vcheck_pre_") {
                    if let Some(pre) = self.tables.pre_view_for.get(stripped) {
                        let p = pre.clone();
                        *expr = verus_syn::parse_quote!( #p );
                        return;
                    }
                }
                if let Some(call_form) = self.tables.param_call_form.get(&name) {
                    let cf = call_form.clone();
                    *expr = verus_syn::parse_quote!( #cf );
                    return;
                }
            }

            // `""@` must match the `&[char]` shape of string param views
            if let Expr::Lit(verus_syn::ExprLit {
                lit: verus_syn::Lit::Str(_),
                ..
            }) = &receiver_clone
            {
                let lit = receiver_clone.clone();
                *expr = verus_syn::parse_quote! {
                    ::verus_spec_check::__vcheck_str_chars(#lit).as_slice()
                };
                return;
            }

            if let Some(field_ty) = self.exec_field_type(&receiver_clone) {
                if let Some(form) = exec_field_view_form(&field_ty, &receiver_clone) {
                    *expr = form;
                    return;
                }
            }

            *expr = receiver_clone;
            return;
        }

        // prophetic `IteratorSpec` fns: every remaining item was produced once the iterator drained
        if let Expr::MethodCall(mc) = expr {
            let remaining =
                ident_of_expr(&mc.receiver).and_then(|r| self.tables.remaining_form.get(&r));
            if let Some(remaining) = remaining {
                let lowered = match mc.method.to_string().as_str() {
                    "remaining" => Some(remaining.clone()),
                    "produces" => {
                        Some(quote! { ::verus_spec_check::__vcheck_iter_produces(#remaining) })
                    }
                    "obeys_prophetic_iter_laws" => Some(quote! { true }),
                    _ => None,
                };
                if let Some(lowered) = lowered {
                    *expr = verus_syn::parse2(lowered).expect("iterator prophecy lowering");
                    return;
                }
            }
        }

        // only for known `&str`/`String` receivers; others fall through to spec-fn renaming
        if let Expr::MethodCall(mc) = expr {
            if mc.method == "spec_bytes" && mc.args.is_empty() {
                if let Some(name) = ident_of_expr(&mc.receiver) {
                    if self.tables.auto_borrow_idents.contains_key(&name)
                        || self.tables.param_call_form.contains_key(&name)
                    {
                        let id = format_ident!("{}", name);
                        *expr = verus_syn::parse_quote! {
                            ::verus_spec_check::__vcheck_str_bytes(&#id)
                        };
                        return;
                    }
                    if let Some(ret) = &self.return_ident {
                        if name == ret.to_string()
                            && matches!(
                                self.return_shape,
                                ReturnShape::RefStr | ReturnShape::OwnedString
                            )
                        {
                            let recv = (*mc.receiver).clone();
                            *expr = verus_syn::parse_quote! {
                                ::verus_spec_check::__vcheck_str_bytes(&#recv)
                            };
                            return;
                        }
                    }
                }
                if let Expr::Field(field) = mc.receiver.as_ref() {
                    if let (Some(base), Some(ret)) =
                        (ident_of_expr(&field.base), &self.return_ident)
                    {
                        if base == ret.to_string() {
                            if let ReturnShape::Tuple2(a, b) = &self.return_shape {
                                let elem = match &field.member {
                                    verus_syn::Member::Unnamed(i) if i.index == 0 => {
                                        Some(a.as_ref())
                                    }
                                    verus_syn::Member::Unnamed(i) if i.index == 1 => {
                                        Some(b.as_ref())
                                    }
                                    _ => None,
                                };
                                if matches!(
                                    elem,
                                    Some(ReturnShape::RefStr | ReturnShape::OwnedString)
                                ) {
                                    let recv = (*mc.receiver).clone();
                                    *expr = verus_syn::parse_quote! {
                                        ::verus_spec_check::__vcheck_str_bytes(&#recv)
                                    };
                                    return;
                                }
                            }
                        }
                    }
                }
            }
        }

        if let Expr::Call(call) = expr {
            if call.args.is_empty() {
                if let Expr::Path(ExprPath {
                    path, qself: None, ..
                }) = call.func.as_ref()
                {
                    let n = path.segments.len();
                    if n >= 2 {
                        let container_seg = &path.segments[n - 2];
                        let method_seg = &path.segments[n - 1];
                        if method_seg.ident == "empty"
                            && matches!(method_seg.arguments, PathArguments::None)
                        {
                            let cname = container_seg.ident.to_string();
                            let args_ts = match &container_seg.arguments {
                                PathArguments::AngleBracketed(ab) => {
                                    let args = &ab.args;
                                    Some(quote! { <#args> })
                                }
                                _ => None,
                            };
                            let lowered: Option<Expr> = match cname.as_str() {
                                "Seq" => Some(if let Some(a) = args_ts {
                                    verus_syn::parse_quote! {
                                        ::std::vec::Vec::#a::new().as_slice()
                                    }
                                } else {
                                    verus_syn::parse_quote! {
                                        ::std::vec::Vec::new().as_slice()
                                    }
                                }),
                                "Map" => Some(if let Some(a) = args_ts {
                                    verus_syn::parse_quote! {
                                        ::std::collections::HashMap::#a::new()
                                    }
                                } else {
                                    verus_syn::parse_quote! {
                                        ::std::collections::HashMap::new()
                                    }
                                }),
                                "Set" => Some(if let Some(a) = args_ts {
                                    verus_syn::parse_quote! {
                                        ::std::collections::HashSet::#a::new()
                                    }
                                } else {
                                    verus_syn::parse_quote! {
                                        ::std::collections::HashSet::new()
                                    }
                                }),
                                _ => None,
                            };
                            if let Some(new) = lowered {
                                *expr = new;
                                return;
                            }
                        }
                    }
                }
            }
        }

        if let Expr::Is(eis) = expr {
            let recv = (*eis.base).clone();
            let recv = match recv {
                Expr::Unary(u) if matches!(u.op, verus_syn::UnOp::Deref(_)) => (*u.expr).clone(),
                other => other,
            };
            let vname = eis.variant_ident.to_string();
            let vid: Ident = format_ident!("{}", vname);
            let new: Expr = match vname.as_str() {
                "Some" => verus_syn::parse_quote! { ::core::matches!(#recv, Some(_)) },
                "None" => verus_syn::parse_quote! { ::core::matches!(#recv, None) },
                "Ok" => verus_syn::parse_quote! { ::core::matches!(#recv, Ok(_)) },
                "Err" => verus_syn::parse_quote! { ::core::matches!(#recv, Err(_)) },
                _ => verus_syn::parse_quote! {
                    ::core::matches!(#recv, #vid { .. } | #vid(..) | #vid)
                },
            };
            *expr = new;
            return;
        }
        if let Expr::IsNot(eis) = expr {
            let recv = (*eis.base).clone();
            let recv = match recv {
                Expr::Unary(u) if matches!(u.op, verus_syn::UnOp::Deref(_)) => (*u.expr).clone(),
                other => other,
            };
            let vname = eis.variant_ident.to_string();
            let vid: Ident = format_ident!("{}", vname);
            let new: Expr = match vname.as_str() {
                "Some" => verus_syn::parse_quote! { !::core::matches!(#recv, Some(_)) },
                "None" => verus_syn::parse_quote! { !::core::matches!(#recv, None) },
                "Ok" => verus_syn::parse_quote! { !::core::matches!(#recv, Ok(_)) },
                "Err" => verus_syn::parse_quote! { !::core::matches!(#recv, Err(_)) },
                _ => verus_syn::parse_quote! {
                    !::core::matches!(#recv, #vid { .. } | #vid(..) | #vid)
                },
            };
            *expr = new;
            return;
        }

        // `x->Variant_<n>`: only field index 0 is supported
        if let Expr::GetField(egf) = expr {
            let recv = (*egf.base).clone();
            let recv = match recv {
                Expr::Unary(u) if matches!(u.op, verus_syn::UnOp::Deref(_)) => (*u.expr).clone(),
                other => other,
            };
            let member_str = match &egf.member {
                verus_syn::Member::Named(id) => id.to_string(),
                verus_syn::Member::Unnamed(idx) => idx.index.to_string(),
            };
            let vname: String = if let Some(under) = member_str.rfind('_') {
                let (left, right) = member_str.split_at(under);
                let right = &right[1..];
                if right.parse::<usize>().is_ok() {
                    left.to_string()
                } else {
                    member_str.clone()
                }
            } else {
                member_str.clone()
            };
            let new: Expr = match vname.as_str() {
                "Ok" => verus_syn::parse_quote! {
                    match (#recv).clone() { Ok(__v) => __v, _ => unreachable!() }
                },
                "Err" => verus_syn::parse_quote! {
                    match (#recv).clone() { Err(__v) => __v, _ => unreachable!() }
                },
                "Some" => verus_syn::parse_quote! {
                    match (#recv).clone() { Some(__v) => __v, _ => unreachable!() }
                },
                _ => {
                    if vname.parse::<usize>().is_ok() {
                        // numeric member: variant unknown here, assume `Some`
                        verus_syn::parse_quote! {
                            match (#recv).clone() { Some(__v) => __v, _ => unreachable!() }
                        }
                    } else {
                        let vid: Ident = format_ident!("{}", vname);
                        verus_syn::parse_quote! {
                            match (#recv).clone() { #vid(__v) => __v, _ => unreachable!() }
                        }
                    }
                }
            };
            *expr = new;
            return;
        }

        // `#[vcheck_view]` view fn: `view(x)` realizes via `x.vcheck_realize()`
        if let Expr::Call(call) = expr {
            if let Expr::Path(ExprPath {
                path, qself: None, ..
            }) = call.func.as_ref()
            {
                if path.leading_colon.is_none()
                    && path.segments.len() == 1
                    && matches!(path.segments[0].arguments, PathArguments::None)
                    && call.args.len() == 1
                    && is_view_fn(&path.segments[0].ident.to_string())
                {
                    let vname = path.segments[0].ident.to_string();
                    let arg = call.args.iter().next().unwrap().clone();
                    if let Some(realize) = view_realize_expr(&vname) {
                        // bare params aren't otherwise substituted (only `x@` is)
                        let realized_arg: Expr = if let Some(name) = ident_of_expr(&arg) {
                            if let Some(cf) = self.tables.param_call_form.get(&name) {
                                let cf = cf.clone();
                                verus_syn::parse_quote! { #cf }
                            } else {
                                verus_syn::parse_quote! { &(#arg) }
                            }
                        } else if matches!(arg, Expr::Reference(_)) {
                            arg.clone()
                        } else {
                            verus_syn::parse_quote! { &(#arg) }
                        };
                        // lift so contract arithmetic and comparisons treat it as SpecInt
                        *expr = verus_syn::parse_quote! {
                            ::verus_spec_check::__vcheck_int::lift(#realize(#realized_arg))
                        };
                        return;
                    }
                }
            }
        }

        if let Expr::Call(call) = expr {
            // `is_variant` has no exec companion; also accepts `*x` from inline spec bodies
            if let Expr::Path(ExprPath {
                path, qself: None, ..
            }) = call.func.as_ref()
            {
                if path.segments.len() == 1
                    && path.segments[0].ident == "is_variant"
                    && call.args.len() == 2
                {
                    let variant_name: Option<String> = match call.args.iter().nth(1) {
                        Some(Expr::Lit(lit)) => {
                            if let verus_syn::Lit::Str(s) = &lit.lit {
                                Some(s.value())
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(vname) = variant_name {
                        let recv = call.args.iter().next().unwrap().clone();
                        let recv = match recv {
                            Expr::Unary(u) if matches!(u.op, verus_syn::UnOp::Deref(_)) => {
                                (*u.expr).clone()
                            }
                            other => other,
                        };
                        let vid: Ident = format_ident!("{}", vname);
                        let new: Expr = match vname.as_str() {
                            "Some" => verus_syn::parse_quote! {
                                ::core::matches!(#recv, Some(_))
                            },
                            "None" => verus_syn::parse_quote! {
                                ::core::matches!(#recv, None)
                            },
                            "Ok" => verus_syn::parse_quote! {
                                ::core::matches!(#recv, Ok(_))
                            },
                            "Err" => verus_syn::parse_quote! {
                                ::core::matches!(#recv, Err(_))
                            },
                            _ => {
                                // unqualified so the variant resolves in the enum's context
                                verus_syn::parse_quote! {
                                    ::core::matches!(#recv, #vid { .. } | #vid(..) | #vid)
                                }
                            }
                        };
                        *expr = new;
                        return;
                    }
                }
            }
            if let Expr::Path(ExprPath {
                path, qself: None, ..
            }) = call.func.as_mut()
            {
                // inline vstd's `<width>_specs` bodies in SpecInt, else the check is `intrinsic == intrinsic`
                if path.segments.len() == 2 && call.args.len() <= 3 {
                    let mod_name = path.segments[0].ident.to_string();
                    let fn_name = path.segments[1].ident.to_string();
                    let int_ty: Option<&'static str> = match mod_name.as_str() {
                        "u8_specs" => Some("u8"),
                        "u16_specs" => Some("u16"),
                        "u32_specs" => Some("u32"),
                        "u64_specs" => Some("u64"),
                        "u128_specs" => Some("u128"),
                        "usize_specs" => Some("usize"),
                        "i8_specs" => Some("i8"),
                        "i16_specs" => Some("i16"),
                        "i32_specs" => Some("i32"),
                        "i64_specs" => Some("i64"),
                        "i128_specs" => Some("i128"),
                        "isize_specs" => Some("isize"),
                        _ => None,
                    };
                    if let Some(ty) = int_ty {
                        let is_signed = ty.starts_with('i');
                        let ty_ident = format_ident!("{}", ty);
                        let bits: u32 = match ty {
                            "u8" | "i8" => 8,
                            "u16" | "i16" => 16,
                            "u32" | "i32" => 32,
                            "u64" | "i64" => 64,
                            "u128" | "i128" => 128,
                            "usize" | "isize" => {
                                // 0 means pointer-sized: use `BITS` at runtime
                                0
                            }
                            _ => unreachable!(),
                        };
                        let range_expr: Expr = if bits == 0 {
                            verus_syn::parse_quote! {
                                ::verus_spec_check::__vcheck_int::shl(1u32, <#ty_ident>::BITS)
                            }
                        } else {
                            verus_syn::parse_quote! {
                                ::verus_spec_check::__vcheck_int::shl(1u32, #bits)
                            }
                        };
                        let to_ty_fn = format_ident!("to_{}", ty);
                        let args: Vec<Expr> = call.args.iter().cloned().collect();
                        match fn_name.as_str() {
                            "wrapping_add"
                            | "wrapping_sub"
                            | "wrapping_mul"
                            | "wrapping_add_signed"
                            | "wrapping_add_unsigned" => {
                                if args.len() != 2 {
                                    return;
                                }
                                let a = args[0].clone();
                                let b = args[1].clone();
                                let math_op = match fn_name.as_str() {
                                    "wrapping_add"
                                    | "wrapping_add_signed"
                                    | "wrapping_add_unsigned" => format_ident!("add"),
                                    "wrapping_sub" => format_ident!("sub"),
                                    "wrapping_mul" => format_ident!("mul"),
                                    _ => unreachable!(),
                                };
                                // Euclidean `% range`, then subtract `range` for signed values above MAX
                                if is_signed {
                                    *expr = verus_syn::parse_quote! {
                                        {
                                            let __vcheck_m = ::verus_spec_check::__vcheck_int::#math_op(#a, #b);
                                            let __vcheck_r = #range_expr;
                                            let __vcheck_rem = ::verus_spec_check::__vcheck_int::rem(&__vcheck_m, &__vcheck_r);
                                            ::verus_spec_check::__vcheck_int::#to_ty_fn({
                                                if ::verus_spec_check::__vcheck_int::gt(&__vcheck_rem, <#ty_ident>::MAX) {
                                                    ::verus_spec_check::__vcheck_int::sub(&__vcheck_rem, &__vcheck_r)
                                                } else {
                                                    __vcheck_rem
                                                }
                                            })
                                        }
                                    };
                                } else {
                                    *expr = verus_syn::parse_quote! {
                                        {
                                            let __vcheck_m = ::verus_spec_check::__vcheck_int::#math_op(#a, #b);
                                            let __vcheck_r = #range_expr;
                                            ::verus_spec_check::__vcheck_int::#to_ty_fn(
                                                ::verus_spec_check::__vcheck_int::rem(&__vcheck_m, &__vcheck_r)
                                            )
                                        }
                                    };
                                }
                                return;
                            }
                            "wrapping_shl" | "wrapping_shr" => {
                                // Verus spec: `x <op> (shift % bits)`, shifts as mul/div by `2^n`
                                if args.len() != 2 {
                                    return;
                                }
                                let a = args[0].clone();
                                let b = args[1].clone();
                                let bits_lit: Expr = if bits == 0 {
                                    verus_syn::parse_quote! {
                                        <#ty_ident>::BITS
                                    }
                                } else {
                                    verus_syn::parse_quote! { #bits }
                                };
                                let shl_or_shr = match fn_name.as_str() {
                                    "wrapping_shl" => format_ident!("shl"),
                                    "wrapping_shr" => format_ident!("shr"),
                                    _ => unreachable!(),
                                };
                                if is_signed {
                                    *expr = verus_syn::parse_quote! {
                                        {
                                            let __vcheck_shift_masked = (#b) % (#bits_lit);
                                            let __vcheck_m = ::verus_spec_check::__vcheck_int::#shl_or_shr(#a, __vcheck_shift_masked);
                                            let __vcheck_r = #range_expr;
                                            let __vcheck_rem = ::verus_spec_check::__vcheck_int::rem(&__vcheck_m, &__vcheck_r);
                                            ::verus_spec_check::__vcheck_int::#to_ty_fn({
                                                if ::verus_spec_check::__vcheck_int::gt(&__vcheck_rem, <#ty_ident>::MAX) {
                                                    ::verus_spec_check::__vcheck_int::sub(&__vcheck_rem, &__vcheck_r)
                                                } else {
                                                    __vcheck_rem
                                                }
                                            })
                                        }
                                    };
                                } else {
                                    *expr = verus_syn::parse_quote! {
                                        {
                                            let __vcheck_shift_masked = (#b) % (#bits_lit);
                                            let __vcheck_m = ::verus_spec_check::__vcheck_int::#shl_or_shr(#a, __vcheck_shift_masked);
                                            let __vcheck_r = #range_expr;
                                            ::verus_spec_check::__vcheck_int::#to_ty_fn(
                                                ::verus_spec_check::__vcheck_int::rem(&__vcheck_m, &__vcheck_r)
                                            )
                                        }
                                    };
                                }
                                return;
                            }
                            _ => {}
                        }
                    }
                }
                if path.segments.len() == 1 {
                    let seg = &mut path.segments[0];
                    let name = seg.ident.to_string();
                    // with a concrete path, `call_ensures(f, args, ret)` is `ret == f(args)`; non-paths fall through
                    if name == "call_ensures" && call.args.len() == 3 {
                        let fn_arg = &call.args[0];
                        let tuple_arg = &call.args[1];
                        let ret_arg = &call.args[2];
                        // must precede the path branch: invoking a stateful pred would advance its budget
                        if let Some(pred_name) = ident_of_expr(fn_arg) {
                            if self.tables.sampled_pred_idents.contains(&pred_name) {
                                if let Expr::Tuple(t) = tuple_arg {
                                    if t.elems.len() == 1 {
                                        let x = pred_borrow_form(&t.elems[0]);
                                        let pid = format_ident!("{}", pred_name);
                                        let r = ret_arg.clone();
                                        let mut new_expr: Expr = verus_syn::parse_quote! {
                                            #pid.models(#x, #r)
                                        };
                                        self.visit_expr_mut(&mut new_expr);
                                        *expr = new_expr;
                                        return;
                                    }
                                }
                            }
                        }
                        if matches!(fn_arg, Expr::Path(_)) {
                            let args_vec: Option<Vec<Expr>> = match tuple_arg {
                                Expr::Tuple(t) => Some(t.elems.iter().cloned().collect()),
                                _ => None,
                            };
                            if let Some(args) = args_vec {
                                let f = fn_arg.clone();
                                let r = ret_arg.clone();
                                *expr = if args.is_empty() {
                                    verus_syn::parse_quote! { (#r) == (#f()) }
                                } else {
                                    verus_syn::parse_quote! {
                                        (#r) == (#f(#(#args),*))
                                    }
                                };
                                return;
                            }
                        }
                    }
                    // sampled pred families are total
                    if name == "call_requires" && call.args.len() == 2 {
                        if let Some(pred_name) = ident_of_expr(&call.args[0]) {
                            if self.tables.sampled_pred_idents.contains(&pred_name) {
                                *expr = verus_syn::parse_quote! { true };
                                return;
                            }
                        }
                    }
                    // rhs bound first so the literal lhs infers its type (`sub(8, t as u8)`)
                    if call.args.len() == 2 {
                        let op_tokens: Option<TokenStream2> = match name.as_str() {
                            "add" => Some(quote! { + }),
                            "sub" => Some(quote! { - }),
                            "mul" => Some(quote! { * }),
                            _ => None,
                        };
                        if let Some(op) = op_tokens {
                            let lhs = call.args.iter().next().unwrap().clone();
                            let rhs = call.args.iter().nth(1).unwrap().clone();
                            *expr = verus_syn::parse_quote! {
                                { let __vcheck_rhs = (#rhs); let __vcheck_lhs = (#lhs); __vcheck_lhs #op __vcheck_rhs }
                            };
                            return;
                        }
                    }
                    // `cloned(a, b)` means deep equality; harness values are owned
                    if name == "cloned" && call.args.len() == 2 {
                        let a = call.args.iter().next().unwrap().clone();
                        let b = call.args.iter().nth(1).unwrap().clone();
                        *expr = verus_syn::parse_quote! { ((#a) == (#b)) };
                        return;
                    }
                    let target_name: Option<String> =
                        if let Some(redirected) = self.tables.when_used_as_spec_redirect.get(&name) {
                            Some(redirected.clone())
                        } else if self.spec_fn_names.contains(&name) {
                            Some(name.clone())
                        } else {
                            None
                        };
                    if let Some(t) = target_name {
                        seg.ident = format_ident!("exec_{}", t);
                        // companions are monomorphic, so drop the turbofish
                        seg.arguments = PathArguments::None;
                        for arg in call.args.iter_mut() {
                            self.convert_user_arg(arg);
                        }
                    }
                }
            }
        }

        // sequences lower to `Vec`, so `seq!` becomes `vec!`
        if let Expr::Macro(m) = expr {
            if m.mac.path.segments.len() == 1 && m.mac.path.segments[0].ident == "seq" {
                m.mac.path.segments[0].ident = format_ident!("vec");
                return;
            }
        }

        // method-form `pred.ensures`/`requires`, lowered like `call_ensures`/`call_requires`
        if let Expr::MethodCall(mc) = expr {
            if let Some(pred_name) = ident_of_expr(&mc.receiver) {
                if self.tables.sampled_pred_idents.contains(&pred_name) {
                    let method = mc.method.to_string();
                    if method == "ensures" && mc.args.len() == 2 {
                        if let Expr::Tuple(t) = &mc.args[0] {
                            if t.elems.len() == 1 {
                                let x = pred_borrow_form(&t.elems[0]);
                                let pid = format_ident!("{}", pred_name);
                                let r = mc.args[1].clone();
                                let mut new_expr: Expr = verus_syn::parse_quote! {
                                    #pid.models(#x, #r)
                                };
                                self.visit_expr_mut(&mut new_expr);
                                *expr = new_expr;
                                return;
                            }
                        }
                    }
                    if method == "requires" && mc.args.len() == 1 {
                        *expr = verus_syn::parse_quote! { true };
                        return;
                    }
                }
            }
        }

        // must precede the Seq arms: `insert`/`remove`/`index`/`contains` collide
        if let Expr::MethodCall(mc) = expr {
            if let Some(kind) = self.resolve_mapset(&mc.receiver) {
                let recv = (*mc.receiver).clone();
                let method = mc.method.to_string();
                match (kind, method.as_str(), mc.args.len()) {
                    (MapSetKind::Map, "contains_key", 1) => {
                        let k = mc.args[0].clone();
                        *expr = verus_syn::parse_quote! { (#recv).contains_key(&(#k)) };
                        return;
                    }
                    (MapSetKind::Map, "get", 1) => {
                        let k = mc.args[0].clone();
                        *expr = verus_syn::parse_quote! { (#recv).exec_get(#k) };
                        return;
                    }
                    (MapSetKind::Map, "index", 1) => {
                        let k = mc.args[0].clone();
                        *expr = verus_syn::parse_quote! { (#recv).exec_index(#k) };
                        return;
                    }
                    (MapSetKind::Map, "dom", 0) => {
                        *expr = verus_syn::parse_quote! { (#recv).exec_dom() };
                        return;
                    }
                    // wrapped in `&` so `m@ == <this>` compares `&HashMap`s
                    (MapSetKind::Map, "insert", 2) => {
                        let k = mc.args[0].clone();
                        let v = mc.args[1].clone();
                        *expr = verus_syn::parse_quote! { &((#recv).exec_insert(#k, #v)) };
                        return;
                    }
                    (MapSetKind::Map, "remove", 1) => {
                        let k = mc.args[0].clone();
                        *expr = verus_syn::parse_quote! { &((#recv).exec_remove(#k)) };
                        return;
                    }
                    (MapSetKind::Set, "contains", 1) => {
                        let k = mc.args[0].clone();
                        *expr = verus_syn::parse_quote! { (#recv).contains(&(#k)) };
                        return;
                    }
                    (MapSetKind::Set, "insert", 1) => {
                        let k = mc.args[0].clone();
                        *expr = verus_syn::parse_quote! { &((#recv).exec_insert(#k)) };
                        return;
                    }
                    (MapSetKind::Set, "remove", 1) => {
                        let k = mc.args[0].clone();
                        *expr = verus_syn::parse_quote! { &((#recv).exec_remove(#k)) };
                        return;
                    }
                    // owned result wrapped in `&` for `<set>@ == <op>`
                    (MapSetKind::Set, "union", 1) => {
                        let a = mc.args[0].clone();
                        *expr = verus_syn::parse_quote! { &((#recv).exec_union(#a)) };
                        return;
                    }
                    (MapSetKind::Set, "intersect", 1) => {
                        let a = mc.args[0].clone();
                        *expr = verus_syn::parse_quote! { &((#recv).exec_intersect(#a)) };
                        return;
                    }
                    (MapSetKind::Set, "difference", 1) => {
                        let a = mc.args[0].clone();
                        *expr = verus_syn::parse_quote! { &((#recv).exec_difference(#a)) };
                        return;
                    }
                    (MapSetKind::Set, "map", 1) => {
                        let f = mc.args[0].clone();
                        *expr = verus_syn::parse_quote! {
                            &(::verus_spec_check::__vcheck_set_map(#recv, #f))
                        };
                        return;
                    }
                    // pass through unchanged; no Seq arm claims them
                    (_, "len", 0) | (_, "is_empty", 0) => return,
                    _ => {}
                }
            }
        }

        // must precede the Seq index arm so map subscripts never become slice indexing
        if let Expr::Index(ei) = expr {
            if matches!(self.resolve_mapset(&ei.expr), Some(MapSetKind::Map)) {
                let base = (*ei.expr).clone();
                let k = (*ei.index).clone();
                // normalizes `&V` (HashMap) vs owned `V` (BTreeMap) `exec_index` returns
                *expr = verus_syn::parse_quote! {
                    ::verus_spec_check::VcheckMapIndexOwned::vcheck_owned((#base).exec_index(#k))
                };
                return;
            }
        }

        // a lifted `SpecInt` subscript can't index a slice
        if let Expr::Index(ei) = expr {
            if expr_is_spec_int_call(&ei.index) {
                let base = (*ei.expr).clone();
                let idx = (*ei.index).clone();
                *expr = verus_syn::parse_quote! {
                    (#base)[::verus_spec_check::__vcheck_int::to_usize(#idx)]
                };
                return;
            }
        }

        if let Expr::MethodCall(mc) = expr {
            let method = mc.method.to_string();
            let receiver = (*mc.receiver).clone();
            match method.as_str() {
                "index" if mc.args.len() == 1 => {
                    let idx = lower_index_operand(&mc.args[0]);
                    let new: Expr = verus_syn::parse_quote! {
                        (#receiver)[#idx]
                    };
                    *expr = new;
                    return;
                }
                "subrange" if mc.args.len() == 2 => {
                    let i = lower_index_operand(&mc.args[0]);
                    let j = lower_index_operand(&mc.args[1]);
                    let new: Expr = verus_syn::parse_quote! {
                        &(#receiver)[#i..#j]
                    };
                    *expr = new;
                    return;
                }
                // no Iterator collision: the quantifier pre-pass already rewrote its scans
                "skip" if mc.args.len() == 1 => {
                    let n = lower_index_operand(&mc.args[0]);
                    let new: Expr = verus_syn::parse_quote! {
                        &(#receiver)[#n..]
                    };
                    *expr = new;
                    return;
                }
                "drop_first" if mc.args.is_empty() => {
                    let new: Expr = verus_syn::parse_quote! {
                        &(#receiver)[1..]
                    };
                    *expr = new;
                    return;
                }
                "take" if mc.args.len() == 1 => {
                    let n = lower_index_operand(&mc.args[0]);
                    let new: Expr = verus_syn::parse_quote! {
                        &(#receiver)[..#n]
                    };
                    *expr = new;
                    return;
                }
                "update" if mc.args.len() == 2 => {
                    let i = lower_index_operand(&mc.args[0]);
                    let v = mc.args[1].clone();
                    // block syntax trips prop_assert!'s format parser; `.as_slice()` routes `==` to ZST-aware `__vcheck_seq_eq`
                    let new: Expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_seq_update((#receiver).to_vec(), #i, #v).as_slice()
                    };
                    *expr = new;
                    return;
                }
                "push" if mc.args.len() == 1 => {
                    let v = mc.args[0].clone();
                    let new: Expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_seq_push((#receiver).to_vec(), #v).as_slice()
                    };
                    *expr = new;
                    return;
                }
                "drop_last" if mc.args.is_empty() => {
                    let new: Expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_seq_drop_last((#receiver).to_vec()).as_slice()
                    };
                    *expr = new;
                    return;
                }
                "last" if mc.args.is_empty() => {
                    // Verus `last` returns `T`, not `Option<&T>`
                    let new: Expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_seq_last((#receiver).to_vec())
                    };
                    *expr = new;
                    return;
                }
                "first" if mc.args.is_empty() => {
                    let new: Expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_seq_first((#receiver).to_vec())
                    };
                    *expr = new;
                    return;
                }
                "insert" if mc.args.len() == 2 => {
                    let i = lower_index_operand(&mc.args[0]);
                    let x = mc.args[1].clone();
                    let new: Expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_seq_insert((#receiver).to_vec(), #i, #x).as_slice()
                    };
                    *expr = new;
                    return;
                }
                "remove" if mc.args.len() == 1 => {
                    let i = lower_index_operand(&mc.args[0]);
                    let new: Expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_seq_remove((#receiver).to_vec(), #i).as_slice()
                    };
                    *expr = new;
                    return;
                }
                "add" if mc.args.len() == 1 => {
                    let other = mc.args[0].clone();
                    let new: Expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_seq_concat(#receiver, #other).as_slice()
                    };
                    *expr = new;
                    return;
                }
                "to_set" if mc.args.is_empty() => {
                    let new: Expr = verus_syn::parse_quote! {
                        &(::verus_spec_check::__vcheck_seq_to_set(#receiver))
                    };
                    *expr = new;
                    return;
                }
                "contains" if mc.args.len() == 1 => {
                    // Verus `contains` takes `T` by value, unlike slice `contains(&T)`
                    let x = mc.args[0].clone();
                    let new: Expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_seq_contains(#receiver, #x)
                    };
                    *expr = new;
                    return;
                }
                "reverse" if mc.args.is_empty() => {
                    // Verus `reverse` returns a sequence; slice `reverse` is in-place
                    let new: Expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_seq_reverse((#receiver).to_vec()).as_slice()
                    };
                    *expr = new;
                    return;
                }
                "is_prefix_of" if mc.args.len() == 1 => {
                    let other = mc.args[0].clone();
                    let new: Expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_seq_is_prefix_of(#receiver, #other)
                    };
                    *expr = new;
                    return;
                }
                "is_suffix_of" if mc.args.len() == 1 => {
                    let other = mc.args[0].clone();
                    let new: Expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_seq_is_suffix_of(#receiver, #other)
                    };
                    *expr = new;
                    return;
                }
                _ => {}
            }
        }

        // free spec fn over an exec record: no companion exists
        if let Expr::Call(call) = expr {
            if let Expr::Path(ExprPath { path, qself: None, .. }) = call.func.as_ref() {
                if path.segments.len() == 1 {
                    let name = path.segments[0].ident.to_string();
                    if is_record_spec_fn(&name) && !self.spec_fn_names.contains(&name) {
                        *expr = record_spec_fn_call_error(&name);
                        return;
                    }
                }
            }
        }
        if let Expr::MethodCall(mc) = expr {
            let name = mc.method.to_string();
            // Spec method over an exec record: no companion exists
            if is_record_spec_fn(&name) && !is_known_runtime_method(&name) {
                let on_record = self
                    .place_user_type(&mc.receiver)
                    .is_some_and(|t| is_exec_record(&t.to_string()));
                if on_record || !self.spec_fn_names.contains(&name) {
                    *expr = record_spec_fn_call_error(&name);
                    return;
                }
            }
            // Mirrorable user value stored in an exec record field
            if !is_known_runtime_method(&name) && matches!(mc.receiver.as_ref(), Expr::Field(_)) {
                if let Some(user_ty) = self.place_user_type(&mc.receiver) {
                    if !is_exec_record(&user_ty.to_string()) && self.spec_fn_names.contains(&name) {
                        let exec_name = self
                            .tables.when_used_as_spec_redirect
                            .get(&name)
                            .cloned()
                            .unwrap_or_else(|| name.clone());
                        mc.method = format_ident!("exec_{}", exec_name);
                        let recv = (*mc.receiver).clone();
                        *mc.receiver = verus_syn::parse_quote! {
                            <#user_ty as ::verus_spec_check::ToExecModel>::to_exec_model(&#recv)
                        };
                        return;
                    }
                }
            }
            let recv_user_ty =
                ident_of_expr(&mc.receiver).and_then(|n| self.tables.user_typed_idents.get(&n).cloned());

            if let Some(user_ty) = recv_user_ty {
                // unknown methods on a sampled user value can only be spec companions
                if !is_known_runtime_method(&name) {
                    let exec_name = self
                        .tables.when_used_as_spec_redirect
                        .get(&name)
                        .cloned()
                        .unwrap_or_else(|| name.clone());
                    mc.method = format_ident!("exec_{}", exec_name);
                    let recv_name = ident_of_expr(&mc.receiver).unwrap();
                    let recv_id = format_ident!("{}", recv_name);
                    let new_recv: Expr = verus_syn::parse_quote! {
                        <#user_ty as ::verus_spec_check::ToExecModel>::to_exec_model(&#recv_id)
                    };
                    *mc.receiver = new_recv;
                }
            } else if let Some(redirected) = self.tables.when_used_as_spec_redirect.get(&name) {
                mc.method = format_ident!("exec_{}", redirected);
            } else if self.spec_fn_names.contains(&name) {
                // e.g. `x.perm.is_revoked()` where `x.perm` is already an Exec value
                mc.method = format_ident!("exec_{}", mc.method);
            }
        }

        // `a@ + b@`: slices lack `+`
        if let Expr::Binary(b) = expr {
            // `vec![..]` and slices mix since `__vcheck_seq_concat` takes `AsRef<[T]>`
            if matches!(b.op, verus_syn::BinOp::Add(..))
                && expr_is_seq_operand(&b.left)
                && expr_is_seq_operand(&b.right)
            {
                let l = (*b.left).clone();
                let r = (*b.right).clone();
                *expr = verus_syn::parse_quote! {
                    ::verus_spec_check::__vcheck_seq_concat(#l, #r).as_slice()
                };
                return;
            }
        }

        // slice `==` on ZSTs walks ~usize::MAX elements; the helper compares lengths first
        if let Expr::Binary(b) = expr {
            use verus_syn::BinOp;
            let positive = match &b.op {
                BinOp::Eq(_) | BinOp::BigEq(_) | BinOp::ExtEq(_) | BinOp::ExtDeepEq(_) => {
                    Some(true)
                }
                BinOp::Ne(_) | BinOp::BigNe(_) | BinOp::ExtNe(_) | BinOp::ExtDeepNe(_) => {
                    Some(false)
                }
                _ => None,
            };
            if let Some(positive) = positive {
                if expr_is_seq_operand(&b.left) && expr_is_seq_operand(&b.right) {
                    let l = (*b.left).clone();
                    let r = (*b.right).clone();
                    *expr = if positive {
                        verus_syn::parse_quote! {
                            ::verus_spec_check::__vcheck_seq_eq(#l, #r)
                        }
                    } else {
                        verus_syn::parse_quote! {
                            (!::verus_spec_check::__vcheck_seq_eq(#l, #r))
                        }
                    };
                    return;
                }
            }
        }

        if let Expr::Binary(b) = expr {
            use verus_syn::BinOp;
            let l = (*b.left).clone();
            let r = (*b.right).clone();
            match &b.op {
                BinOp::Imply(_) => {
                    *expr = verus_syn::parse_quote! { (!(#l) || (#r)) };
                    return;
                }
                BinOp::Exply(_) => {
                    *expr = verus_syn::parse_quote! { (!(#r) || (#l)) };
                    return;
                }
                BinOp::Equiv(_) | BinOp::BigEq(_) | BinOp::ExtEq(_) | BinOp::ExtDeepEq(_) => {
                    *expr = verus_syn::parse_quote! { ((#l) == (#r)) };
                    return;
                }
                BinOp::BigNe(_) | BinOp::ExtNe(_) | BinOp::ExtDeepNe(_) => {
                    *expr = verus_syn::parse_quote! { ((#l) != (#r)) };
                    return;
                }
                // Verus defines oversized shifts as 0; Rust panics in debug
                BinOp::Shl(_) => {
                    if !expr_is_slice_call(&b.left) && !expr_is_slice_call(&b.right) {
                        *expr = verus_syn::parse_quote! {
                            (#l).wrapping_shl((#r) as u32)
                        };
                        return;
                    }
                }
                BinOp::Shr(_) => {
                    if !expr_is_slice_call(&b.left) && !expr_is_slice_call(&b.right) {
                        *expr = verus_syn::parse_quote! {
                            (#l).wrapping_shr((#r) as u32)
                        };
                        return;
                    }
                }
                _ => {}
            }
        }

        // arithmetic always lifts to SpecInt; comparisons only beside a SpecInt operand; shifts stay primitive
        let is_spec_int = |e: &Expr| -> bool { self.expr_tail_is_vcheck_int(e) };

        // must precede int lifting, which lifts every arithmetic op unconditionally
        if let Expr::Binary(b) = expr {
            use verus_syn::BinOp;
            if self.expr_tail_is_vcheck_real(&b.left) || self.expr_tail_is_vcheck_real(&b.right) {
                let helper: Option<&'static str> = match &b.op {
                    BinOp::Add(_) => Some("add"),
                    BinOp::Sub(_) => Some("sub"),
                    BinOp::Mul(_) => Some("mul"),
                    BinOp::Div(_) => Some("div"),
                    BinOp::Lt(_) => Some("lt"),
                    BinOp::Le(_) => Some("le"),
                    BinOp::Gt(_) => Some("gt"),
                    BinOp::Ge(_) => Some("ge"),
                    BinOp::Eq(_) => Some("eq"),
                    BinOp::Ne(_) => Some("ne"),
                    _ => None,
                };
                if let Some(h) = helper {
                    let h_id = format_ident!("{}", h);
                    let l = (*b.left).clone();
                    let r = (*b.right).clone();
                    let l_form = self.borrow_form_for_spec_real_ident(&l);
                    let r_form = self.borrow_form_for_spec_real_ident(&r);
                    *expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_real::#h_id(#l_form, #r_form)
                    };
                    return;
                }
            }
        }

        if let Expr::Unary(u) = expr {
            if matches!(u.op, verus_syn::UnOp::Neg(_)) && self.expr_tail_is_vcheck_real(&u.expr) {
                let operand = self.borrow_form_for_spec_real_ident(&u.expr);
                *expr = verus_syn::parse_quote! {
                    ::verus_spec_check::__vcheck_real::neg(#operand)
                };
                return;
            }
        }

        if let Expr::Unary(u) = expr {
            if matches!(u.op, verus_syn::UnOp::Neg(_)) && self.expr_tail_is_vcheck_int(&u.expr) {
                let operand = self.borrow_form_for_spec_int_ident(&u.expr);
                *expr = verus_syn::parse_quote! {
                    ::verus_spec_check::__vcheck_int::neg(#operand)
                };
                return;
            }
        }

        if let Expr::Binary(b) = expr {
            use verus_syn::BinOp;
            let l = (*b.left).clone();
            let r = (*b.right).clone();
            let slice_arith = expr_is_slice_call(&b.left) || expr_is_slice_call(&b.right);
            if !slice_arith {
                let helper: Option<&'static str> = match &b.op {
                    BinOp::Add(_) => Some("add"),
                    BinOp::Sub(_) => Some("sub"),
                    BinOp::Mul(_) => Some("mul"),
                    BinOp::Div(_) => Some("div"),
                    BinOp::Rem(_) => Some("rem"),
                    _ => None,
                };
                if let Some(h) = helper {
                    let h_id = format_ident!("{}", h);
                    let l_form = self.borrow_form_for_spec_int_ident(&l);
                    let r_form = self.borrow_form_for_spec_int_ident(&r);
                    *expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_int::#h_id(#l_form, #r_form)
                    };
                    return;
                }
            }
        }

        if let Expr::Binary(b) = expr {
            use verus_syn::BinOp;
            let l = (*b.left).clone();
            let r = (*b.right).clone();
            let lifted = is_spec_int(&l) || is_spec_int(&r);
            if lifted {
                let helper: Option<&'static str> = match &b.op {
                    BinOp::Lt(_) => Some("lt"),
                    BinOp::Le(_) => Some("le"),
                    BinOp::Gt(_) => Some("gt"),
                    BinOp::Ge(_) => Some("ge"),
                    BinOp::Eq(_) => Some("eq"),
                    BinOp::Ne(_) => Some("ne"),
                    _ => None,
                };
                if let Some(h) = helper {
                    let h_id = format_ident!("{}", h);
                    let l_form = self.borrow_form_for_spec_int_ident(&l);
                    let r_form = self.borrow_form_for_spec_int_ident(&r);
                    *expr = verus_syn::parse_quote! {
                        ::verus_spec_check::__vcheck_int::#h_id(#l_form, #r_form)
                    };
                    return;
                }
            }
        }

        if let Expr::Cast(cast) = expr {
            if is_spec_int(cast.expr.as_ref()) {
                // macro hygiene wraps interpolated types in `Type::Group`
                let mut ty_ref: &Type = cast.ty.as_ref();
                while let Type::Group(g) = ty_ref {
                    ty_ref = g.elem.as_ref();
                }
                if let Type::Path(tp) = ty_ref {
                    if tp.qself.is_none()
                        && tp.path.leading_colon.is_none()
                        && tp.path.segments.len() == 1
                    {
                        let target = tp.path.segments[0].ident.to_string();
                        let to_fn: Option<&'static str> = match target.as_str() {
                            "u8" => Some("to_u8"),
                            "u16" => Some("to_u16"),
                            "u32" => Some("to_u32"),
                            "u64" => Some("to_u64"),
                            "u128" => Some("to_u128"),
                            "usize" => Some("to_usize"),
                            "i8" => Some("to_i8"),
                            "i16" => Some("to_i16"),
                            "i32" => Some("to_i32"),
                            "i64" => Some("to_i64"),
                            "i128" => Some("to_i128"),
                            "isize" => Some("to_isize"),
                            _ => None,
                        };
                        if let Some(fn_name) = to_fn {
                            let fn_id = format_ident!("{}", fn_name);
                            let inner = (*cast.expr).clone();
                            *expr = verus_syn::parse_quote! {
                                ::verus_spec_check::__vcheck_int::#fn_id(#inner)
                            };
                            return;
                        }
                    }
                }
            }
        }

        // mixed SpecInt/primitive if arms must be unified to typecheck
        if let Expr::If(_) = expr {
            self.unify_if_arms_into_spec_int(expr);
        }
    }
}

#[cfg(test)]
mod int_nat_lowering_tests {
    //! Tests for math-integer suffix stripping and contextual SpecInt lifting.

    use super::*;
    use std::collections::HashSet;
    use verus_syn::visit_mut::VisitMut;

    /// `spec_int_idents` are treated as `let`-bound SpecInt values.
    fn rewrite(expr: Expr, spec_int_idents: &[&str]) -> String {
        let spec_fn_names: HashSet<String> = HashSet::new();
        let tables = ClauseTables::default();
        let mut rw = ContractRewriter::new(&spec_fn_names, &tables, None, ReturnShape::Unit);
        rw.spec_int_idents = spec_int_idents.iter().map(|s| s.to_string()).collect();

        let mut e = expr;
        rw.visit_expr_mut(&mut e);
        quote! { #e }
            .to_string()
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
    }

    #[test]
    fn top_level_int_literal_suffix_is_stripped() {
        let out = rewrite(verus_syn::parse_quote! { 0int }, &[]);
        assert_eq!(out, "0", "got: {out}");
    }

    #[test]
    fn top_level_nat_literal_suffix_is_stripped() {
        let out = rewrite(verus_syn::parse_quote! { 5nat }, &[]);
        assert_eq!(out, "5", "got: {out}");
    }

    #[test]
    fn multidigit_int_literal_preserves_digits() {
        let out = rewrite(verus_syn::parse_quote! { 100int }, &[]);
        assert_eq!(out, "100", "got: {out}");
    }

    #[test]
    fn int_literal_compared_with_primitive_stays_primitive() {
        let out = rewrite(verus_syn::parse_quote! { x == 0int }, &[]);
        assert_eq!(out, "x == 0", "got: {out}");
        assert!(
            !out.contains("__vcheck_int"),
            "must not lift to SpecInt: {out}"
        );
    }

    #[test]
    fn two_bare_literals_stay_a_primitive_comparison() {
        let out = rewrite(verus_syn::parse_quote! { 0int == 5nat }, &[]);
        assert_eq!(out, "0 == 5", "got: {out}");
        assert!(!out.contains("__vcheck_int"), "must not lift: {out}");
    }

    #[test]
    fn int_literal_compared_with_spec_int_ident_lifts_to_eq() {
        let out = rewrite(verus_syn::parse_quote! { s == 0int }, &["s"]);
        assert!(
            out.contains(":: verus_spec_check :: __vcheck_int :: eq"),
            "expected SpecInt eq lowering: {out}"
        );
        assert!(
            out.contains("& s"),
            "SpecInt ident should pass by reference: {out}"
        );
        assert!(!out.contains("0int"), "int suffix leaked: {out}");
    }

    #[test]
    fn nat_literal_compared_with_spec_int_ident_lifts_to_lt() {
        let out = rewrite(verus_syn::parse_quote! { s < 5nat }, &["s"]);
        assert!(
            out.contains(":: verus_spec_check :: __vcheck_int :: lt"),
            "expected SpecInt lt lowering: {out}"
        );
        assert!(!out.contains("5nat"), "nat suffix leaked: {out}");
    }

    #[test]
    fn explicit_as_int_cast_comparison_lifts_and_strips_literal() {
        let out = rewrite(verus_syn::parse_quote! { (x as int) == 0int }, &[]);
        assert!(
            out.contains(":: verus_spec_check :: __vcheck_int :: eq"),
            "explicit `as int` cast should force SpecInt lowering: {out}"
        );
        assert!(
            !out.contains("as int"),
            "the `as int` cast should be consumed: {out}"
        );
        assert!(!out.contains("0int"), "int suffix leaked: {out}");
    }

    #[test]
    fn int_literal_in_arithmetic_lifts_to_vcheck_int_add() {
        let out = rewrite(verus_syn::parse_quote! { x + 1int }, &[]);
        assert!(
            out.contains(":: verus_spec_check :: __vcheck_int :: add"),
            "arithmetic should lift to SpecInt: {out}"
        );
        assert!(
            out.contains("1") && !out.contains("1int"),
            "literal should be stripped: {out}"
        );
    }

    #[test]
    fn nested_arith_and_compare_with_literals_all_lifted() {
        let out = rewrite(verus_syn::parse_quote! { s == x * 2int + 1int }, &["s"]);
        assert!(out.contains(":: verus_spec_check :: __vcheck_int :: eq"), "{out}");
        assert!(out.contains(":: verus_spec_check :: __vcheck_int :: mul"), "{out}");
        assert!(out.contains(":: verus_spec_check :: __vcheck_int :: add"), "{out}");
        // `int` appears in `__vcheck_int`, so check the suffixed literals
        assert!(!out.contains("2int"), "int suffix leaked: {out}");
        assert!(!out.contains("1int"), "int suffix leaked: {out}");
    }

    #[test]
    fn expand_assume_spec_with_int_literal_ensures_strips_suffix() {
        // the verbatim `verus!` block legitimately keeps `0int`, so assert only on the harness
        let input: TokenStream2 = quote! {
            #[verifier::external_body]
            pub exec fn __vcheck_assume_zero(x: u32) -> (result: u32)
                ensures
                    result as int == 0int,
            {
                0u32
            }
        };
        let out = expand(input.into(), false);
        let text: String = Into::<TokenStream2>::into(out).to_string();

        // harness index comes from a global counter, so match the prefix
        let harness = text
            .split("mod __verus_spec_check_")
            .nth(1)
            .expect("expansion should contain the generated harness module");
        assert!(
            harness.contains(":: verus_spec_check :: __vcheck_int :: eq (result , 0)"),
            "harness should lower `result as int == 0int` to a SpecInt eq: {harness}"
        );
        assert!(
            !harness.contains("0int"),
            "no spec-only int suffix should reach the executable harness: {harness}"
        );
    }

    #[test]
    fn negated_lifted_arithmetic_routes_to_neg_and_lifts_comparison() {
        // regression: raw `-` left an `i32 >= BigInt` type error
        let out = rewrite(verus_syn::parse_quote! { x >= -(i32::MAX / 2) }, &[]);
        assert!(out.contains(":: verus_spec_check :: __vcheck_int :: neg"), "{out}");
        assert!(
            out.contains(":: verus_spec_check :: __vcheck_int :: ge (x ,"),
            "{out}"
        );
        assert!(
            !out.contains("- ("),
            "raw unary minus must not survive: {out}"
        );
    }

    #[test]
    fn negated_spec_int_ident_routes_to_neg() {
        let out = rewrite(verus_syn::parse_quote! { -s + 1 }, &["s"]);
        assert!(
            out.contains(":: verus_spec_check :: __vcheck_int :: neg (& s)"),
            "{out}"
        );
        assert!(out.contains(":: verus_spec_check :: __vcheck_int :: add"), "{out}");
    }
}

#[cfg(test)]
mod real_lowering_tests {
    //! Tests for lowering Verus `real` expressions to `__vcheck_real`.

    use super::*;
    use std::collections::HashSet;
    use verus_syn::visit_mut::VisitMut;

    /// `spec_real_idents` are treated as `let`-bound `SpecReal` values.
    fn rewrite_real(expr: Expr, spec_real_idents: &[&str]) -> String {
        let spec_fn_names: HashSet<String> = HashSet::new();
        let tables = ClauseTables::default();
        let mut rw = ContractRewriter::new(&spec_fn_names, &tables, None, ReturnShape::Unit);
        rw.spec_real_idents = spec_real_idents.iter().map(|s| s.to_string()).collect();
        let mut e = expr;
        rw.visit_expr_mut(&mut e);
        quote! { #e }
            .to_string()
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
    }

    #[test]
    fn int_form_real_literal_lowers_to_exact_from_str() {
        let out = rewrite_real(verus_syn::parse_quote! { 100real }, &[]);
        assert_eq!(
            out, ":: verus_spec_check :: __vcheck_real :: from_str (\"100\")",
            "got: {out}"
        );
    }

    #[test]
    fn float_form_real_literal_lowers_to_exact_from_str() {
        let out = rewrite_real(verus_syn::parse_quote! { 1.5real }, &[]);
        assert_eq!(
            out, ":: verus_spec_check :: __vcheck_real :: from_str (\"1.5\")",
            "got: {out}"
        );
    }

    #[test]
    fn as_real_cast_lowers_to_cast() {
        let out = rewrite_real(verus_syn::parse_quote! { x as real }, &[]);
        assert_eq!(out, ":: verus_spec_check :: __vcheck_real :: cast (x)", "got: {out}");
    }

    #[test]
    fn real_addition_routes_to_vcheck_real_add() {
        let out = rewrite_real(verus_syn::parse_quote! { (x as real) + 1real }, &[]);
        assert!(out.contains(":: verus_spec_check :: __vcheck_real :: add"), "{out}");
        assert!(
            out.contains(":: verus_spec_check :: __vcheck_real :: cast (x)"),
            "{out}"
        );
        assert!(out.contains("from_str (\"1\")"), "{out}");
        // Must NOT go through the integer path.
        assert!(!out.contains("__vcheck_int"), "{out}");
    }

    #[test]
    fn real_division_routes_to_vcheck_real_div() {
        let out = rewrite_real(verus_syn::parse_quote! { (x as real) / (y as real) }, &[]);
        assert!(out.contains(":: verus_spec_check :: __vcheck_real :: div"), "{out}");
        assert!(!out.contains("__vcheck_int"), "{out}");
    }

    #[test]
    fn real_comparison_routes_to_vcheck_real_le() {
        let out = rewrite_real(verus_syn::parse_quote! { (x as real) <= 1.5real }, &[]);
        assert!(out.contains(":: verus_spec_check :: __vcheck_real :: le"), "{out}");
    }

    #[test]
    fn real_as_int_lowers_to_floor() {
        let out = rewrite_real(verus_syn::parse_quote! { (x as real) as int }, &[]);
        assert!(out.contains(":: verus_spec_check :: __vcheck_real :: floor"), "{out}");
        assert!(
            out.contains(":: verus_spec_check :: __vcheck_real :: cast (x)"),
            "{out}"
        );
    }

    #[test]
    fn real_floor_method_lowers_to_floor() {
        let out = rewrite_real(verus_syn::parse_quote! { (x as real).floor() }, &[]);
        assert!(out.contains(":: verus_spec_check :: __vcheck_real :: floor"), "{out}");
    }

    #[test]
    fn real_negation_routes_to_vcheck_real_neg() {
        let out = rewrite_real(verus_syn::parse_quote! { -(x as real) }, &[]);
        assert!(out.contains(":: verus_spec_check :: __vcheck_real :: neg"), "{out}");
    }

    #[test]
    fn let_bound_real_ident_passes_by_reference() {
        let out = rewrite_real(verus_syn::parse_quote! { r + 1real }, &["r"]);
        assert!(
            out.contains(":: verus_spec_check :: __vcheck_real :: add (& r"),
            "{out}"
        );
    }

    #[test]
    fn pure_int_expression_unaffected_by_real_support() {
        let out = rewrite_real(verus_syn::parse_quote! { x + 1int }, &[]);
        assert!(out.contains(":: verus_spec_check :: __vcheck_int :: add"), "{out}");
        assert!(!out.contains("__vcheck_real"), "{out}");
    }

    #[test]
    fn all_real_binary_ops_route_to_vcheck_real() {
        for (src, helper) in [
            ("(x as real) - 1real", "sub"),
            ("(x as real) * 2real", "mul"),
            ("(x as real) < 1real", "lt"),
            ("(x as real) > 1real", "gt"),
            ("(x as real) >= 1real", "ge"),
            ("(x as real) == 1real", "eq"),
            ("(x as real) != 1real", "ne"),
        ] {
            let expr: Expr = verus_syn::parse_str(src).unwrap();
            let out = rewrite_real(expr, &[]);
            let expected = format!(":: verus_spec_check :: __vcheck_real :: {helper}");
            assert!(out.contains(&expected), "`{src}` -> {out}");
            assert!(
                !out.contains("__vcheck_int"),
                "`{src}` leaked to int path: {out}"
            );
        }
    }

    #[test]
    fn floor_result_compares_via_int_path() {
        // floor returns SpecInt, so `==` lifts via the int helper
        let out = rewrite_real(verus_syn::parse_quote! { (x as real) as int == 3 }, &[]);
        assert!(out.contains(":: verus_spec_check :: __vcheck_real :: floor"), "{out}");
        assert!(
            out.contains(":: verus_spec_check :: __vcheck_int :: eq"),
            "compare must use int path: {out}"
        );
    }

    #[test]
    fn let_binding_registered_by_visit_local_mut() {
        let out = rewrite_real(
            verus_syn::parse_quote! { { let r = x as real; r * 2real } },
            &[],
        );
        assert!(
            out.contains(":: verus_spec_check :: __vcheck_real :: mul (& r"),
            "{out}"
        );
    }

    #[test]
    fn parenthesized_real_operand_is_detected() {
        // `expr_tail_is_vcheck_real` must see through parens.
        let out = rewrite_real(verus_syn::parse_quote! { ((x as real)) + 1real }, &[]);
        assert!(out.contains(":: verus_spec_check :: __vcheck_real :: add"), "{out}");
    }
}

/// Name of `x` in `old(x)`, looking through parens and derefs.
fn old_call_ident_through_wrappers(expr: &Expr) -> Option<String> {
    let mut cur = expr;
    loop {
        match cur {
            Expr::Paren(p) => cur = p.expr.as_ref(),
            Expr::Unary(u) if matches!(u.op, verus_syn::UnOp::Deref(_)) => cur = u.expr.as_ref(),
            _ => break,
        }
    }
    if let Expr::Call(call) = cur {
        if let Expr::Path(ExprPath {
            path, qself: None, ..
        }) = call.func.as_ref()
        {
            if path.leading_colon.is_none()
                && path.segments.len() == 1
                && path.segments[0].ident == "old"
                && call.args.len() == 1
            {
                return ident_of_expr(&call.args[0]);
            }
        }
    }
    None
}
