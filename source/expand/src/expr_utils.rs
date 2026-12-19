use super::*;

/// Excludes the bool comparison helpers, so `x % y == 0` doesn't force arm lifting.
pub fn is_call_to_vcheck_int_returning_int(e: &Expr) -> bool {
    if let Expr::Call(call) = e {
        if let Expr::Path(ExprPath {
            path, qself: None, ..
        }) = call.func.as_ref()
        {
            let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
            if path.leading_colon.is_some()
                && segs.len() == 3
                && segs[0] == "verus_spec_check"
                && segs[1] == "__vcheck_int"
            {
                return matches!(
                    segs[2].as_str(),
                    "add"
                        | "sub"
                        | "mul"
                        | "div"
                        | "rem"
                        | "neg"
                        | "lift"
                        | "shl"
                        | "shr"
                        | "bitand"
                        | "bitor"
                        | "bitxor"
                        | "from_display"
                );
            }
            // `floor` returns `SpecInt`, so comparisons against it route through the int path
            if path.leading_colon.is_some()
                && segs.len() == 3
                && segs[0] == "verus_spec_check"
                && segs[1] == "__vcheck_real"
                && segs[2] == "floor"
            {
                return true;
            }
        }
    }
    false
}

/// Excludes `floor`, which returns `SpecInt`.
pub fn is_call_to_vcheck_real_returning_real(e: &Expr) -> bool {
    if let Expr::Call(call) = e {
        if let Expr::Path(ExprPath {
            path, qself: None, ..
        }) = call.func.as_ref()
        {
            let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
            if path.leading_colon.is_some()
                && segs.len() == 3
                && segs[0] == "verus_spec_check"
                && segs[1] == "__vcheck_real"
            {
                return matches!(
                    segs[2].as_str(),
                    "add"
                        | "sub"
                        | "mul"
                        | "div"
                        | "neg"
                        | "lift"
                        | "cast"
                        | "from_int"
                        | "from_f64"
                        | "from_f32"
                        | "from_str"
                );
            }
        }
    }
    false
}

impl<'a> ContractRewriter<'a> {
    /// No-op when no arm produces a `SpecInt`.
    pub fn unify_if_arms_into_spec_int(&self, expr: &mut Expr) {
        if !self.any_arm_is_spec_int(expr) {
            return;
        }
        self.force_arms(expr);
    }

    fn any_arm_is_spec_int(&self, e: &Expr) -> bool {
        if let Expr::If(eif) = e {
            let then_si = match eif.then_branch.stmts.last() {
                Some(verus_syn::Stmt::Expr(t, None)) => self.expr_tail_is_vcheck_int(t),
                _ => false,
            };
            let else_si = match &eif.else_branch {
                Some((_, els)) => {
                    if matches!(els.as_ref(), Expr::If(_)) {
                        self.any_arm_is_spec_int(els.as_ref())
                    } else {
                        self.expr_tail_is_vcheck_int(els.as_ref())
                    }
                }
                None => false,
            };
            then_si || else_si
        } else {
            false
        }
    }

    fn wrap_tail(&self, e: &mut Expr) {
        if self.expr_tail_is_vcheck_int(e) {
            return;
        }
        if let Expr::If(_) = e {
            self.force_arms(e);
            return;
        }
        if let Expr::Block(b) = e {
            if let Some(verus_syn::Stmt::Expr(tail, None)) = b.block.stmts.last_mut() {
                self.wrap_tail(tail);
                return;
            }
        }
        if let Expr::Paren(p) = e {
            self.wrap_tail(p.expr.as_mut());
            return;
        }
        let inner = e.clone();
        *e = verus_syn::parse_quote! { ::verus_spec_check::__vcheck_int::lift(#inner) };
    }

    fn force_arms(&self, e: &mut Expr) {
        if let Expr::If(eif) = e {
            if let Some(verus_syn::Stmt::Expr(tail, None)) = eif.then_branch.stmts.last_mut() {
                self.wrap_tail(tail);
            }
            if let Some((_, els)) = &mut eif.else_branch {
                if matches!(els.as_ref(), Expr::If(_)) {
                    self.force_arms(els.as_mut());
                } else {
                    self.wrap_tail(els.as_mut());
                }
            }
        }
    }
}

impl<'a> ContractRewriter<'a> {
    /// Rewrites a bare param ident to the borrow form the spec-fn companion expects.
    pub fn convert_user_arg(&self, arg: &mut Expr) {
        let inner: &Expr = match &*arg {
            Expr::Unary(u) if matches!(u.op, verus_syn::UnOp::Deref(_)) => u.expr.as_ref(),
            other => other,
        };
        if let Some(name) = ident_of_expr(inner) {
            if let Some(user_ty) = self.tables.user_typed_idents.get(&name) {
                let id = format_ident!("{}", name);
                *arg = verus_syn::parse_quote! {
                    &<#user_ty as ::verus_spec_check::ToExecModel>::to_exec_model(&#id)
                };
                return;
            }
            if let Some(borrow_form) = self.tables.auto_borrow_idents.get(&name) {
                *arg = verus_syn::parse_quote! { #borrow_form };
                return;
            }
        }
    }

    pub fn rewrite_return_deep_view(&self, ret_ident: Ident) -> Expr {
        match &self.return_shape {
            ReturnShape::OwnedVec(_) => {
                verus_syn::parse_quote_spanned! { ret_ident.span() => #ret_ident.as_slice() }
            }
            ReturnShape::OwnedVecDeque(_) => {
                // `VecDeque` has no `as_slice`
                verus_syn::parse_quote_spanned! { ret_ident.span() =>
                    ::verus_spec_check::__vcheck_vecdeque_slice(&#ret_ident).as_slice()
                }
            }
            ReturnShape::OwnedArray(_) => {
                verus_syn::parse_quote_spanned! { ret_ident.span() => #ret_ident.as_slice() }
            }
            ReturnShape::RefSlice(_) | ReturnShape::RefArray(_) => {
                verus_syn::parse_quote_spanned! { ret_ident.span() => #ret_ident }
            }
            ReturnShape::MutRefSlice(_) | ReturnShape::MutRefArray(_) => {
                // mutable slice returns are rebound to owned Vec snapshots after the call
                verus_syn::parse_quote_spanned! { ret_ident.span() => #ret_ident.as_slice() }
            }
            ReturnShape::OwnedUserType(_)
            | ReturnShape::OwnedOption(_)
            | ReturnShape::OwnedResult(_, _)
            | ReturnShape::OwnedHashMap
            | ReturnShape::OwnedHashSet
            | ReturnShape::OwnedBTreeMap
            | ReturnShape::OwnedBTreeSet
            | ReturnShape::OwnedMultiset => {
                verus_syn::parse_quote_spanned! { ret_ident.span() => &#ret_ident }
            }
            ReturnShape::RefUserType(_) => {
                verus_syn::parse_quote_spanned! { ret_ident.span() => #ret_ident }
            }
            ReturnShape::RefPrimitive(_) => {
                verus_syn::parse_quote_spanned! { ret_ident.span() => *#ret_ident }
            }
            ReturnShape::RefStr | ReturnShape::OwnedString => {
                // block syntax trips proptest's format-string scanner inside prop_assert!
                let receiver: Expr = match &self.return_shape {
                    ReturnShape::RefStr => verus_syn::parse_quote_spanned! {
                        ret_ident.span() => &#ret_ident
                    },
                    _ => verus_syn::parse_quote_spanned! {
                        ret_ident.span() => &#ret_ident[..]
                    },
                };
                verus_syn::parse_quote_spanned! { ret_ident.span() =>
                    ::verus_spec_check::__vcheck_str_chars(#receiver).as_slice()
                }
            }
            ReturnShape::Primitive | ReturnShape::Unit => {
                verus_syn::parse_quote_spanned! { ret_ident.span() => #ret_ident }
            }
            ReturnShape::OwnedOrdering | ReturnShape::OwnedOptionOrdering => {
                verus_syn::parse_quote_spanned! { ret_ident.span() => #ret_ident }
            }
            ReturnShape::OpaqueConcretize(_) => {
                // `view(ret)` lowers to `ret.vcheck_realize()` via the view-fn rewrite
                verus_syn::parse_quote_spanned! { ret_ident.span() => #ret_ident }
            }
            ReturnShape::Tuple2(_, _) => {
                // element-wise deep_view isn't wired up, so `ret.0.deep_view()` fails
                verus_syn::parse_quote_spanned! { ret_ident.span() => #ret_ident }
            }
            // drained right after the call, so the cursor is back at the start
            ReturnShape::Iter => {
                verus_syn::parse_quote_spanned! { ret_ident.span() => (0i64, #ret_ident.as_slice()) }
            }
        }
    }
}

pub fn ident_of_expr(expr: &Expr) -> Option<String> {
    if let Expr::Path(ExprPath {
        path, qself: None, ..
    }) = expr
    {
        if path.segments.len() == 1 && matches!(path.segments[0].arguments, PathArguments::None) {
            return Some(path.segments[0].ident.to_string());
        }
    }
    None
}

/// `VcheckPred::models` takes `&T`; quantifier binders are owned, so borrow once.
pub fn pred_borrow_form(e: &Expr) -> Expr {
    match e {
        Expr::Reference(_) => e.clone(),
        _ => verus_syn::parse_quote! { &(#e) },
    }
}

/// Lowered to `&Default::default()` so the comparison typechecks against the borrowed container.
pub fn is_map_set_empty_call(e: &Expr) -> bool {
    let mut cur = e;
    loop {
        match cur {
            Expr::Paren(p) => cur = p.expr.as_ref(),
            Expr::Group(g) => cur = g.expr.as_ref(),
            _ => break,
        }
    }
    if let Expr::Call(call) = cur {
        if !call.args.is_empty() {
            return false;
        }
        if let Expr::Path(ExprPath {
            path, qself: None, ..
        }) = call.func.as_ref()
        {
            let n = path.segments.len();
            if n >= 2 {
                let container = path.segments[n - 2].ident.to_string();
                let method = &path.segments[n - 1];
                return method.ident == "empty"
                    && matches!(method.arguments, PathArguments::None)
                    && matches!(container.as_str(), "Map" | "Set");
            }
        }
    }
    false
}

pub fn spec_int_cast_inner(e: &Expr) -> Option<Expr> {
    let mut cur = e;
    loop {
        match cur {
            Expr::Paren(p) => cur = p.expr.as_ref(),
            Expr::Group(g) => cur = g.expr.as_ref(),
            Expr::Cast(c) => {
                let mut ty_ref: &Type = c.ty.as_ref();
                while let Type::Group(g) = ty_ref {
                    ty_ref = g.elem.as_ref();
                }
                if let Type::Path(tp) = ty_ref {
                    if tp.qself.is_none()
                        && tp.path.leading_colon.is_none()
                        && tp.path.segments.len() == 1
                    {
                        let t = tp.path.segments[0].ident.to_string();
                        if t == "int" || t == "nat" {
                            // `<real> as int` is a floor, handled by the post-recurse floor branch
                            if expr_is_syntactic_real(&c.expr) {
                                return None;
                            }
                            return Some((*c.expr).clone());
                        }
                    }
                }
                return None;
            }
            _ => return None,
        }
    }
}

/// Pre-rewrite check: `x as real` cast or `<n>real` literal.
pub fn expr_is_syntactic_real(e: &Expr) -> bool {
    let mut cur = e;
    loop {
        match cur {
            Expr::Paren(p) => cur = p.expr.as_ref(),
            Expr::Group(g) => cur = g.expr.as_ref(),
            Expr::Cast(c) => {
                let mut ty_ref: &Type = c.ty.as_ref();
                while let Type::Group(g) = ty_ref {
                    ty_ref = g.elem.as_ref();
                }
                if let Type::Path(tp) = ty_ref {
                    if tp.qself.is_none()
                        && tp.path.leading_colon.is_none()
                        && tp.path.segments.len() == 1
                    {
                        return tp.path.segments[0].ident == "real";
                    }
                }
                return false;
            }
            Expr::Lit(verus_syn::ExprLit { lit, .. }) => {
                return match lit {
                    verus_syn::Lit::Int(li) => li.suffix() == "real",
                    verus_syn::Lit::Float(lf) => lf.suffix() == "real",
                    _ => false,
                };
            }
            _ => return false,
        }
    }
}

pub fn rewrite_chained_compare(expr: &Expr) -> Option<Expr> {
    use verus_syn::BinOp;

    fn is_comparison(op: &BinOp) -> bool {
        // excludes `==`: `ret == s@.len() == 0` is a single bool equality, not a chain
        matches!(
            op,
            BinOp::Lt(..) | BinOp::Le(..) | BinOp::Gt(..) | BinOp::Ge(..)
        )
    }

    fn rightmost_compare_rhs(e: &Expr) -> Option<Expr> {
        match e {
            Expr::Binary(b) if is_comparison(&b.op) => Some((*b.right).clone()),
            Expr::Binary(b) if matches!(b.op, BinOp::And(_)) => {
                rightmost_compare_rhs(&b.right)
            }
            Expr::Paren(p) => rightmost_compare_rhs(&p.expr),
            _ => None,
        }
    }

    let outer = match expr {
        Expr::Binary(b) if is_comparison(&b.op) => b,
        _ => return None,
    };

    if let Expr::Binary(inner) = outer.left.as_ref() {
        if is_comparison(&inner.op) {
            let inner_b: Expr = (*inner.right).clone();
            let outer_left: Expr = (*outer.left).clone();
            let op2 = outer.op.clone();
            let outer_right: Expr = (*outer.right).clone();
            let new_right: Expr = verus_syn::parse_quote! { #inner_b #op2 #outer_right };
            return Some(verus_syn::parse_quote! { (#outer_left) && (#new_right) });
        }
    }

    if let Some(pivot) = rightmost_compare_rhs(&outer.left) {
        let outer_left: Expr = (*outer.left).clone();
        let op2 = outer.op.clone();
        let outer_right: Expr = (*outer.right).clone();
        let new_right: Expr = verus_syn::parse_quote! { #pivot #op2 #outer_right };
        return Some(verus_syn::parse_quote! { (#outer_left) && (#new_right) });
    }

    None
}

/// Detects operands already lowered to slices, so `+` routes through `__vcheck_seq_concat`.
pub fn expr_is_slice_call(expr: &Expr) -> bool {
    if let Expr::MethodCall(mc) = expr {
        return mc.method == "as_slice" && mc.args.is_empty();
    }
    false
}

/// `SpecInt` can't be `as`-cast to `usize`; it needs `__vcheck_int::to_usize`.
pub fn expr_is_spec_int_call(expr: &Expr) -> bool {
    if let Expr::Call(c) = expr {
        if let Expr::Path(ExprPath { path, .. }) = c.func.as_ref() {
            return path.segments.iter().any(|s| s.ident == "__vcheck_int");
        }
    }
    false
}

pub fn lower_index_operand(idx: &Expr) -> TokenStream2 {
    if expr_is_spec_int_call(idx) {
        quote! { ::verus_spec_check::__vcheck_int::to_usize(#idx) }
    } else {
        quote! { (#idx) as usize }
    }
}

/// Lowered `seq![...]` literal, so `seq![value] + old@` counts as a sequence `+`.
pub fn expr_is_vec_macro(expr: &Expr) -> bool {
    if let Expr::Macro(m) = expr {
        return m.mac.path.segments.len() == 1 && m.mac.path.segments[0].ident == "vec";
    }
    false
}

pub fn expr_is_seq_operand(expr: &Expr) -> bool {
    expr_is_slice_call(expr) || expr_is_vec_macro(expr)
}

pub fn expr_is_ident(expr: &Expr, ident: &Ident) -> bool {
    if let Expr::Path(ExprPath {
        path, qself: None, ..
    }) = expr
    {
        if path.segments.len() == 1 {
            return &path.segments[0].ident == ident;
        }
    }
    false
}

pub fn return_ident_of(item_fn: &ItemFn) -> Option<Ident> {
    if let ReturnType::Type(_, _, output_pat, _) = &item_fn.sig.output {
        if let Some(boxed) = output_pat.as_ref() {
            return pat_to_ident(&boxed.1);
        }
    }
    None
}

pub fn pat_to_ident(pat: &Pat) -> Option<Ident> {
    match pat {
        Pat::Ident(pi) => Some(pi.ident.clone()),
        Pat::Type(PatType { pat, .. }) => pat_to_ident(pat),
        _ => None,
    }
}
