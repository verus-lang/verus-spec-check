use super::*;

/// `#[vcheck(T = u64, N = 4)]` bindings; types and consts are kept apart since they substitute in different positions.
#[derive(Clone, Default, Debug)]
pub struct Subst {
    pub map: HashMap<String, Type>,
    pub consts: HashMap<String, Expr>,
}

impl Subst {
    pub fn is_empty(&self) -> bool {
        self.map.is_empty() && self.consts.is_empty()
    }

    /// Compares textual renderings, enough for conflict detection.
    pub fn agrees_with(&self, other: &Subst) -> bool {
        if self.map.len() != other.map.len() {
            return false;
        }
        if self.consts.len() != other.consts.len() {
            return false;
        }
        for (k, v) in &self.map {
            match other.map.get(k) {
                Some(v2) if quote!(#v).to_string() == quote!(#v2).to_string() => {}
                _ => return false,
            }
        }
        for (k, v) in &self.consts {
            match other.consts.get(k) {
                Some(v2) if quote!(#v).to_string() == quote!(#v2).to_string() => {}
                _ => return false,
            }
        }
        true
    }

    pub fn render(&self) -> String {
        let mut keys: Vec<(&String, String)> = self
            .map
            .iter()
            .map(|(k, v)| (k, format!("{}", quote!(#v))))
            .chain(
                self.consts
                    .iter()
                    .map(|(k, v)| (k, format!("{}", quote!(#v)))),
            )
            .collect();
        keys.sort_by(|a, b| a.0.cmp(b.0));
        keys.iter()
            .map(|(k, v)| format!("{} = {}", k, v))
            .collect::<Vec<_>>()
            .join(", ")
    }
}

/// The keys of `#[vcheck(...)]` that select options rather than bind generic parameters
pub const VCHECK_OPTION_KEYS: &[&str] = &["mode", "backend", "miri", "unwind", "collection_max"];

/// Parses `#[vcheck(K = T, ...)]`; `None` for bare `#[vcheck]`. Type-vs-const is decided later from the item's generics.
pub fn parse_marker_subst(attr: &Attribute) -> Option<Subst> {
    let tokens = match &attr.meta {
        Meta::Path(_) => return None,
        Meta::List(list) => list.tokens.clone(),
        Meta::NameValue(_) => return None,
    };
    use verus_syn::parse::Parser;
    use verus_syn::punctuated::Punctuated;
    use verus_syn::Token;

    /// RHS kept as raw tokens so it can be re-parsed as `Type` then `Expr`.
    struct Pair {
        key: Ident,
        _eq: Token![=],
        value: TokenStream2,
    }
    impl verus_syn::parse::Parse for Pair {
        fn parse(input: verus_syn::parse::ParseStream) -> verus_syn::parse::Result<Self> {
            let key: Ident = input.parse()?;
            let _eq: Token![=] = input.parse()?;
            let value: TokenStream2 = input.step(|cursor| {
                let mut acc = TokenStream2::new();
                let mut cur = *cursor;
                while let Some((tt, next)) = cur.token_tree() {
                    if let proc_macro2::TokenTree::Punct(p) = &tt {
                        if p.as_char() == ',' {
                            return Ok((acc, cur));
                        }
                    }
                    acc.extend(std::iter::once(tt));
                    cur = next;
                }
                Ok((acc, cur))
            })?;
            Ok(Pair { key, _eq, value })
        }
    }

    let parser =
        |s: verus_syn::parse::ParseStream| Punctuated::<Pair, Token![,]>::parse_terminated(s);
    let pairs = match parser.parse2(tokens) {
        Ok(p) => p,
        Err(_) => return Some(Subst::default()),
    };
    let mut map = HashMap::new();
    let mut consts = HashMap::new();
    for p in pairs {
        // The options of `#[vcheck(...)]` are not generic arguments: substituting them
        // would replace a parameter or variable of the same name in the contract.
        if VCHECK_OPTION_KEYS.contains(&p.key.to_string().as_str()) {
            continue;
        }
        // Prefer Type; `N = 4` fails it and falls to Expr.
        let v_ts = p.value.clone();
        if let Ok(ty) = verus_syn::parse2::<Type>(v_ts.clone()) {
            map.insert(p.key.to_string(), ty);
        } else if let Ok(e) = verus_syn::parse2::<Expr>(v_ts) {
            consts.insert(p.key.to_string(), e);
        }
        // Unparseable RHS dropped; downstream errors fire on use.
    }
    Some(Subst { map, consts })
}

pub fn item_marker_subst(item: &Item, name: &str) -> Option<Subst> {
    item_attrs(item)?
        .iter()
        .find(|a| attr_is(a, name))
        .and_then(parse_marker_subst)
}

pub fn impl_fn_marker_subst(f: &verus_syn::ImplItemFn, name: &str) -> Option<Subst> {
    f.attrs
        .iter()
        .find(|a| attr_is(a, name))
        .and_then(parse_marker_subst)
}

pub fn item_type_params(item: &Item) -> Vec<Ident> {
    let generics: Option<&Generics> = match item {
        Item::Struct(s) => Some(&s.generics),
        Item::Enum(e) => Some(&e.generics),
        Item::Impl(im) => Some(&im.generics),
        Item::Fn(f) => Some(&f.sig.generics),
        _ => None,
    };
    generics
        .map(|g| {
            g.params
                .iter()
                .filter_map(|p| match p {
                    GenericParam::Type(tp) => Some(tp.ident.clone()),
                    _ => None,
                })
                .collect()
        })
        .unwrap_or_default()
}

pub fn item_const_params(item: &Item) -> Vec<Ident> {
    let generics: Option<&Generics> = match item {
        Item::Struct(s) => Some(&s.generics),
        Item::Enum(e) => Some(&e.generics),
        Item::Impl(im) => Some(&im.generics),
        Item::Fn(f) => Some(&f.sig.generics),
        _ => None,
    };
    generics
        .map(|g| {
            g.params
                .iter()
                .filter_map(|p| match p {
                    GenericParam::Const(cp) => Some(cp.ident.clone()),
                    _ => None,
                })
                .collect()
        })
        .unwrap_or_default()
}

pub fn item_display_name(item: &Item) -> String {
    match item {
        Item::Struct(s) => s.ident.to_string(),
        Item::Enum(e) => e.ident.to_string(),
        Item::Fn(f) => f.sig.ident.to_string(),
        Item::Impl(im) => {
            if let Type::Path(tp) = im.self_ty.as_ref() {
                if let Some(seg) = tp.path.segments.last() {
                    return format!("impl {}", seg.ident);
                }
            }
            "impl".into()
        }
        _ => "item".into(),
    }
}

/// After monomorphization `Cell<V>` becomes `Cell`, so `Cell<u64>` references must lose their args.
pub fn strip_type_args_for_names(item: &mut Item, names: &HashSet<String>) {
    if names.is_empty() {
        return;
    }
    struct R<'a> {
        names: &'a HashSet<String>,
    }
    impl<'a> VisitMut for R<'a> {
        fn visit_type_path_mut(&mut self, tp: &mut verus_syn::TypePath) {
            if tp.qself.is_none() && tp.path.segments.len() == 1 {
                let seg = &mut tp.path.segments[0];
                if self.names.contains(&seg.ident.to_string()) {
                    seg.arguments = PathArguments::None;
                }
            }
            verus_syn::visit_mut::visit_type_path_mut(self, tp);
        }
        fn visit_expr_path_mut(&mut self, p: &mut ExprPath) {
            for seg in p.path.segments.iter_mut() {
                if self.names.contains(&seg.ident.to_string()) {
                    seg.arguments = PathArguments::None;
                }
            }
            verus_syn::visit_mut::visit_expr_path_mut(self, p);
        }
    }
    R { names }.visit_item_mut(item);
}

pub fn substitute_type(ty: &mut Type, subst: &Subst) {
    if subst.is_empty() {
        return;
    }
    struct R<'a> {
        subst: &'a Subst,
    }
    impl<'a> VisitMut for R<'a> {
        fn visit_type_mut(&mut self, t: &mut Type) {
            // Replace the whole node, since `T<X>` is meaningless if `T` becomes a primitive.
            if let Type::Path(tp) = t {
                if tp.qself.is_none()
                    && tp.path.leading_colon.is_none()
                    && tp.path.segments.len() == 1
                    && matches!(tp.path.segments[0].arguments, PathArguments::None)
                {
                    let name = tp.path.segments[0].ident.to_string();
                    if let Some(replacement) = self.subst.map.get(&name) {
                        *t = replacement.clone();
                        return;
                    }
                }
            }
            if let Type::Array(arr) = t {
                substitute_const_expr(&mut arr.len, self.subst);
            }
            verus_syn::visit_mut::visit_type_mut(self, t);
        }
        fn visit_path_arguments_mut(&mut self, args: &mut PathArguments) {
            // Handled here because `visit_expr_mut` only reaches const positions via this path.
            if let PathArguments::AngleBracketed(ab) = args {
                for arg in ab.args.iter_mut() {
                    if let GenericArgument::Const(e) = arg {
                        substitute_const_expr(e, self.subst);
                    }
                }
            }
            verus_syn::visit_mut::visit_path_arguments_mut(self, args);
        }
    }
    R { subst }.visit_type_mut(ty);
}

pub fn substitute_const_expr(e: &mut Expr, subst: &Subst) {
    if subst.consts.is_empty() {
        return;
    }
    if let Expr::Path(p) = e {
        if p.qself.is_none()
            && p.path.leading_colon.is_none()
            && p.path.segments.len() == 1
            && matches!(p.path.segments[0].arguments, PathArguments::None)
        {
            let name = p.path.segments[0].ident.to_string();
            if let Some(replacement) = subst.consts.get(&name) {
                *e = replacement.clone();
            }
        }
    }
}

/// Substitutes everywhere, then strips the bound params so the item is monomorphic.
pub fn substitute_item(item: &mut Item, subst: &Subst) {
    if subst.is_empty() {
        return;
    }
    struct R<'a> {
        subst: &'a Subst,
    }
    impl<'a> VisitMut for R<'a> {
        fn visit_type_mut(&mut self, t: &mut Type) {
            substitute_type(t, self.subst);
            // substitute_type already walks the subtree
        }
        fn visit_expr_path_mut(&mut self, p: &mut ExprPath) {
            for seg in p.path.segments.iter_mut() {
                if let PathArguments::AngleBracketed(ab) = &mut seg.arguments {
                    for arg in ab.args.iter_mut() {
                        match arg {
                            GenericArgument::Type(t) => {
                                // A const-param ident in turbofish parses as a Type; rewrite it to Const.
                                let const_replacement = match &t {
                                    Type::Path(tp)
                                        if tp.qself.is_none()
                                            && tp.path.segments.len() == 1
                                            && matches!(
                                                tp.path.segments[0].arguments,
                                                PathArguments::None
                                            ) =>
                                    {
                                        self.subst
                                            .consts
                                            .get(&tp.path.segments[0].ident.to_string())
                                            .cloned()
                                    }
                                    _ => None,
                                };
                                if let Some(e) = const_replacement {
                                    *arg = GenericArgument::Const(e);
                                } else {
                                    substitute_type(t, self.subst);
                                }
                            }
                            GenericArgument::Const(e) => {
                                substitute_const_expr(e, self.subst);
                            }
                            _ => {}
                        }
                    }
                }
            }
            verus_syn::visit_mut::visit_expr_path_mut(self, p);
        }
    }
    R { subst }.visit_item_mut(item);
    strip_substituted_generics(item, subst);
}

pub fn strip_substituted_generics(item: &mut Item, subst: &Subst) {
    let generics: Option<&mut Generics> = match item {
        Item::Struct(s) => Some(&mut s.generics),
        Item::Enum(e) => Some(&mut e.generics),
        Item::Impl(im) => Some(&mut im.generics),
        Item::Fn(f) => Some(&mut f.sig.generics),
        _ => None,
    };
    if let Some(g) = generics {
        let keep = |p: &GenericParam| -> bool {
            match p {
                GenericParam::Type(tp) => !subst.map.contains_key(&tp.ident.to_string()),
                GenericParam::Const(cp) => !subst.consts.contains_key(&cp.ident.to_string()),
                _ => true,
            }
        };
        let new_params: verus_syn::punctuated::Punctuated<_, _> =
            g.params.iter().filter(|p| keep(p)).cloned().collect();
        g.params = new_params;
        if g.params.is_empty() {
            g.lt_token = None;
            g.gt_token = None;
        }
        // Selective bound pruning is fragile; rustc catches leftovers.
        if let Some(wc) = &mut g.where_clause {
            let preds: verus_syn::punctuated::Punctuated<_, _> = wc
                .predicates
                .iter()
                .filter(|pred| match pred {
                    verus_syn::WherePredicate::Type(pt) => {
                        !type_is_fully_substituted(&pt.bounded_ty, subst)
                    }
                    _ => true,
                })
                .cloned()
                .collect();
            wc.predicates = preds;
        }
        if g.where_clause
            .as_ref()
            .map_or(false, |wc| wc.predicates.is_empty())
        {
            g.where_clause = None;
        }
    }
    if let Item::Impl(im) = item {
        substitute_type(&mut im.self_ty, subst);
        if let Some((_, path, _)) = &mut im.trait_ {
            for seg in path.segments.iter_mut() {
                if let PathArguments::AngleBracketed(ab) = &mut seg.arguments {
                    for arg in ab.args.iter_mut() {
                        if let GenericArgument::Type(t) = arg {
                            substitute_type(t, subst);
                        }
                    }
                }
            }
        }
        for ii in &mut im.items {
            if let ImplItem::Fn(f) = ii {
                substitute_signature(&mut f.sig, subst);
            }
        }
    }
    if let Item::Fn(f) = item {
        substitute_signature(&mut f.sig, subst);
    }
}

pub fn substitute_signature(sig: &mut verus_syn::Signature, subst: &Subst) {
    if subst.is_empty() {
        return;
    }
    if let Some(req) = &mut sig.spec.requires {
        for e in req.exprs.exprs.iter_mut() {
            substitute_expr_types(e, subst);
        }
    }
    if let Some(ens) = &mut sig.spec.ensures {
        for e in ens.exprs.exprs.iter_mut() {
            substitute_expr_types(e, subst);
        }
    }
}

pub fn substitute_expr_types(expr: &mut Expr, subst: &Subst) {
    struct R<'a> {
        subst: &'a Subst,
    }
    impl<'a> VisitMut for R<'a> {
        fn visit_type_mut(&mut self, t: &mut Type) {
            substitute_type(t, self.subst);
        }
        fn visit_expr_mut(&mut self, e: &mut Expr) {
            // Recurse first so the replacement is not revisited.
            verus_syn::visit_mut::visit_expr_mut(self, e);
            substitute_const_expr(e, self.subst);
        }
    }
    R { subst }.visit_expr_mut(expr);
}

pub fn type_is_fully_substituted(ty: &Type, subst: &Subst) -> bool {
    if let Type::Path(tp) = ty {
        if tp.qself.is_none() && tp.path.segments.len() == 1 {
            let name = tp.path.segments[0].ident.to_string();
            return subst.map.contains_key(&name);
        }
    }
    false
}

pub fn resolve_type_under(ty: &Type, subst: &Subst) -> Type {
    let mut copy = ty.clone();
    substitute_type(&mut copy, subst);
    copy
}

/// Best-effort guess for the missing-instantiation diagnostic; rustc reports bound mismatches.
pub fn suggest_default_type(_param: &Ident, bounds: &[String]) -> Type {
    let _ = bounds;
    verus_syn::parse_quote!(u32)
}

#[cfg(test)]
mod option_key_tests {
    use super::*;

    /// The options of `#[vcheck(...)]` select how the harness runs; they do not bind
    /// generic parameters, so they must not replace a parameter of the same name.
    #[test]
    fn options_are_not_substitutions() {
        let attr: Attribute = verus_syn::parse_quote! {
            #[vcheck(mode = "kani", T = u8, N = 3, unwind = 34, collection_max = 4, miri = "skip", backend = "bolero")]
        };
        let s = parse_marker_subst(&attr).unwrap();
        assert_eq!(s.map.keys().collect::<Vec<_>>(), vec!["T"]);
        assert_eq!(s.consts.keys().collect::<Vec<_>>(), vec!["N"]);
    }
}
