use super::*;

// Exec records: user types whose fields exec_spec cannot mirror

/// How a user-type field participates in sampling and modelling.
#[derive(Clone, Debug)]
pub enum FieldKind {
    /// Primitive or user type, mirrored field-for-field by exec_spec.
    Elem(ParamElem),
    /// `Option`/`Result` over primitives, which exec_spec mirrors verbatim.
    MirrorContainer,
    /// Exec-only container (`Vec`, `String`, maps, ...); forces an exec record.
    ExecContainer,
}

/// Classify a struct/enum field type.
pub fn classify_field(ty: &Type, user_types: &HashSet<String>) -> Result<FieldKind, Error> {
    // String is element-like elsewhere but has no exec_spec field mirror
    if let Type::Path(tp) = peel_type_group(ty) {
        if tp.qself.is_none() && tp.path.segments.len() == 1 && tp.path.segments[0].ident == "String" {
            return Ok(FieldKind::ExecContainer);
        }
    }
    if let Ok(elem) = classify_param_elem(ty, user_types) {
        return Ok(FieldKind::Elem(elem));
    }
    let unsupported = || {
        Error::new_spanned(
            ty,
            "verus_spec_check: unsupported field type. Supported: primitives, user-defined \
             structs/enums, and `Vec<E>`, `VecDeque<E>`, `Option<E>`, `Result<T, E>`, \
             `HashMap<K, V>`, `HashSet<E>`, `BTreeMap<K, V>`, `BTreeSet<E>`, `String` \
             over those element types",
        )
    };
    match classify_param_type(ty, user_types).map_err(|_| unsupported())? {
        ParamShape::OwnedOption(ParamElem::Primitive(_))
        | ParamShape::OwnedResult(ParamElem::Primitive(_), ParamElem::Primitive(_)) => {
            Ok(FieldKind::MirrorContainer)
        }
        ParamShape::OwnedVec(_)
        | ParamShape::OwnedVecDeque(_)
        | ParamShape::OwnedOption(_)
        | ParamShape::OwnedResult(_, _)
        | ParamShape::OwnedHashMap(_, _)
        | ParamShape::OwnedHashSet(_)
        | ParamShape::OwnedBTreeMap(_, _)
        | ParamShape::OwnedBTreeSet(_)
        | ParamShape::OwnedString => Ok(FieldKind::ExecContainer),
        _ => Err(unsupported()),
    }
}

/// The type a field is sampled as.
pub fn field_harness_type(ty: &Type, user_types: &HashSet<String>) -> Result<TokenStream2, Error> {
    Ok(match classify_field(ty, user_types)? {
        FieldKind::Elem(elem) => elem.harness_type(),
        FieldKind::MirrorContainer | FieldKind::ExecContainer => {
            let ty = peel_type_group(ty);
            quote! { #ty }
        }
    })
}

fn peel_type_group(ty: &Type) -> &Type {
    match ty {
        Type::Group(g) => peel_type_group(&g.elem),
        Type::Paren(p) => peel_type_group(&p.elem),
        other => other,
    }
}

fn user_type_fields(ut: &UserType) -> Vec<&verus_syn::Field> {
    match ut {
        UserType::Struct(s) => s.fields.iter().collect(),
        UserType::Enum(e) => e.variants.iter().flat_map(|v| v.fields.iter()).collect(),
    }
}

fn user_type_ident(ut: &UserType) -> &Ident {
    match ut {
        UserType::Struct(s) => &s.ident,
        UserType::Enum(e) => &e.ident,
    }
}

/// Names of the exec records among `types`, closed over nesting.
pub fn compute_exec_records(types: &[UserType], user_types: &HashSet<String>) -> HashSet<String> {
    let mut records: HashSet<String> = HashSet::new();
    loop {
        let before = records.len();
        for ut in types {
            let name = user_type_ident(ut).to_string();
            if records.contains(&name) {
                continue;
            }
            let is_record = user_type_fields(ut).iter().any(|f| {
                match classify_field(&f.ty, user_types) {
                    Ok(FieldKind::ExecContainer) => true,
                    Ok(FieldKind::Elem(ParamElem::UserType(n))) => records.contains(&n.to_string()),
                    _ => false,
                }
            });
            if is_record {
                records.insert(name);
            }
        }
        if records.len() == before {
            return records;
        }
    }
}

thread_local! {
    /// Exec record name -> (field member, field type); enum records have no fields.
    static EXEC_RECORDS: std::cell::RefCell<HashMap<String, Vec<(String, Type)>>> =
        std::cell::RefCell::new(HashMap::new());
    /// All user type names of the current expansion.
    static RECORD_USER_TYPES: std::cell::RefCell<HashSet<String>> =
        std::cell::RefCell::new(HashSet::new());
    /// Spec fns over exec records, which have no exec companion.
    static RECORD_SPEC_FNS: std::cell::RefCell<HashSet<String>> =
        std::cell::RefCell::new(HashSet::new());
}

pub fn register_record_spec_fn(name: String) {
    RECORD_SPEC_FNS.with(|s| {
        s.borrow_mut().insert(name);
    });
}

pub fn is_record_spec_fn(name: &str) -> bool {
    RECORD_SPEC_FNS.with(|s| s.borrow().contains(name))
}

/// Replacement for a contract call to a spec fn over an exec record.
pub fn record_spec_fn_call_error(name: &str) -> Expr {
    let msg = format!(
        "verus_spec_check: the contract calls spec fn `{name}`, which takes or returns a type with \
         exec-only fields (e.g. `Vec`, `String`, maps). Such spec fns have no runnable companion. \
         Inline the property over the fields (e.g. `s.data@.len() > 0`) in the contract instead."
    );
    verus_syn::parse_quote! { ::core::compile_error!(#msg) }
}

/// Reset and fill the registry for one expansion.
pub fn register_exec_records(
    types: &[UserType],
    records: &HashSet<String>,
    user_types: &HashSet<String>,
) {
    EXEC_RECORDS.with(|r| {
        let mut r = r.borrow_mut();
        r.clear();
        for ut in types {
            let name = user_type_ident(ut).to_string();
            if !records.contains(&name) {
                continue;
            }
            let fields = match ut {
                UserType::Struct(s) => s
                    .fields
                    .iter()
                    .enumerate()
                    .map(|(i, f)| {
                        let member = f
                            .ident
                            .as_ref()
                            .map(|id| id.to_string())
                            .unwrap_or_else(|| i.to_string());
                        (member, f.ty.clone())
                    })
                    .collect(),
                UserType::Enum(_) => Vec::new(),
            };
            r.insert(name, fields);
        }
    });
    RECORD_USER_TYPES.with(|u| *u.borrow_mut() = user_types.clone());
    RECORD_SPEC_FNS.with(|s| s.borrow_mut().clear());
}

pub fn is_exec_record(name: &str) -> bool {
    EXEC_RECORDS.with(|r| r.borrow().contains_key(name))
}

/// Declared type of `<record>.<member>`.
pub fn exec_record_field_type(record: &str, member: &verus_syn::Member) -> Option<Type> {
    let key = match member {
        verus_syn::Member::Named(id) => id.to_string(),
        verus_syn::Member::Unnamed(idx) => idx.index.to_string(),
    };
    EXEC_RECORDS.with(|r| {
        r.borrow()
            .get(record)?
            .iter()
            .find(|(m, _)| *m == key)
            .map(|(_, t)| t.clone())
    })
}

fn record_user_types() -> HashSet<String> {
    RECORD_USER_TYPES.with(|u| u.borrow().clone())
}

/// Shape of an exec record field, as a parameter of that type would get.
pub fn exec_field_shape(field_ty: &Type) -> Option<ParamShape> {
    classify_param_type(field_ty, &record_user_types()).ok()
}

/// User type name of a field, if it holds one.
pub fn exec_field_user_type(field_ty: &Type) -> Option<Ident> {
    match exec_field_shape(field_ty)? {
        ParamShape::OwnedUserType(n) => Some(n),
        _ => None,
    }
}

/// Runtime form of `<place>@` for an exec record field of type `field_ty`.
pub fn exec_field_view_form(field_ty: &Type, place: &Expr) -> Option<Expr> {
    let form: Expr = match exec_field_shape(field_ty)? {
        ParamShape::Primitive(_) => verus_syn::parse_quote! { #place },
        ParamShape::OwnedVec(_) => verus_syn::parse_quote! { #place.as_slice() },
        ParamShape::OwnedVecDeque(_) => verus_syn::parse_quote! {
            ::verus_spec_check::__vcheck_vecdeque_slice(&#place).as_slice()
        },
        ParamShape::OwnedString => verus_syn::parse_quote! {
            ::verus_spec_check::__vcheck_str_chars(&#place).as_slice()
        },
        ParamShape::OwnedOption(_)
        | ParamShape::OwnedResult(_, _)
        | ParamShape::OwnedHashMap(_, _)
        | ParamShape::OwnedHashSet(_)
        | ParamShape::OwnedBTreeMap(_, _)
        | ParamShape::OwnedBTreeSet(_) => verus_syn::parse_quote! { &#place },
        ParamShape::OwnedUserType(n) if is_exec_record(&n.to_string()) => {
            verus_syn::parse_quote! { &#place }
        }
        ParamShape::OwnedUserType(n) => verus_syn::parse_quote! {
            &<#n as ::verus_spec_check::ToExecModel>::to_exec_model(&#place)
        },
        _ => return None,
    };
    Some(form)
}

/// Map/set kind of an exec record field, for view-op routing.
pub fn exec_field_mapset_kind(field_ty: &Type) -> Option<MapSetKind> {
    match exec_field_shape(field_ty)? {
        ParamShape::OwnedHashMap(_, _) | ParamShape::OwnedBTreeMap(_, _) => Some(MapSetKind::Map),
        ParamShape::OwnedHashSet(_) | ParamShape::OwnedBTreeSet(_) => Some(MapSetKind::Set),
        _ => None,
    }
}

/// Spec-side type of an exec record field's view.
pub fn exec_field_spec_type(field_ty: &Type) -> Option<TokenStream2> {
    exec_field_shape(field_ty).map(|s| s.spec_type())
}

/// Does `tokens` name any of `names` as an identifier?
pub fn tokens_mention_any(tokens: TokenStream2, names: &HashSet<String>) -> Option<Ident> {
    for tt in tokens {
        match tt {
            proc_macro2::TokenTree::Ident(id) if names.contains(&id.to_string()) => {
                return Some(id);
            }
            proc_macro2::TokenTree::Group(g) => {
                if let Some(id) = tokens_mention_any(g.stream(), names) {
                    return Some(id);
                }
            }
            _ => {}
        }
    }
    None
}
