use super::*;

pub struct VcheckItems(pub Vec<Item>);

impl Parse for VcheckItems {
    fn parse(input: ParseStream) -> verus_syn::parse::Result<VcheckItems> {
        let mut items = Vec::new();
        while !input.is_empty() {
            items.push(input.parse()?);
        }
        Ok(VcheckItems(items))
    }
}

/// User-defined struct or enum, kept for strategy emission.
#[derive(Clone)]
pub enum UserType {
    Struct(ItemStruct),
    Enum(ItemEnum),
}

impl UserType {
    pub fn name(&self) -> &Ident {
        match self {
            UserType::Struct(s) => &s.ident,
            UserType::Enum(e) => &e.ident,
        }
    }
}

/// Harness options read from a target's `#[vcheck(...)]` marker.
#[derive(Clone, Copy, Default)]
pub struct TargetConfig {
    /// Emitted as `#[cfg_attr(miri, ignore)]`.
    pub miri_skip: bool,
    pub backend: crate::vcheck_attr::VcheckBackend,
    /// `None` on the proptest backend; both modes emit identical code.
    pub bolero_mode: Option<crate::vcheck_attr::VcheckBoleroMode>,
    /// `#[vcheck(mode = "kani", ...)]` options, emitted as Kani attributes on the harness.
    pub kani: crate::vcheck_attr::KaniOptions,
    /// Only here as an inline-assert context; no regular `vcheck_<fn>` harness.
    pub skip_regular_harness: bool,
}

impl TargetConfig {
    pub fn from_attrs(attrs: &[verus_syn::Attribute]) -> Self {
        use crate::vcheck_attr as attr;
        TargetConfig {
            miri_skip: attr::vcheck_miri_mode_from_attrs(attrs).should_skip_under_miri(),
            backend: attr::vcheck_backend_from_attrs(attrs),
            bolero_mode: attr::vcheck_bolero_mode_from_attrs(attrs),
            kani: attr::vcheck_kani_options_from_attrs(attrs),
            skip_regular_harness: attr::attrs_have_skip_regular_harness_sentinel(attrs),
        }
    }
}

/// Contract-bearing free fn or `&self` method on an `Exec*` type.
#[derive(Clone)]
pub enum ContractTarget {
    FreeFn {
        item_fn: ItemFn,
        config: TargetConfig,
    },
    Method {
        self_ty: Ident,
        method: verus_syn::ImplItemFn,
        config: TargetConfig,
    },
}

impl ContractTarget {
    pub fn config(&self) -> &TargetConfig {
        match self {
            ContractTarget::FreeFn { config, .. } | ContractTarget::Method { config, .. } => config,
        }
    }
}

pub struct Classified {
    pub passthrough_items: Vec<Item>,
    pub engine_items: Vec<Item>,
    /// For the contract rewriter's call-site renaming.
    pub spec_fn_names: HashSet<String>,
    pub user_types: Vec<UserType>,
    pub user_type_names: HashSet<String>,
    pub contract_targets: Vec<ContractTarget>,
    pub external_provide_bodies: Vec<TokenStream2>,
    /// Runtime fn name to spec fn name, from `#[verifier::when_used_as_spec]`.
    pub when_used_as_spec_redirect: HashMap<String, String>,
    pub cov_mutate_targets: Vec<CovMutateTarget>,
    pub cov_fuzz_targets: Vec<CovFuzzTarget>,
    pub inline_assert_targets: Vec<InlineAssertContext>,
    /// Surfaced before emission, since exec_spec would mangle them into "unsupported item".
    pub contract_errors: Vec<Error>,
}

#[derive(Clone)]
pub struct InlineAssertContext {
    pub target: crate::vcheck_assert::InlineAssertTarget,
    pub enclosing: Option<ContractTarget>,
}

#[derive(Clone, Debug)]
pub struct CovMutateTarget {
    /// Qualified for impl methods, e.g. `Counter::step`.
    pub fn_name: String,
    pub fn_ident: String,
    /// Kill-rate percent below which the report test panics.
    pub threshold: Option<u8>,
    /// Record the target but run no mutants.
    pub skip: bool,
    pub body_source: CovMutateBodySource,
}

/// Body source shared by cov_mutate and cov_fuzz.
#[derive(Clone, Debug)]
pub enum CovMutateBodySource {
    FreeFn(verus_syn::ItemFn),
    Method {
        self_ty: Ident,
        method: verus_syn::ImplItemFn,
    },
}

#[derive(Clone, Debug)]
pub struct CovFuzzTarget {
    /// Qualified for impl methods, e.g. `Counter::step`.
    pub fn_name: String,
    pub fn_ident: String,
    /// Branch-coverage percent below which the report test panics.
    pub threshold: Option<u8>,
    /// Record the target but run no search.
    pub skip: bool,
    /// `assume_specification` target path (e.g. `u32::checked_add`); measured externally since there is no local body.
    pub external: Option<String>,
    /// Original generic params, recovered from a doc sentinel since substitution erases them.
    pub generic_type_params: Vec<String>,
    pub body_source: CovMutateBodySource,
}

pub fn extract_when_used_as_spec(attrs: &[verus_syn::Attribute]) -> Option<String> {
    for attr in attrs {
        let path = attr.path();
        if path.leading_colon.is_some() {
            continue;
        }
        let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
        let segs: Vec<&str> = segs.iter().map(|s| s.as_str()).collect();
        if !matches!(&segs[..], ["verifier", "when_used_as_spec"]) {
            continue;
        }
        if let verus_syn::Meta::List(list) = &attr.meta {
            if let Ok(id) = verus_syn::parse2::<Ident>(list.tokens.clone()) {
                return Some(id.to_string());
            }
        }
    }
    None
}

/// Accepts bare, `contrib::`, or `vstd::contrib::` paths.
pub fn macro_path_is_external_provide(path: &verus_syn::Path) -> bool {
    if path.leading_colon.is_some() {
        return false;
    }
    let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    let segs: Vec<&str> = segs.iter().map(|s| s.as_str()).collect();
    matches!(
        &segs[..],
        ["external_vcheck_provide"]
            | ["contrib", "external_vcheck_provide"]
            | ["vstd", "contrib", "external_vcheck_provide"]
    )
}

pub fn attr_is_vcheck_cov_mutate(attr: &verus_syn::Attribute) -> bool {
    let path = attr.path();
    if path.leading_colon.is_some() {
        return false;
    }
    let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    let segs: Vec<&str> = segs.iter().map(|s| s.as_str()).collect();
    matches!(
        &segs[..],
        ["vcheck_cov_mutate"] | ["contrib", "vcheck_cov_mutate"] | ["vstd", "contrib", "vcheck_cov_mutate"]
    )
}

/// Unparseable args are ignored so the attribute never breaks a build.
#[derive(Clone, Debug, Default)]
pub struct CovMutateAttrOpts {
    pub threshold: Option<u8>,
    pub skip: bool,
}

pub fn parse_vcheck_cov_mutate_attr(attr: &verus_syn::Attribute) -> Option<CovMutateAttrOpts> {
    if !attr_is_vcheck_cov_mutate(attr) {
        return None;
    }
    let mut opts = CovMutateAttrOpts::default();
    let tokens = match &attr.meta {
        verus_syn::Meta::Path(_) => return Some(opts),
        verus_syn::Meta::List(list) => list.tokens.clone(),
        verus_syn::Meta::NameValue(_) => return Some(opts),
    };
    use verus_syn::parse::Parser;
    use verus_syn::punctuated::Punctuated;
    use verus_syn::Token;

    enum CovMutateArg {
        Threshold(u8),
        Skip,
    }
    impl verus_syn::parse::Parse for CovMutateArg {
        fn parse(input: verus_syn::parse::ParseStream) -> verus_syn::parse::Result<Self> {
            let key: Ident = input.parse()?;
            match key.to_string().as_str() {
                "skip" => Ok(CovMutateArg::Skip),
                "threshold" => {
                    let _eq: Token![=] = input.parse()?;
                    let lit: verus_syn::LitInt = input.parse()?;
                    let n: u64 = lit.base10_parse()?;
                    if n > 100 {
                        return Err(verus_syn::Error::new_spanned(
                            lit,
                            "verus_spec_check: vcheck_cov_mutate threshold must be 0..=100",
                        ));
                    }
                    Ok(CovMutateArg::Threshold(n as u8))
                }
                other => Err(verus_syn::Error::new_spanned(
                    key,
                    format!(
                        "verus_spec_check: unrecognized vcheck_cov_mutate option `{other}`. \
Supported: `skip`, `threshold = <0..=100>`."
                    ),
                )),
            }
        }
    }

    let parser = |s: verus_syn::parse::ParseStream| {
        Punctuated::<CovMutateArg, Token![,]>::parse_terminated(s)
    };
    if let Ok(args) = parser.parse2(tokens) {
        for a in args {
            match a {
                CovMutateArg::Threshold(n) => opts.threshold = Some(n),
                CovMutateArg::Skip => opts.skip = true,
            }
        }
    }
    Some(opts)
}

pub fn attr_is_vcheck_cov_fuzz(attr: &verus_syn::Attribute) -> bool {
    let path = attr.path();
    if path.leading_colon.is_some() {
        return false;
    }
    let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    let segs: Vec<&str> = segs.iter().map(|s| s.as_str()).collect();
    matches!(
        &segs[..],
        ["vcheck_cov_fuzz"] | ["contrib", "vcheck_cov_fuzz"] | ["vstd", "contrib", "vcheck_cov_fuzz"]
    )
}

#[derive(Clone, Debug, Default)]
pub struct CovFuzzAttrOpts {
    pub threshold: Option<u8>,
    pub skip: bool,
}

/// Malformed syntax is an error rather than silently dropping a requested gate.
pub fn parse_vcheck_cov_fuzz_attr(
    attr: &verus_syn::Attribute,
) -> Option<Result<CovFuzzAttrOpts, Error>> {
    if !attr_is_vcheck_cov_fuzz(attr) {
        return None;
    }
    let mut opts = CovFuzzAttrOpts::default();
    let tokens = match &attr.meta {
        verus_syn::Meta::Path(_) => return Some(Ok(opts)),
        verus_syn::Meta::List(list) => list.tokens.clone(),
        verus_syn::Meta::NameValue(value) => {
            return Some(Err(Error::new_spanned(
                value,
                "verus_spec_check: expected #[vcheck_cov_fuzz(...)]",
            )))
        }
    };
    use verus_syn::parse::Parser;
    use verus_syn::punctuated::Punctuated;
    use verus_syn::Token;

    enum CovFuzzArg {
        Threshold(u8),
        Skip,
    }
    impl verus_syn::parse::Parse for CovFuzzArg {
        fn parse(input: verus_syn::parse::ParseStream) -> verus_syn::parse::Result<Self> {
            let key: Ident = input.parse()?;
            match key.to_string().as_str() {
                "skip" => Ok(CovFuzzArg::Skip),
                "threshold" => {
                    let _eq: Token![=] = input.parse()?;
                    let lit: verus_syn::LitInt = input.parse()?;
                    let n: u64 = lit.base10_parse()?;
                    if n > 100 {
                        return Err(verus_syn::Error::new_spanned(
                            lit,
                            "verus_spec_check: vcheck_cov_fuzz threshold must be 0..=100",
                        ));
                    }
                    Ok(CovFuzzArg::Threshold(n as u8))
                }
                other => Err(verus_syn::Error::new_spanned(
                    key,
                    format!(
                        "verus_spec_check: unrecognized vcheck_cov_fuzz option `{other}`. \
Supported: `skip`, `threshold = <0..=100>`."
                    ),
                )),
            }
        }
    }

    let parser =
        |s: verus_syn::parse::ParseStream| Punctuated::<CovFuzzArg, Token![,]>::parse_terminated(s);
    let args = match parser.parse2(tokens) {
        Ok(args) => args,
        Err(error) => return Some(Err(error)),
    };
    for arg in args {
        match arg {
            CovFuzzArg::Threshold(n) => opts.threshold = Some(n),
            CovFuzzArg::Skip => opts.skip = true,
        }
    }
    Some(Ok(opts))
}

pub fn item_cov_fuzz_opts(item: &Item) -> Result<Option<CovFuzzAttrOpts>, Error> {
    let Some(attrs) = item_attrs(item) else {
        return Ok(None);
    };
    cov_fuzz_opts_from_attrs(attrs)
}

pub fn impl_fn_cov_fuzz_opts(f: &verus_syn::ImplItemFn) -> Result<Option<CovFuzzAttrOpts>, Error> {
    cov_fuzz_opts_from_attrs(&f.attrs)
}

fn cov_fuzz_opts_from_attrs(
    attrs: &[verus_syn::Attribute],
) -> Result<Option<CovFuzzAttrOpts>, Error> {
    let mut found = None;
    for attr in attrs {
        if let Some(parsed) = parse_vcheck_cov_fuzz_attr(attr) {
            let opts = parsed?;
            if found.is_none() {
                found = Some(opts);
            }
        }
    }
    Ok(found)
}

/// Run after metadata capture so the items stay valid Verus syntax.
pub fn strip_cov_fuzz_attr_item(item: &mut Item) {
    if let Some(attrs) = item_attrs_mut(item) {
        attrs.retain(|a| !attr_is_vcheck_cov_fuzz(a));
    }
}

pub fn strip_cov_fuzz_attr_impl_fn(f: &mut verus_syn::ImplItemFn) {
    f.attrs.retain(|a| !attr_is_vcheck_cov_fuzz(a));
}

pub fn item_cov_mutate_opts(item: &Item) -> Option<CovMutateAttrOpts> {
    let attrs = item_attrs(item)?;
    attrs.iter().find_map(parse_vcheck_cov_mutate_attr)
}

pub fn impl_fn_cov_mutate_opts(f: &verus_syn::ImplItemFn) -> Option<CovMutateAttrOpts> {
    f.attrs.iter().find_map(parse_vcheck_cov_mutate_attr)
}

/// Run after metadata capture so the items stay valid Verus syntax.
pub fn strip_cov_mutate_attr_item(item: &mut Item) {
    if let Some(attrs) = item_attrs_mut(item) {
        attrs.retain(|a| !attr_is_vcheck_cov_mutate(a));
    }
}

pub fn strip_cov_mutate_attr_impl_fn(f: &mut verus_syn::ImplItemFn) {
    f.attrs.retain(|a| !attr_is_vcheck_cov_mutate(a));
}

pub fn item_attrs(item: &Item) -> Option<&Vec<verus_syn::Attribute>> {
    match item {
        Item::Const(i) => Some(&i.attrs),
        Item::Enum(i) => Some(&i.attrs),
        Item::ExternCrate(i) => Some(&i.attrs),
        Item::Fn(i) => Some(&i.attrs),
        Item::ForeignMod(i) => Some(&i.attrs),
        Item::Impl(i) => Some(&i.attrs),
        Item::Macro(i) => Some(&i.attrs),
        Item::Mod(i) => Some(&i.attrs),
        Item::Static(i) => Some(&i.attrs),
        Item::Struct(i) => Some(&i.attrs),
        Item::Trait(i) => Some(&i.attrs),
        Item::TraitAlias(i) => Some(&i.attrs),
        Item::Type(i) => Some(&i.attrs),
        Item::Union(i) => Some(&i.attrs),
        Item::Use(i) => Some(&i.attrs),
        _ => None,
    }
}

pub fn item_attrs_mut(item: &mut Item) -> Option<&mut Vec<verus_syn::Attribute>> {
    match item {
        Item::Const(i) => Some(&mut i.attrs),
        Item::Enum(i) => Some(&mut i.attrs),
        Item::ExternCrate(i) => Some(&mut i.attrs),
        Item::Fn(i) => Some(&mut i.attrs),
        Item::ForeignMod(i) => Some(&mut i.attrs),
        Item::Impl(i) => Some(&mut i.attrs),
        Item::Macro(i) => Some(&mut i.attrs),
        Item::Mod(i) => Some(&mut i.attrs),
        Item::Static(i) => Some(&mut i.attrs),
        Item::Struct(i) => Some(&mut i.attrs),
        Item::Trait(i) => Some(&mut i.attrs),
        Item::TraitAlias(i) => Some(&mut i.attrs),
        Item::Type(i) => Some(&mut i.attrs),
        Item::Union(i) => Some(&mut i.attrs),
        Item::Use(i) => Some(&mut i.attrs),
        _ => None,
    }
}

pub fn classify(items: Vec<Item>) -> Classified {
    let mut passthrough_items = Vec::new();
    let mut engine_items = Vec::new();
    let mut spec_fn_names = HashSet::new();
    let mut user_types = Vec::new();
    let mut user_type_names = HashSet::new();
    let mut contract_targets: Vec<ContractTarget> = Vec::new();
    // `#[vcheck]` fns without contracts, which would otherwise silently get no harness
    let mut contract_errors: Vec<Error> = Vec::new();
    let mut external_provide_bodies: Vec<TokenStream2> = Vec::new();
    let mut when_used_as_spec_redirect: HashMap<String, String> = HashMap::new();
    let mut cov_mutate_targets: Vec<CovMutateTarget> = Vec::new();
    let mut cov_fuzz_targets: Vec<CovFuzzTarget> = Vec::new();

    // Must run first: registers `#[vcheck_view]` views so params classify as `OpaqueConcretize`
    reset_concretize_registry();
    for item in &items {
        if let Item::Fn(f) = item {
            if let Some(attr) = f.attrs.iter().find(|a| attr_is_ident(a, "vcheck_view")) {
                if let (Some(subject), Some(info)) =
                    (view_fn_subject_type(&f.sig), parse_vcheck_view_attr(attr))
                {
                    register_view_fn(f.sig.ident.to_string(), subject, info);
                }
            }
        }
    }

    let declared_types: Vec<UserType> = items
        .iter()
        .filter_map(|item| match item {
            Item::Struct(s) => Some(UserType::Struct(s.clone())),
            Item::Enum(e) => Some(UserType::Enum(e.clone())),
            _ => None,
        })
        .collect();
    let declared_type_names: HashSet<String> = declared_types
        .iter()
        .map(|ut| ut.name().to_string())
        .collect();
    let exec_records = compute_exec_records(&declared_types, &declared_type_names);
    register_exec_records(&declared_types, &exec_records, &declared_type_names);

    // Collect redirects first so every item's contract rewrite sees the full map
    for item in &items {
        match item {
            Item::Fn(f) => {
                if let Some(t) = extract_when_used_as_spec(&f.attrs) {
                    when_used_as_spec_redirect.insert(f.sig.ident.to_string(), t);
                }
            }
            Item::Impl(im) => {
                for ii in &im.items {
                    if let verus_syn::ImplItem::Fn(f) = ii {
                        if let Some(t) = extract_when_used_as_spec(&f.attrs) {
                            when_used_as_spec_redirect.insert(f.sig.ident.to_string(), t);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    for item in items {
        match &item {
            Item::Fn(item_fn) => match &item_fn.sig.mode {
                FnMode::Spec(..) => {
                    // No body to compile; the rewriter lowers `view(x)` to `x.vcheck_realize()` instead
                    if item_fn.attrs.iter().any(|a| attr_is_ident(a, "vcheck_view")) {
                    } else if tokens_mention_any(quote! { #item_fn }, &exec_records).is_some() {
                        register_record_spec_fn(item_fn.sig.ident.to_string());
                        passthrough_items.push(item.clone());
                    } else {
                        spec_fn_names.insert(item_fn.sig.ident.to_string());
                        engine_items.push(item.clone());
                    }
                }
                FnMode::Default | FnMode::Exec(..) => {
                    let has_contract = item_fn.sig.spec.requires.is_some()
                        || item_fn.sig.spec.ensures.is_some()
                        || item_fn.sig.spec.returns.is_some();
                    if has_contract {
                        contract_targets.push(ContractTarget::FreeFn {
                            item_fn: item_fn.clone(),
                            config: TargetConfig::from_attrs(&item_fn.attrs),
                        });
                    } else if item_fn_has_harness_sentinel(item_fn)
                        && !crate::vcheck_attr::attrs_have_skip_regular_harness_sentinel(
                            &item_fn.attrs,
                        )
                    {
                        contract_errors.push(no_contract_error(
                            &item_fn.sig.ident,
                            &item_fn.sig.ident.to_string(),
                        ));
                    }
                    let cov_meta = item_cov_mutate_opts(&item).map(|opts| {
                        let fn_ident = item_fn.sig.ident.to_string();
                        CovMutateTarget {
                            fn_name: fn_ident.clone(),
                            fn_ident: fn_ident.clone(),
                            threshold: opts.threshold,
                            skip: opts.skip,
                            body_source: CovMutateBodySource::FreeFn(item_fn.clone()),
                        }
                    });
                    // Strip on every path so Verus never sees an unknown attribute
                    let cov_fuzz_meta = match item_cov_fuzz_opts(&item) {
                        Ok(Some(opts)) => {
                            let fn_ident = item_fn.sig.ident.to_string();
                            // assume_specification wrappers call external code, so measure externally
                            let external = crate::vcheck_attr::assume_spec_target_from_doc_sentinel(
                                &item_fn.attrs,
                            );
                            let generic_type_params = if external.is_some() {
                                crate::vcheck_attr::assume_spec_type_params_from_doc_sentinel(
                                    &item_fn.attrs,
                                )
                            } else {
                                Vec::new()
                            };
                            Some(CovFuzzTarget {
                                fn_name: fn_ident.clone(),
                                fn_ident: fn_ident.clone(),
                                threshold: opts.threshold,
                                skip: opts.skip,
                                external,
                                generic_type_params,
                                body_source: CovMutateBodySource::FreeFn(item_fn.clone()),
                            })
                        }
                        Ok(None) => None,
                        Err(error) => {
                            contract_errors.push(error);
                            None
                        }
                    };
                    let mut item = item;
                    if let Some(target) = cov_meta {
                        cov_mutate_targets.push(target);
                        strip_cov_mutate_attr_item(&mut item);
                    }
                    if let Some(target) = cov_fuzz_meta {
                        cov_fuzz_targets.push(target);
                    }
                    strip_cov_fuzz_attr_item(&mut item);
                    passthrough_items.push(item);
                }
                _ => {
                    passthrough_items.push(item);
                }
            },
            Item::Struct(item_struct) => {
                user_type_names.insert(item_struct.ident.to_string());
                user_types.push(UserType::Struct(item_struct.clone()));
                if exec_records.contains(&item_struct.ident.to_string()) {
                    passthrough_items.push(item);
                } else {
                    engine_items.push(item);
                }
            }
            Item::Enum(item_enum) => {
                user_type_names.insert(item_enum.ident.to_string());
                user_types.push(UserType::Enum(item_enum.clone()));
                if exec_records.contains(&item_enum.ident.to_string()) {
                    passthrough_items.push(item);
                } else {
                    engine_items.push(item);
                }
            }
            Item::Impl(item_impl) => {
                // All spec: engine. All exec: passthrough. Mixed: split.
                let self_ty_ident = impl_self_ty_ident(item_impl);
                // With any sentinel-marked method, only those methods become targets
                let impl_has_sentinel = impl_has_harness_sentinel(item_impl);
                let mut spec_methods: Vec<verus_syn::ImplItem> = Vec::new();
                let mut exec_methods: Vec<verus_syn::ImplItem> = Vec::new();
                let mut other_items: Vec<verus_syn::ImplItem> = Vec::new();
                for ii in &item_impl.items {
                    match ii {
                        verus_syn::ImplItem::Fn(impl_fn) => {
                            if matches!(impl_fn.sig.mode, FnMode::Spec(..)) {
                                spec_fn_names.insert(impl_fn.sig.ident.to_string());
                                spec_methods.push(ii.clone());
                            } else if matches!(impl_fn.sig.mode, FnMode::Default | FnMode::Exec(..))
                            {
                                let mut method_clone = impl_fn.clone();
                                let cov_opts = impl_fn_cov_mutate_opts(&method_clone);
                                if let Some(opts) = cov_opts {
                                    if let Some(self_ty) = self_ty_ident.clone() {
                                        let fn_ident_s = method_clone.sig.ident.to_string();
                                        let self_ty_s = self_ty.to_string();
                                        cov_mutate_targets.push(CovMutateTarget {
                                            fn_name: format!("{}::{}", self_ty_s, fn_ident_s),
                                            fn_ident: fn_ident_s.clone(),
                                            threshold: opts.threshold,
                                            skip: opts.skip,
                                            body_source: CovMutateBodySource::Method {
                                                self_ty: self_ty.clone(),
                                                method: impl_fn.clone(),
                                            },
                                        });
                                    }
                                    strip_cov_mutate_attr_impl_fn(&mut method_clone);
                                }
                                match impl_fn_cov_fuzz_opts(&method_clone) {
                                    Ok(Some(opts)) => {
                                        if let Some(self_ty) = self_ty_ident.clone() {
                                            let fn_ident_s = method_clone.sig.ident.to_string();
                                            let self_ty_s = self_ty.to_string();
                                            cov_fuzz_targets.push(CovFuzzTarget {
                                                fn_name: format!("{}::{}", self_ty_s, fn_ident_s),
                                                fn_ident: fn_ident_s.clone(),
                                                threshold: opts.threshold,
                                                skip: opts.skip,
                                                external: None,
                                                generic_type_params: Vec::new(),
                                                body_source: CovMutateBodySource::Method {
                                                    self_ty: self_ty.clone(),
                                                    method: impl_fn.clone(),
                                                },
                                            });
                                        }
                                    }
                                    Ok(None) => {}
                                    Err(error) => contract_errors.push(error),
                                }
                                // Strip even on parse error so the real diagnostic wins
                                strip_cov_fuzz_attr_impl_fn(&mut method_clone);
                                exec_methods.push(verus_syn::ImplItem::Fn(method_clone.clone()));
                                let has_contract = impl_fn.sig.spec.requires.is_some()
                                    || impl_fn.sig.spec.ensures.is_some()
                                    || impl_fn.sig.spec.returns.is_some();
                                let is_harness_target = if impl_has_sentinel {
                                    impl_fn_has_harness_sentinel(impl_fn)
                                } else {
                                    true
                                };
                                if has_contract && is_harness_target {
                                    if let Some(self_ty) = self_ty_ident.clone() {
                                        contract_targets.push(ContractTarget::Method {
                                            self_ty,
                                            method: method_clone,
                                            config: TargetConfig::from_attrs(&impl_fn.attrs),
                                        });
                                    }
                                    // Unresolvable Self type: passthrough but no harness (no strategy)
                                } else if !has_contract
                                    && impl_fn_has_harness_sentinel(impl_fn)
                                    && !crate::vcheck_attr::attrs_have_skip_regular_harness_sentinel(
                                        &impl_fn.attrs,
                                    )
                                {
                                    // Only the method's own sentinel counts, so unmarked helpers in a folded impl stay exempt
                                    let display = match &self_ty_ident {
                                        Some(t) => {
                                            format!("{}::{}", t, impl_fn.sig.ident)
                                        }
                                        None => impl_fn.sig.ident.to_string(),
                                    };
                                    contract_errors
                                        .push(no_contract_error(&impl_fn.sig.ident, &display));
                                }
                            } else {
                                other_items.push(ii.clone());
                            }
                        }
                        _ => other_items.push(ii.clone()),
                    }
                }

                let make_impl_with = |items: Vec<verus_syn::ImplItem>| -> ItemImpl {
                    let mut new_impl = item_impl.clone();
                    new_impl.items = items;
                    new_impl
                };

                if !spec_methods.is_empty() {
                    let self_ty = &item_impl.self_ty;
                    let self_is_record =
                        tokens_mention_any(quote! { #self_ty }, &exec_records).is_some();
                    let (record_specs, kept): (Vec<_>, Vec<_>) =
                        spec_methods.drain(..).partition(|ii| {
                            self_is_record || tokens_mention_any(quote! { #ii }, &exec_records).is_some()
                        });
                    spec_methods = kept;
                    for ii in &record_specs {
                        if let verus_syn::ImplItem::Fn(f) = ii {
                            register_record_spec_fn(f.sig.ident.to_string());
                        }
                    }
                    other_items.extend(record_specs);
                }

                if !spec_methods.is_empty() && exec_methods.is_empty() && other_items.is_empty() {
                    engine_items.push(item);
                } else if spec_methods.is_empty() {
                    // Rebuild from exec_methods so per-method attr stripping is preserved
                    let mut all = exec_methods;
                    all.extend(other_items);
                    let exec_only = make_impl_with(all);
                    passthrough_items.push(Item::Impl(exec_only));
                } else {
                    let spec_only = make_impl_with(spec_methods);
                    let mut others = exec_methods;
                    others.extend(other_items);
                    let exec_only = make_impl_with(others);
                    engine_items.push(Item::Impl(spec_only));
                    passthrough_items.push(Item::Impl(exec_only));
                }
            }
            _ => {
                // Provided names act as spec fns; the macro item itself is not passed through
                if let Item::Macro(m) = &item {
                    if macro_path_is_external_provide(&m.mac.path) {
                        for n in crate::external_vcheck_provide::provided_names(m.mac.tokens.clone()) {
                            spec_fn_names.insert(n);
                        }
                        // Route int/nat results through the SpecInt domain
                        for n in
                            crate::external_vcheck_provide::int_returning_names(m.mac.tokens.clone())
                        {
                            register_int_returning_provided(n);
                        }
                        external_provide_bodies.push(m.mac.tokens.clone());
                        continue;
                    }
                }
                passthrough_items.push(item);
            }
        }
    }

    let mut inline_assert_targets: Vec<InlineAssertContext> = Vec::new();
    let mut inline_assert_errors: Vec<Error> = Vec::new();
    discover_inline_asserts_in_items(
        &mut passthrough_items,
        &contract_targets,
        &mut inline_assert_targets,
        &mut inline_assert_errors,
    );

    // Targets were cloned before `#[vcheck]` was stripped; a stale marker would reach the verifier
    refresh_contract_targets_from_items(&passthrough_items, &mut contract_targets);

    for err in &inline_assert_errors {
        let ts = err.to_compile_error();
        engine_items.push(verus_syn::Item::Verbatim(ts));
    }

    Classified {
        passthrough_items,
        engine_items,
        spec_fn_names,
        user_types,
        user_type_names,
        contract_targets,
        external_provide_bodies,
        when_used_as_spec_redirect,
        cov_mutate_targets,
        cov_fuzz_targets,
        inline_assert_targets,
        contract_errors,
    }
}

/// Collects `#[vcheck]` inline asserts and strips the marker in place (its only side effect on `items`).
pub fn discover_inline_asserts_in_items(
    items: &mut [Item],
    contract_targets: &[ContractTarget],
    out_targets: &mut Vec<InlineAssertContext>,
    out_errors: &mut Vec<Error>,
) {
    for item in items.iter_mut() {
        match item {
            Item::Fn(item_fn) => {
                let label = item_fn.sig.ident.to_string();
                let mut local_targets = Vec::new();
                if let Err(e) = crate::vcheck_assert::discover_in_block(
                    &mut item_fn.block,
                    &label,
                    &mut local_targets,
                ) {
                    out_errors.push(e);
                    continue;
                }
                let enclosing = contract_targets.iter().find(|ct| match ct {
                    ContractTarget::FreeFn { item_fn: f, .. } => f.sig.ident == item_fn.sig.ident,
                    ContractTarget::Method { .. } => false,
                });
                for tgt in local_targets {
                    out_targets.push(InlineAssertContext {
                        target: tgt,
                        enclosing: enclosing.cloned(),
                    });
                }
            }
            Item::Impl(item_impl) => {
                let self_ty_ident = impl_self_ty_ident(item_impl);
                for ii in item_impl.items.iter_mut() {
                    if let verus_syn::ImplItem::Fn(impl_fn) = ii {
                        let label = match &self_ty_ident {
                            Some(t) => format!("{}::{}", t, impl_fn.sig.ident),
                            None => impl_fn.sig.ident.to_string(),
                        };
                        let mut local_targets = Vec::new();
                        if let Err(e) = crate::vcheck_assert::discover_in_block(
                            &mut impl_fn.block,
                            &label,
                            &mut local_targets,
                        ) {
                            out_errors.push(e);
                            continue;
                        }
                        let enclosing = contract_targets.iter().find(|ct| match ct {
                            ContractTarget::Method {
                                method, self_ty, ..
                            } => {
                                method.sig.ident == impl_fn.sig.ident
                                    && Some(self_ty) == self_ty_ident.as_ref()
                            }
                            ContractTarget::FreeFn { .. } => false,
                        });
                        for tgt in local_targets {
                            out_targets.push(InlineAssertContext {
                                target: tgt,
                                enclosing: enclosing.cloned(),
                            });
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

/// Syncs target bodies with stripped items so re-emission doesn't restore `#[vcheck]` markers.
pub fn refresh_contract_targets_from_items(items: &[Item], targets: &mut Vec<ContractTarget>) {
    for target in targets.iter_mut() {
        match target {
            ContractTarget::FreeFn { item_fn, .. } => {
                for item in items {
                    if let Item::Fn(updated) = item {
                        if updated.sig.ident == item_fn.sig.ident {
                            *item_fn = updated.clone();
                            break;
                        }
                    }
                }
            }
            ContractTarget::Method {
                self_ty, method, ..
            } => {
                for item in items {
                    if let Item::Impl(im) = item {
                        let st = impl_self_ty_ident(im);
                        if st.as_ref() != Some(self_ty) {
                            continue;
                        }
                        for ii in &im.items {
                            if let verus_syn::ImplItem::Fn(updated) = ii {
                                if updated.sig.ident == method.sig.ident {
                                    *method = updated.clone();
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

pub fn impl_self_ty_ident(item_impl: &ItemImpl) -> Option<Ident> {
    if item_impl.trait_.is_some() {
        return None;
    }
    if let Type::Path(tp) = item_impl.self_ty.as_ref() {
        if tp.qself.is_none() && tp.path.segments.len() == 1 {
            let seg = &tp.path.segments[0];
            if matches!(seg.arguments, PathArguments::None) {
                return Some(seg.ident.clone());
            }
        }
    }
    None
}

pub fn item_fn_has_harness_sentinel(f: &verus_syn::ItemFn) -> bool {
    for attr in &f.attrs {
        if let verus_syn::Meta::NameValue(nv) = &attr.meta {
            if !nv.path.is_ident("doc") {
                continue;
            }
            if let verus_syn::Expr::Lit(lit) = &nv.value {
                if let verus_syn::Lit::Str(s) = &lit.lit {
                    if s.value() == crate::vcheck_attr::VERUS_SPEC_CHECK_HARNESS_SENTINEL {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Without this, a contract-less `#[vcheck]` fn silently tests nothing.
fn no_contract_error(fn_name: &dyn quote::ToTokens, display: &str) -> Error {
    Error::new_spanned(
        fn_name,
        format!(
            "verus_spec_check: `#[vcheck]` on `{display}`, but the fn has no `requires`, \
             `ensures`, or `returns` clause — the harness would run the fn and \
             assert nothing (a vacuous pass). Add a contract clause, or remove \
             the fn-level `#[vcheck]` (a stmt-level `#[vcheck] assert(...)` inside \
             the body keeps working without it)."
        ),
    )
}

pub fn impl_fn_has_harness_sentinel(f: &verus_syn::ImplItemFn) -> bool {
    for attr in &f.attrs {
        let path = attr.path();
        if path.leading_colon.is_some() || path.segments.len() != 1 {
            continue;
        }
        if path.segments[0].ident != "doc" {
            continue;
        }
        if let verus_syn::Meta::NameValue(nv) = &attr.meta {
            if let verus_syn::Expr::Lit(lit) = &nv.value {
                if let verus_syn::Lit::Str(s) = &lit.lit {
                    if s.value() == crate::vcheck_attr::VERUS_SPEC_CHECK_HARNESS_SENTINEL {
                        return true;
                    }
                }
            }
        }
    }
    false
}

pub fn impl_has_harness_sentinel(item_impl: &ItemImpl) -> bool {
    item_impl.items.iter().any(|ii| match ii {
        verus_syn::ImplItem::Fn(f) => impl_fn_has_harness_sentinel(f),
        _ => false,
    })
}
