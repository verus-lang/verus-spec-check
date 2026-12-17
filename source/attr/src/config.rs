use super::*;

// Doc-attr sentinels that carry `#[vcheck(...)]` options past the attribute strip.
pub const BACKEND_DOC_PREFIX: &str = "verus_spec_check::backend = ";
pub const BOLERO_MODE_DOC_PREFIX: &str = "verus_spec_check::bolero::mode = ";
pub const ASSUME_SPEC_TARGET_DOC_PREFIX: &str = "verus_spec_check::assume_spec_target = ";
pub const ASSUME_SPEC_TYPE_PARAMS_DOC_PREFIX: &str = "verus_spec_check::assume_spec_type_params = ";
pub const MIRI_MODE_DOC_PREFIX: &str = "verus_spec_check::miri::mode = ";
pub const SKIP_REGULAR_HARNESS_DOC: &str = "verus_spec_check::skip_regular_harness";
pub const KANI_OPTION_DOC_PREFIX: &str = "verus_spec_check::kani::";

/// `Skip` emits `#[cfg_attr(miri, ignore)]`; `Auto` currently behaves like `Run`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum VcheckMiriMode {
    #[default]
    Auto,
    Run,
    Skip,
}

impl VcheckMiriMode {
    pub fn should_skip_under_miri(self) -> bool {
        matches!(self, VcheckMiriMode::Skip)
    }
}

/// Missing or unknown `miri = "..."` values silently yield `Auto`.
pub fn parse_marker_miri_mode(attr: &Attribute) -> VcheckMiriMode {
    let tokens = match &attr.meta {
        Meta::Path(_) => return VcheckMiriMode::Auto,
        Meta::List(list) => list.tokens.clone(),
        Meta::NameValue(_) => return VcheckMiriMode::Auto,
    };
    // Not the Subst parser: it would swallow a string RHS into the const map.
    let mut iter = tokens.into_iter().peekable();
    while let Some(tt) = iter.next() {
        if let proc_macro2::TokenTree::Ident(id) = &tt {
            if id == "miri" {
                if let Some(proc_macro2::TokenTree::Punct(p)) = iter.peek() {
                    if p.as_char() == '=' {
                        let _ = iter.next();
                        if let Some(proc_macro2::TokenTree::Literal(lit)) = iter.next() {
                            let s = lit.to_string();
                            let trimmed = s.trim_matches('"');
                            return match trimmed {
                                "skip" => VcheckMiriMode::Skip,
                                "run" => VcheckMiriMode::Run,
                                "auto" => VcheckMiriMode::Auto,
                                _ => VcheckMiriMode::Auto,
                            };
                        }
                    }
                }
            }
        }
    }
    VcheckMiriMode::Auto
}

/// Doc sentinel first (the attribute is stripped before fold), then the raw `#[vcheck]`.
pub fn vcheck_miri_mode_from_attrs(attrs: &[Attribute]) -> VcheckMiriMode {
    miri_mode_from_doc_sentinel(attrs).unwrap_or_else(|| {
        attrs
            .iter()
            .find(|a| attr_is(a, "vcheck"))
            .map(parse_marker_miri_mode)
            .unwrap_or_default()
    })
}

pub fn item_vcheck_miri_mode(item: &Item) -> VcheckMiriMode {
    item_attrs(item).map(|a| vcheck_miri_mode_from_attrs(a)).unwrap_or_default()
}

pub fn impl_fn_vcheck_miri_mode(f: &verus_syn::ImplItemFn) -> VcheckMiriMode {
    vcheck_miri_mode_from_attrs(&f.attrs)
}

pub fn stamp_miri_mode_sentinel_item(item: &mut Item) {
    let mode = item_vcheck_miri_mode(item);
    stamp_miri_mode_sentinel_on_attrs(item_attrs_mut(item), mode);
}

pub fn stamp_miri_mode_sentinel_impl_fn(f: &mut verus_syn::ImplItemFn) {
    let mode = impl_fn_vcheck_miri_mode(f);
    stamp_miri_mode_sentinel_on_attrs(Some(&mut f.attrs), mode);
}

pub fn stamp_miri_mode_sentinel_on_attrs(attrs: Option<&mut Vec<Attribute>>, mode: VcheckMiriMode) {
    let attrs = match attrs {
        Some(a) => a,
        None => return,
    };
    let token = match mode {
        VcheckMiriMode::Skip => "skip",
        VcheckMiriMode::Run => "run",
        // engine default, nothing to stamp
        VcheckMiriMode::Auto => return,
    };
    let doc_value = format!("{MIRI_MODE_DOC_PREFIX}{token}");
    let attr: Attribute = verus_syn::parse_quote! { #[doc = #doc_value] };
    attrs.push(attr);
}

pub fn miri_mode_from_doc_sentinel(attrs: &[Attribute]) -> Option<VcheckMiriMode> {
    for a in attrs {
        let mnv = match &a.meta {
            Meta::NameValue(mnv) => mnv,
            _ => continue,
        };
        if !mnv.path.get_ident().map(|id| id == "doc").unwrap_or(false) {
            continue;
        }
        if let Expr::Lit(lit) = &mnv.value {
            if let verus_syn::Lit::Str(s) = &lit.lit {
                let v = s.value();
                if let Some(rest) = v.strip_prefix(MIRI_MODE_DOC_PREFIX) {
                    return Some(match rest {
                        "skip" => VcheckMiriMode::Skip,
                        "run" => VcheckMiriMode::Run,
                        _ => VcheckMiriMode::Auto,
                    });
                }
            }
        }
    }
    None
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum VcheckBackend {
    #[default]
    Proptest,
    Bolero,
}

/// Records intent only: both emit the same `bolero::check!()`; cargo-bolero picks the engine via `cfg`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcheckBoleroMode {
    Fuzz,
    Kani,
}

/// Token scan, not the `Subst` parser, which would swallow a string RHS into the const map.
pub fn marker_string_value(attr: &Attribute, key: &str) -> Option<String> {
    let tokens = match &attr.meta {
        Meta::List(list) => list.tokens.clone(),
        _ => return None,
    };
    let mut iter = tokens.into_iter().peekable();
    while let Some(tt) = iter.next() {
        if let proc_macro2::TokenTree::Ident(id) = &tt {
            if id == key {
                if let Some(proc_macro2::TokenTree::Punct(p)) = iter.peek() {
                    if p.as_char() == '=' {
                        let _ = iter.next();
                        if let Some(proc_macro2::TokenTree::Literal(lit)) = iter.next() {
                            return Some(lit.to_string().trim_matches('"').to_string());
                        }
                    }
                }
            }
        }
    }
    None
}

/// Extract the value of a `key = <integer>` pair from a `#[vcheck(...)]` attribute's
/// token stream, as for [`marker_string_value`]. Returns `None` for a missing key or a
/// right-hand side that is not an integer literal that fits `u32`.
pub fn marker_u32_value(attr: &Attribute, key: &str) -> Option<u32> {
    let tokens = match &attr.meta {
        Meta::List(list) => list.tokens.clone(),
        _ => return None,
    };
    let mut iter = tokens.into_iter().peekable();
    while let Some(tt) = iter.next() {
        if let proc_macro2::TokenTree::Ident(id) = &tt {
            if id == key {
                if let Some(proc_macro2::TokenTree::Punct(p)) = iter.peek() {
                    if p.as_char() == '=' {
                        let _ = iter.next();
                        if let Some(proc_macro2::TokenTree::Literal(lit)) = iter.next() {
                            let tt = proc_macro2::TokenTree::Literal(lit);
                            return verus_syn::parse2::<verus_syn::LitInt>(tt.into())
                                .ok()
                                .and_then(|n| n.base10_parse().ok());
                        }
                    }
                }
            }
        }
    }
    None
}

/// The options of a Kani harness, from `#[vcheck(mode = "kani", ...)]`
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KaniOptions {
    /// `unwind = N`: the bound on loop iterations and recursion depth that Kani uses for
    /// the harness (`#[kani::unwind(N)]`). Kani's unwinding assertions check that the bound
    /// suffices, so a harness whose loops or recursion need more fails instead of passing.
    pub unwind: Option<u32>,
    /// `collection_max = N`: the upper bound of the lengths of the collections that the
    /// harness generates under Kani, instead of `DEFAULT_COLLECTION_MAX`. Kani then checks
    /// the contract for all collections up to that length.
    pub collection_max: Option<u32>,
}

impl KaniOptions {
    /// The options as `(key, value)` pairs
    fn entries(&self) -> [(&'static str, Option<u32>); 2] {
        [("unwind", self.unwind), ("collection_max", self.collection_max)]
    }

    fn set(&mut self, key: &str, value: u32) {
        match key {
            "unwind" => self.unwind = Some(value),
            "collection_max" => self.collection_max = Some(value),
            _ => {}
        }
    }
}

/// The Kani options of a `#[vcheck(...)]` attribute
pub fn parse_marker_kani_options(attr: &Attribute) -> KaniOptions {
    let mut options = KaniOptions::default();
    for (key, _) in options.entries() {
        if let Some(n) = marker_u32_value(attr, key) {
            options.set(key, n);
        }
    }
    options
}

/// `mode` takes precedence over the legacy `backend` key; unknown values yield `Proptest`.
pub fn parse_marker_backend(attr: &Attribute) -> VcheckBackend {
    if let Some(m) = marker_string_value(attr, "mode") {
        return match m.as_str() {
            "fuzz" | "kani" => VcheckBackend::Bolero,
            _ => VcheckBackend::Proptest,
        };
    }
    match marker_string_value(attr, "backend").as_deref() {
        Some("bolero") => VcheckBackend::Bolero,
        _ => VcheckBackend::Proptest,
    }
}

/// Legacy `backend = "bolero"` without `mode` implies `Fuzz`.
pub fn parse_marker_bolero_mode(attr: &Attribute) -> Option<VcheckBoleroMode> {
    if let Some(m) = marker_string_value(attr, "mode") {
        return match m.as_str() {
            "fuzz" => Some(VcheckBoleroMode::Fuzz),
            "kani" => Some(VcheckBoleroMode::Kani),
            _ => None,
        };
    }
    match marker_string_value(attr, "backend").as_deref() {
        Some("bolero") => Some(VcheckBoleroMode::Fuzz),
        _ => None,
    }
}

pub fn vcheck_backend_from_attrs(attrs: &[Attribute]) -> VcheckBackend {
    backend_from_doc_sentinel(attrs).unwrap_or_else(|| {
        attrs
            .iter()
            .find(|a| attr_is(a, "vcheck"))
            .map(parse_marker_backend)
            .unwrap_or_default()
    })
}

pub fn item_vcheck_backend(item: &Item) -> VcheckBackend {
    item_attrs(item).map(|a| vcheck_backend_from_attrs(a)).unwrap_or_default()
}

pub fn impl_fn_vcheck_backend(f: &verus_syn::ImplItemFn) -> VcheckBackend {
    vcheck_backend_from_attrs(&f.attrs)
}

pub fn vcheck_bolero_mode_from_attrs(attrs: &[Attribute]) -> Option<VcheckBoleroMode> {
    bolero_mode_from_doc_sentinel(attrs).or_else(|| {
        attrs
            .iter()
            .find(|a| attr_is(a, "vcheck"))
            .and_then(parse_marker_bolero_mode)
    })
}

pub fn item_vcheck_bolero_mode(item: &Item) -> Option<VcheckBoleroMode> {
    item_attrs(item).and_then(|a| vcheck_bolero_mode_from_attrs(a))
}

pub fn vcheck_kani_options_from_attrs(attrs: &[Attribute]) -> KaniOptions {
    kani_options_from_doc_sentinels(attrs).unwrap_or_else(|| {
        attrs
            .iter()
            .find(|a| attr_is(a, "vcheck"))
            .map(parse_marker_kani_options)
            .unwrap_or_default()
    })
}

pub fn item_vcheck_kani_options(item: &Item) -> KaniOptions {
    item_attrs(item).map(|a| vcheck_kani_options_from_attrs(a)).unwrap_or_default()
}

pub fn impl_fn_vcheck_kani_options(f: &verus_syn::ImplItemFn) -> KaniOptions {
    vcheck_kani_options_from_attrs(&f.attrs)
}

pub fn impl_fn_vcheck_bolero_mode(f: &verus_syn::ImplItemFn) -> Option<VcheckBoleroMode> {
    vcheck_bolero_mode_from_attrs(&f.attrs)
}

pub fn stamp_backend_sentinel_item(item: &mut Item) {
    let backend = item_vcheck_backend(item);
    stamp_backend_sentinel_on_attrs(item_attrs_mut(item), backend);
}

pub fn stamp_backend_sentinel_impl_fn(f: &mut verus_syn::ImplItemFn) {
    let backend = impl_fn_vcheck_backend(f);
    stamp_backend_sentinel_on_attrs(Some(&mut f.attrs), backend);
}

pub fn stamp_backend_sentinel_on_attrs(attrs: Option<&mut Vec<Attribute>>, backend: VcheckBackend) {
    let attrs = match attrs {
        Some(a) => a,
        None => return,
    };
    let token = match backend {
        VcheckBackend::Bolero => "bolero",
        // engine default, nothing to stamp
        VcheckBackend::Proptest => return,
    };
    let doc_value = format!("{BACKEND_DOC_PREFIX}{token}");
    let attr: Attribute = verus_syn::parse_quote! { #[doc = #doc_value] };
    attrs.push(attr);
}

pub fn backend_from_doc_sentinel(attrs: &[Attribute]) -> Option<VcheckBackend> {
    for a in attrs {
        let mnv = match &a.meta {
            Meta::NameValue(mnv) => mnv,
            _ => continue,
        };
        if !mnv.path.get_ident().map(|id| id == "doc").unwrap_or(false) {
            continue;
        }
        if let Expr::Lit(lit) = &mnv.value {
            if let verus_syn::Lit::Str(s) = &lit.lit {
                let v = s.value();
                if let Some(rest) = v.strip_prefix(BACKEND_DOC_PREFIX) {
                    return Some(match rest {
                        "bolero" => VcheckBackend::Bolero,
                        _ => VcheckBackend::Proptest,
                    });
                }
            }
        }
    }
    None
}

pub fn stamp_bolero_mode_sentinel_item(item: &mut Item) {
    let mode = item_vcheck_bolero_mode(item);
    stamp_bolero_mode_sentinel_on_attrs(item_attrs_mut(item), mode);
}

pub fn stamp_bolero_mode_sentinel_impl_fn(f: &mut verus_syn::ImplItemFn) {
    let mode = impl_fn_vcheck_bolero_mode(f);
    stamp_bolero_mode_sentinel_on_attrs(Some(&mut f.attrs), mode);
}

pub fn stamp_bolero_mode_sentinel_on_attrs(
    attrs: Option<&mut Vec<Attribute>>,
    mode: Option<VcheckBoleroMode>,
) {
    let attrs = match attrs {
        Some(a) => a,
        None => return,
    };
    let token = match mode {
        Some(VcheckBoleroMode::Fuzz) => "fuzz",
        Some(VcheckBoleroMode::Kani) => "kani",
        None => return,
    };
    let doc_value = format!("{BOLERO_MODE_DOC_PREFIX}{token}");
    let attr: Attribute = verus_syn::parse_quote! { #[doc = #doc_value] };
    attrs.push(attr);
}

/// Stamp a `#[doc = "verus_spec_check::kani::<key> = <N>"]` sentinel on the item for each
/// Kani option its `#[vcheck(...)]` gives, so that they survive the strip of the
/// `#[vcheck]` attribute.
pub fn stamp_kani_options_sentinel_item(item: &mut Item) {
    let options = item_vcheck_kani_options(item);
    stamp_kani_options_sentinel_on_attrs(item_attrs_mut(item), options);
}

/// Same as [`stamp_kani_options_sentinel_item`] but for impl-fn items.
pub fn stamp_kani_options_sentinel_impl_fn(f: &mut verus_syn::ImplItemFn) {
    let options = impl_fn_vcheck_kani_options(f);
    stamp_kani_options_sentinel_on_attrs(Some(&mut f.attrs), options);
}

fn stamp_kani_options_sentinel_on_attrs(attrs: Option<&mut Vec<Attribute>>, options: KaniOptions) {
    let Some(attrs) = attrs else {
        return;
    };
    if kani_options_from_doc_sentinels(attrs).is_some() {
        return;
    }
    for (key, value) in options.entries() {
        if let Some(n) = value {
            let doc_value = format!("{KANI_OPTION_DOC_PREFIX}{key} = {n}");
            let attr: Attribute = verus_syn::parse_quote! { #[doc = #doc_value] };
            attrs.push(attr);
        }
    }
}

/// Recover the Kani options from their doc-comment sentinels. Returns `None` when there
/// is no sentinel.
pub fn kani_options_from_doc_sentinels(attrs: &[Attribute]) -> Option<KaniOptions> {
    let mut found = None;
    for a in attrs {
        let Meta::NameValue(mnv) = &a.meta else {
            continue;
        };
        if !mnv.path.get_ident().map(|id| id == "doc").unwrap_or(false) {
            continue;
        }
        if let Expr::Lit(lit) = &mnv.value {
            if let verus_syn::Lit::Str(s) = &lit.lit {
                let v = s.value();
                let Some(rest) = v.strip_prefix(KANI_OPTION_DOC_PREFIX) else {
                    continue;
                };
                let Some((key, n)) = rest.split_once(" = ") else {
                    continue;
                };
                if let Ok(n) = n.parse() {
                    found.get_or_insert_with(KaniOptions::default).set(key, n);
                }
            }
        }
    }
    found
}

pub fn bolero_mode_from_doc_sentinel(attrs: &[Attribute]) -> Option<VcheckBoleroMode> {
    for a in attrs {
        let mnv = match &a.meta {
            Meta::NameValue(mnv) => mnv,
            _ => continue,
        };
        if !mnv.path.get_ident().map(|id| id == "doc").unwrap_or(false) {
            continue;
        }
        if let Expr::Lit(lit) = &mnv.value {
            if let verus_syn::Lit::Str(s) = &lit.lit {
                let v = s.value();
                if let Some(rest) = v.strip_prefix(BOLERO_MODE_DOC_PREFIX) {
                    return match rest {
                        "fuzz" => Some(VcheckBoleroMode::Fuzz),
                        "kani" => Some(VcheckBoleroMode::Kani),
                        _ => None,
                    };
                }
            }
        }
    }
    None
}

/// `target_path` is the whitespace-normalized path, e.g. `<[u8]>::binary_search`.
pub fn stamp_assume_spec_target_on_attrs(attrs: &mut Vec<Attribute>, target_path: &str) {
    let doc_value = format!("{ASSUME_SPEC_TARGET_DOC_PREFIX}{target_path}");
    let attr: Attribute = verus_syn::parse_quote! { #[doc = #doc_value] };
    attrs.push(attr);
}

pub fn assume_spec_target_from_doc_sentinel(attrs: &[Attribute]) -> Option<String> {
    for a in attrs {
        let mnv = match &a.meta {
            Meta::NameValue(mnv) => mnv,
            _ => continue,
        };
        if !mnv.path.get_ident().map(|id| id == "doc").unwrap_or(false) {
            continue;
        }
        if let Expr::Lit(lit) = &mnv.value {
            if let verus_syn::Lit::Str(s) = &lit.lit {
                let v = s.value();
                if let Some(rest) = v.strip_prefix(ASSUME_SPEC_TARGET_DOC_PREFIX) {
                    return Some(rest.to_string());
                }
            }
        }
    }
    None
}

pub fn stamp_assume_spec_type_params_on_attrs(attrs: &mut Vec<Attribute>, type_params: &[String]) {
    if type_params.is_empty() {
        return;
    }
    let doc_value = format!(
        "{ASSUME_SPEC_TYPE_PARAMS_DOC_PREFIX}{}",
        type_params.join(",")
    );
    let attr: Attribute = verus_syn::parse_quote! { #[doc = #doc_value] };
    attrs.push(attr);
}

pub fn assume_spec_type_params_from_doc_sentinel(attrs: &[Attribute]) -> Vec<String> {
    for attr in attrs {
        let Meta::NameValue(name_value) = &attr.meta else {
            continue;
        };
        if !name_value
            .path
            .get_ident()
            .map(|ident| ident == "doc")
            .unwrap_or(false)
        {
            continue;
        }
        let Expr::Lit(lit) = &name_value.value else {
            continue;
        };
        let verus_syn::Lit::Str(value) = &lit.lit else {
            continue;
        };
        if let Some(rest) = value
            .value()
            .strip_prefix(ASSUME_SPEC_TYPE_PARAMS_DOC_PREFIX)
        {
            return rest
                .split(',')
                .filter(|param| !param.is_empty())
                .map(str::to_string)
                .collect();
        }
    }
    Vec::new()
}

/// For items folded only for an inline `#[vcheck] assert`: suppresses the regular harness.
pub fn stamp_skip_regular_harness_on_attrs(attrs: Option<&mut Vec<Attribute>>) {
    let attrs = match attrs {
        Some(a) => a,
        None => return,
    };
    let doc_value = SKIP_REGULAR_HARNESS_DOC;
    let attr: Attribute = verus_syn::parse_quote! { #[doc = #doc_value] };
    attrs.push(attr);
}

pub fn attrs_have_skip_regular_harness_sentinel(attrs: &[Attribute]) -> bool {
    for a in attrs {
        let mnv = match &a.meta {
            Meta::NameValue(mnv) => mnv,
            _ => continue,
        };
        if !mnv.path.get_ident().map(|id| id == "doc").unwrap_or(false) {
            continue;
        }
        if let Expr::Lit(lit) = &mnv.value {
            if let verus_syn::Lit::Str(s) = &lit.lit {
                if s.value() == SKIP_REGULAR_HARNESS_DOC {
                    return true;
                }
            }
        }
    }
    false
}

#[cfg(test)]
mod miri_mode_tests {
    use super::{parse_marker_miri_mode, VcheckMiriMode};
    use verus_syn::parse_quote;

    #[test]
    fn bare_vcheck_is_auto() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck] };
        assert_eq!(parse_marker_miri_mode(&attr), VcheckMiriMode::Auto);
        assert!(!VcheckMiriMode::Auto.should_skip_under_miri());
    }

    #[test]
    fn miri_skip_parses() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(miri = "skip")] };
        assert_eq!(parse_marker_miri_mode(&attr), VcheckMiriMode::Skip);
        assert!(VcheckMiriMode::Skip.should_skip_under_miri());
    }

    #[test]
    fn miri_run_parses() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(miri = "run")] };
        assert_eq!(parse_marker_miri_mode(&attr), VcheckMiriMode::Run);
        assert!(!VcheckMiriMode::Run.should_skip_under_miri());
    }

    #[test]
    fn miri_auto_parses() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(miri = "auto")] };
        assert_eq!(parse_marker_miri_mode(&attr), VcheckMiriMode::Auto);
    }

    #[test]
    fn miri_unknown_value_falls_back_to_auto() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(miri = "banana")] };
        assert_eq!(parse_marker_miri_mode(&attr), VcheckMiriMode::Auto);
    }

    #[test]
    fn miri_among_other_keys() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(N = 4, miri = "skip", T = u32)] };
        assert_eq!(parse_marker_miri_mode(&attr), VcheckMiriMode::Skip);
    }

    #[test]
    fn other_keys_without_miri_yield_auto() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(T = u32, N = 4)] };
        assert_eq!(parse_marker_miri_mode(&attr), VcheckMiriMode::Auto);
    }

    #[test]
    fn sentinel_round_trip_skip() {
        use super::{item_vcheck_miri_mode, stamp_miri_mode_sentinel_item, strip_attr_item};
        let mut item: verus_syn::Item = parse_quote! {
            #[vcheck(miri = "skip")]
            fn dummy() {}
        };
        assert_eq!(item_vcheck_miri_mode(&item), VcheckMiriMode::Skip);
        stamp_miri_mode_sentinel_item(&mut item);
        strip_attr_item(&mut item, "vcheck");
        assert_eq!(item_vcheck_miri_mode(&item), VcheckMiriMode::Skip);
    }

    #[test]
    fn sentinel_round_trip_auto_emits_nothing() {
        use super::{item_vcheck_miri_mode, stamp_miri_mode_sentinel_item, strip_attr_item};
        let mut item: verus_syn::Item = parse_quote! {
            #[vcheck]
            fn dummy() {}
        };
        assert_eq!(item_vcheck_miri_mode(&item), VcheckMiriMode::Auto);
        stamp_miri_mode_sentinel_item(&mut item);
        strip_attr_item(&mut item, "vcheck");
        assert_eq!(item_vcheck_miri_mode(&item), VcheckMiriMode::Auto);
    }
}

#[cfg(test)]
mod backend_tests {
    use super::{parse_marker_backend, VcheckBackend};
    use verus_syn::parse_quote;

    #[test]
    fn bare_vcheck_is_proptest() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck] };
        assert_eq!(parse_marker_backend(&attr), VcheckBackend::Proptest);
    }

    #[test]
    fn backend_bolero_parses() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(backend = "bolero")] };
        assert_eq!(parse_marker_backend(&attr), VcheckBackend::Bolero);
    }

    #[test]
    fn backend_proptest_parses() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(backend = "proptest")] };
        assert_eq!(parse_marker_backend(&attr), VcheckBackend::Proptest);
    }

    #[test]
    fn backend_unknown_value_falls_back_to_proptest() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(backend = "banana")] };
        assert_eq!(parse_marker_backend(&attr), VcheckBackend::Proptest);
    }

    #[test]
    fn backend_among_other_keys() {
        let attr: verus_syn::Attribute =
            parse_quote! { #[vcheck(miri = "skip", backend = "bolero", N = 4)] };
        assert_eq!(parse_marker_backend(&attr), VcheckBackend::Bolero);
    }

    #[test]
    fn other_keys_without_backend_yield_proptest() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(miri = "run", N = 4)] };
        assert_eq!(parse_marker_backend(&attr), VcheckBackend::Proptest);
    }

    #[test]
    fn sentinel_round_trip_bolero() {
        use super::{item_vcheck_backend, stamp_backend_sentinel_item, strip_attr_item};
        let mut item: verus_syn::Item = parse_quote! {
            #[vcheck(backend = "bolero")]
            fn dummy() {}
        };
        assert_eq!(item_vcheck_backend(&item), VcheckBackend::Bolero);
        stamp_backend_sentinel_item(&mut item);
        strip_attr_item(&mut item, "vcheck");
        assert_eq!(item_vcheck_backend(&item), VcheckBackend::Bolero);
    }

    #[test]
    fn sentinel_round_trip_default_emits_nothing() {
        use super::{item_vcheck_backend, stamp_backend_sentinel_item, strip_attr_item};
        let mut item: verus_syn::Item = parse_quote! {
            #[vcheck]
            fn dummy() {}
        };
        assert_eq!(item_vcheck_backend(&item), VcheckBackend::Proptest);
        stamp_backend_sentinel_item(&mut item);
        strip_attr_item(&mut item, "vcheck");
        assert_eq!(item_vcheck_backend(&item), VcheckBackend::Proptest);
    }
}

#[cfg(test)]
mod assume_spec_target_sentinel_tests {
    use super::{
        assume_spec_target_from_doc_sentinel, assume_spec_type_params_from_doc_sentinel,
        stamp_assume_spec_target_on_attrs, stamp_assume_spec_type_params_on_attrs,
    };
    use verus_syn::parse_quote;

    #[test]
    fn sentinel_round_trip() {
        let mut item: verus_syn::ItemFn = parse_quote! {
            fn __vcheck_assume_checked_add(x: u32, y: u32) -> Option<u32> {
                u32::checked_add(x, y)
            }
        };
        assert_eq!(assume_spec_target_from_doc_sentinel(&item.attrs), None);
        stamp_assume_spec_target_on_attrs(&mut item.attrs, "u32::checked_add");
        assert_eq!(
            assume_spec_target_from_doc_sentinel(&item.attrs).as_deref(),
            Some("u32::checked_add")
        );
    }

    #[test]
    fn qualified_self_path_round_trips_verbatim() {
        let mut attrs: Vec<verus_syn::Attribute> = Vec::new();
        stamp_assume_spec_target_on_attrs(&mut attrs, "<[u8]>::binary_search");
        assert_eq!(
            assume_spec_target_from_doc_sentinel(&attrs).as_deref(),
            Some("<[u8]>::binary_search")
        );
    }

    #[test]
    fn generic_type_params_round_trip() {
        let mut attrs: Vec<verus_syn::Attribute> = Vec::new();
        stamp_assume_spec_type_params_on_attrs(
            &mut attrs,
            &["T".to_string(), "Allocator".to_string()],
        );
        assert_eq!(
            assume_spec_type_params_from_doc_sentinel(&attrs),
            vec!["T".to_string(), "Allocator".to_string()]
        );
    }
}

#[cfg(test)]
mod mode_tests {
    use super::{
        item_vcheck_backend, item_vcheck_bolero_mode, parse_marker_backend, parse_marker_bolero_mode,
        parse_marker_kani_options, stamp_backend_sentinel_item, stamp_bolero_mode_sentinel_item,
        stamp_kani_options_sentinel_item, strip_attr_item, item_vcheck_kani_options, KaniOptions,
        VcheckBackend, VcheckBoleroMode,
    };
    use verus_syn::parse_quote;

    #[test]
    fn mode_proptest_is_proptest_backend_no_bolero_mode() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(mode = "proptest")] };
        assert_eq!(parse_marker_backend(&attr), VcheckBackend::Proptest);
        assert_eq!(parse_marker_bolero_mode(&attr), None);
    }

    #[test]
    fn mode_fuzz_is_bolero_backend_fuzz_mode() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(mode = "fuzz")] };
        assert_eq!(parse_marker_backend(&attr), VcheckBackend::Bolero);
        assert_eq!(parse_marker_bolero_mode(&attr), Some(VcheckBoleroMode::Fuzz));
    }

    #[test]
    fn mode_kani_is_bolero_backend_kani_mode() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(mode = "kani")] };
        assert_eq!(parse_marker_backend(&attr), VcheckBackend::Bolero);
        assert_eq!(parse_marker_bolero_mode(&attr), Some(VcheckBoleroMode::Kani));
        assert_eq!(parse_marker_kani_options(&attr), KaniOptions::default());
    }

    #[test]
    fn mode_kani_with_unwind() {
        let attr: verus_syn::Attribute =
            parse_quote! { #[vcheck(mode = "kani", T = u8, unwind = 34)] };
        assert_eq!(parse_marker_bolero_mode(&attr), Some(VcheckBoleroMode::Kani));
        assert_eq!(parse_marker_kani_options(&attr).unwind, Some(34));
        let suffixed: verus_syn::Attribute =
            parse_quote! { #[vcheck(mode = "kani", unwind = 34u32)] };
        assert_eq!(parse_marker_kani_options(&suffixed).unwind, Some(34));
        let bad: verus_syn::Attribute = parse_quote! { #[vcheck(mode = "kani", unwind = "x")] };
        assert_eq!(parse_marker_kani_options(&bad).unwind, None);
    }

    #[test]
    fn kani_options_survive_the_vcheck_strip() {
        let mut item: verus_syn::Item = parse_quote! {
            #[vcheck(mode = "kani", unwind = 34, collection_max = 4)]
            fn f(x: u32) -> (r: u32) ensures r == x { x }
        };
        stamp_kani_options_sentinel_item(&mut item);
        strip_attr_item(&mut item, "vcheck");
        assert_eq!(
            item_vcheck_kani_options(&item),
            KaniOptions { unwind: Some(34), collection_max: Some(4) }
        );
    }

    #[test]
    fn mode_unknown_value_falls_back_to_proptest() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(mode = "banana")] };
        assert_eq!(parse_marker_backend(&attr), VcheckBackend::Proptest);
        assert_eq!(parse_marker_bolero_mode(&attr), None);
    }

    #[test]
    fn bare_vcheck_has_no_bolero_mode() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck] };
        assert_eq!(parse_marker_bolero_mode(&attr), None);
    }

    #[test]
    fn mode_takes_precedence_over_backend() {
        let attr: verus_syn::Attribute =
            parse_quote! { #[vcheck(backend = "proptest", mode = "fuzz")] };
        assert_eq!(parse_marker_backend(&attr), VcheckBackend::Bolero);
        assert_eq!(parse_marker_bolero_mode(&attr), Some(VcheckBoleroMode::Fuzz));
    }

    #[test]
    fn legacy_backend_bolero_maps_to_fuzz_mode() {
        let attr: verus_syn::Attribute = parse_quote! { #[vcheck(backend = "bolero")] };
        assert_eq!(parse_marker_backend(&attr), VcheckBackend::Bolero);
        assert_eq!(parse_marker_bolero_mode(&attr), Some(VcheckBoleroMode::Fuzz));
    }

    #[test]
    fn mode_among_other_keys() {
        let attr: verus_syn::Attribute =
            parse_quote! { #[vcheck(miri = "skip", mode = "kani", N = 4)] };
        assert_eq!(parse_marker_backend(&attr), VcheckBackend::Bolero);
        assert_eq!(parse_marker_bolero_mode(&attr), Some(VcheckBoleroMode::Kani));
    }

    #[test]
    fn sentinel_round_trip_mode_fuzz() {
        let mut item: verus_syn::Item = parse_quote! {
            #[vcheck(mode = "fuzz")]
            fn dummy() {}
        };
        assert_eq!(item_vcheck_backend(&item), VcheckBackend::Bolero);
        assert_eq!(item_vcheck_bolero_mode(&item), Some(VcheckBoleroMode::Fuzz));
        stamp_backend_sentinel_item(&mut item);
        stamp_bolero_mode_sentinel_item(&mut item);
        strip_attr_item(&mut item, "vcheck");
        assert_eq!(item_vcheck_backend(&item), VcheckBackend::Bolero);
        assert_eq!(item_vcheck_bolero_mode(&item), Some(VcheckBoleroMode::Fuzz));
    }

    #[test]
    fn sentinel_round_trip_mode_kani() {
        let mut item: verus_syn::Item = parse_quote! {
            #[vcheck(mode = "kani")]
            fn dummy() {}
        };
        stamp_backend_sentinel_item(&mut item);
        stamp_bolero_mode_sentinel_item(&mut item);
        strip_attr_item(&mut item, "vcheck");
        assert_eq!(item_vcheck_backend(&item), VcheckBackend::Bolero);
        assert_eq!(item_vcheck_bolero_mode(&item), Some(VcheckBoleroMode::Kani));
    }

    #[test]
    fn sentinel_round_trip_proptest_emits_no_bolero_mode() {
        let mut item: verus_syn::Item = parse_quote! {
            #[vcheck(mode = "proptest")]
            fn dummy() {}
        };
        stamp_backend_sentinel_item(&mut item);
        stamp_bolero_mode_sentinel_item(&mut item);
        strip_attr_item(&mut item, "vcheck");
        assert_eq!(item_vcheck_backend(&item), VcheckBackend::Proptest);
        assert_eq!(item_vcheck_bolero_mode(&item), None);
    }
}
