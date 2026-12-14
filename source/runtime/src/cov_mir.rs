//! Resolves `assume_specification` targets to MIR def-paths (via covdriver) to count branch arms before inlining erases them.
//! Matching is component-wise suffix comparison; ambiguity fails closed, never guessed through.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Start of an arm's target-block span, matched against llvm-cov region records.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct MirArmSpan {
    pub file: String,
    pub line: u32,
    pub col: u32,
}

impl MirArmSpan {
    /// Parses `file.rs:5:8: 5:15`; only the start anchor matters.
    pub(crate) fn parse(s: &str) -> Option<MirArmSpan> {
        let start_part = match s.rfind(": ") {
            Some(pos) => &s[..pos],
            None => s,
        };
        // Paths may contain colons only on non-unix; good enough here.
        let mut it = start_part.rsplitn(3, ':');
        let col: u32 = it.next()?.trim().parse().ok()?;
        let line: u32 = it.next()?.trim().parse().ok()?;
        let file = it.next()?.trim().to_string();
        if file.is_empty() {
            return None;
        }
        Some(MirArmSpan { file, line, col })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct MirEntry {
    /// e.g. `core::num::<impl i64>::checked_add`.
    pub full_path: String,
    /// `SwitchInt` edges in `optimized_mir`, excluding unreachable `otherwise` edges.
    pub branch_arms: u64,
    pub arm_spans: Vec<MirArmSpan>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum MirResolution {
    Branchless { def_path: String },
    Branches {
        def_path: String,
        arms: u64,
        arm_spans: Vec<MirArmSpan>,
    },
    Ambiguous { candidates: Vec<String> },
    Unresolved,
}

/// Inherent and trait components never match each other.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Component {
    base: String,
    trait_tag: Option<String>,
}

fn split_components(path: &str) -> Vec<&str> {
    let bytes = path.as_bytes();
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] as char {
            '<' | '[' | '(' => depth += 1,
            '>' | ']' | ')' => depth -= 1,
            ':' if depth == 0 && i + 1 < bytes.len() && bytes[i + 1] == b':' => {
                out.push(path[start..i].trim());
                start = i + 2;
                i += 1;
            }
            _ => {}
        }
        i += 1;
    }
    out.push(path[start..].trim());
    out.into_iter().filter(|s| !s.is_empty()).collect()
}

/// Slice and tuple element types are erased (`[T]` and `[u8]` both compare as `[_]`).
fn type_base(ty: &str) -> String {
    let ty = ty.trim();
    if ty.starts_with('[') {
        return "[_]".to_string();
    }
    if ty.starts_with('(') {
        return "(_)".to_string();
    }
    // A `::<` is a turbofish, not a module separator, so `BTreeMap::<K, V>` compares as `BTreeMap`.
    let canonical = ty.replace("::<", "<");
    let last = split_components(&canonical)
        .into_iter()
        .next_back()
        .unwrap_or(&canonical)
        .to_string();
    let mut base = last;
    if let Some(pos) = base.find('<') {
        base.truncate(pos);
    }
    base.trim().to_string()
}

/// Sides spell traits differently (`Clone` vs `core::clone::Clone`), so only the last segment is compared.
fn trait_tag(trait_path: &str) -> String {
    type_base(trait_path)
}

/// `is_first` separates a leading qualified self (`<i64>::f`) from interior generic args, which yield `None`.
fn normalize_component(raw: &str, is_first: bool) -> Option<Component> {
    let raw = raw.trim();
    if let Some(inner) = raw.strip_prefix('<').and_then(|r| r.strip_suffix('>')) {
        let inner = inner.trim();
        if let Some(rest) = inner.strip_prefix("impl ") {
            return Some(match rest.split_once(" for ") {
                Some((trait_path, self_ty)) => Component {
                    base: type_base(self_ty),
                    trait_tag: Some(trait_tag(trait_path)),
                },
                None => Component {
                    base: type_base(rest),
                    trait_tag: None,
                },
            });
        }
        if let Some((self_ty, trait_path)) = inner.split_once(" as ") {
            return Some(Component {
                base: type_base(self_ty),
                trait_tag: Some(trait_tag(trait_path)),
            });
        }
        if is_first {
            return Some(Component {
                base: type_base(inner),
                trait_tag: None,
            });
        }
        return None;
    }
    Some(Component {
        base: type_base(raw),
        trait_tag: None,
    })
}

fn normalize_path(path: &str) -> Vec<Component> {
    let raw = split_components(path);
    let mut out = Vec::with_capacity(raw.len());
    for (i, comp) in raw.iter().enumerate() {
        if let Some(c) = normalize_component(comp, i == 0) {
            out.push(c);
        }
    }
    out
}

/// Target components must equal the entry's, aligned at the end.
fn entry_matches(target: &[Component], entry_path: &str) -> bool {
    if target.is_empty() {
        return false;
    }
    let entry = normalize_path(entry_path);
    if entry.len() < target.len() {
        return false;
    }
    let offset = entry.len() - target.len();
    target
        .iter()
        .zip(&entry[offset..])
        .all(|(want, got)| want == got)
}

pub(crate) fn resolve(target_path: &str, entries: &[MirEntry]) -> MirResolution {
    let target = normalize_path(target_path);
    let matches: Vec<&MirEntry> = entries
        .iter()
        .filter(|e| entry_matches(&target, &e.full_path))
        .collect();
    match matches.as_slice() {
        [] => MirResolution::Unresolved,
        [one] => single(one),
        many => {
            // Agreeing duplicates classify; disagreement is reported, never guessed through.
            let all_branchless = many.iter().all(|e| e.branch_arms == 0);
            let all_branchy = many.iter().all(|e| e.branch_arms > 0);
            if all_branchless {
                single(many[0])
            } else if all_branchy {
                // Widest inventory is the fail-closed direction.
                let widest = many
                    .iter()
                    .max_by_key(|e| e.branch_arms)
                    .expect("non-empty");
                single(widest)
            } else {
                MirResolution::Ambiguous {
                    candidates: many.iter().map(|e| e.full_path.clone()).collect(),
                }
            }
        }
    }
}

fn single(entry: &MirEntry) -> MirResolution {
    if entry.branch_arms == 0 {
        MirResolution::Branchless {
            def_path: entry.full_path.clone(),
        }
    } else {
        MirResolution::Branches {
            def_path: entry.full_path.clone(),
            arms: entry.branch_arms,
            arm_spans: entry.arm_spans.clone(),
        }
    }
}

pub(crate) fn needle_of(target_path: &str) -> Option<String> {
    normalize_path(target_path).pop().map(|c| c.base)
}

fn mir_disabled() -> bool {
    matches!(std::env::var("VERUS_SPEC_CHECK_COVEXT_MIR"), Ok(v) if v == "0")
}

/// Tooling greps test output for `could not compile`/`error[`, so quoted child errors must be defused.
pub(crate) fn sanitize_compiler_output(s: &str) -> String {
    s.replace("error[", "error(")
        .replace("could not compile", "could not build")
}

/// Keys the cache dir: incremental check would silently emit no fragments for new needles.
fn needles_key(needles: &BTreeSet<String>) -> String {
    // Bump the salt on manifest format changes to orphan old dirs.
    let joined = needles
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .join("\n");
    crate::cov_fuzz::covext_target_file_key(&format!("v3-arm-spans\n{joined}"))
}

/// Mtime is not enough: a stamp and rebuilt driver can share a timestamp.
fn driver_fingerprint(driver: &Path) -> String {
    let meta = driver.metadata().ok();
    let len = meta.as_ref().map(|m| m.len()).unwrap_or(0);
    let mtime = meta
        .and_then(|m| m.modified().ok())
        .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    format!("driver:{len}:{mtime}")
}

/// Sources must be in a verus-spec-check checkout; registry consumers get an explanatory reason.
pub(crate) fn covdriver_binary(
    scratch: &Path,
    nightly_rustc: &Path,
    nightly_cargo: &mut dyn FnMut(&str) -> Command,
) -> Result<PathBuf, String> {
    let covdriver_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../covdriver");
    if !covdriver_dir.join("Cargo.toml").is_file() {
        return Err(format!(
            "covdriver sources not found at {} (MIR manifests need the \
             verus-spec-check checkout)",
            covdriver_dir.display()
        ));
    }
    let target_dir = scratch.join("covdriver-build");
    let binary = target_dir.join("debug/verus-spec-check-covdriver");
    // Always build: an exists-check would keep serving a stale driver after source changes.
    if !binary.is_file() {
        crate::cov_fuzz_ext::progress(
            "verus_spec_check cov_fuzz: building the MIR manifest driver (nightly + \
             rustc-dev) — first run only",
        );
    }
    let out = nightly_cargo("cargo")
        .args(["build", "--manifest-path"])
        .arg(covdriver_dir.join("Cargo.toml"))
        .env("CARGO_TARGET_DIR", &target_dir)
        // Pin RUSTC to the nightly; PATH may hold a stable rustc that rejects `rustc_private` (E0554).
        .env("RUSTC", nightly_rustc)
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env_remove("RUSTC_WRAPPER")
        .output()
        .map_err(|e| format!("spawn nightly cargo for covdriver: {e}"))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!(
            "covdriver build failed (needs the nightly `rustc-dev` component: \
             `rustup component add rustc-dev --toolchain nightly`):\n{}",
            sanitize_compiler_output(&crate::cov_fuzz_ext::tail_of(&stderr, 10))
        ));
    }
    if binary.is_file() {
        Ok(binary)
    } else {
        Err("covdriver build produced no binary".to_string())
    }
}

/// One `cargo check -Z build-std` with covdriver as `RUSTC_WRAPPER`; cached per needle set and stamped.
pub(crate) fn mir_entries(
    crate_dir: &str,
    host: &str,
    nightly_rustc: &Path,
    nightly_sysroot: &Path,
    nightly_cargo: &mut dyn FnMut(&str) -> Command,
    needles: &BTreeSet<String>,
) -> Result<Vec<MirEntry>, String> {
    if mir_disabled() {
        return Err("disabled via VERUS_SPEC_CHECK_COVEXT_MIR=0".to_string());
    }
    if needles.is_empty() {
        return Err("no needles derived from target paths".to_string());
    }
    let scratch = crate::cov_fuzz_ext::scratch_base_of(crate_dir).join("verus-spec-check-covext-mir");
    let key = needles_key(needles);
    let keyed = scratch.join(&key);
    let out_dir = keyed.join("manifests");
    let stamp = keyed.join("manifest-complete.stamp");

    // Fragments from any other driver build are regenerated, not trusted.
    let driver = covdriver_binary(&scratch, nightly_rustc, nightly_cargo)?;
    let expected_stamp = driver_fingerprint(&driver);
    let stamp_is_fresh = std::fs::read_to_string(&stamp)
        .map(|content| content == expected_stamp)
        .unwrap_or(false);

    // Opt-in: concurrent report processes may be using a different needle set.
    if matches!(std::env::var("VERUS_SPEC_CHECK_COV_PRUNE"), Ok(v) if !v.is_empty() && v != "0") {
        if let Ok(dir) = std::fs::read_dir(&scratch) {
            for item in dir.flatten() {
                let path = item.path();
                if !path.is_dir() || path == keyed || path.ends_with("covdriver-build") {
                    continue;
                }
                let sibling_stamp = path.join("manifest-complete.stamp");
                let fresh = std::fs::read_to_string(&sibling_stamp)
                    .map(|content| content == expected_stamp)
                    .unwrap_or(false);
                if !fresh {
                    crate::cov_fuzz_ext::progress(&format!(
                        "verus_spec_check cov_fuzz: pruning stale MIR scratch {}",
                        path.display()
                    ));
                    let _ = std::fs::remove_dir_all(&path);
                }
            }
        }
    }

    if !stamp_is_fresh {
        let _ = std::fs::remove_dir_all(&out_dir);
        let _ = std::fs::remove_file(&stamp);
        // Fragments are emitted only when rustc runs, so a warm cache yields an incomplete manifest.
        let _ = std::fs::remove_dir_all(keyed.join("target"));
        std::fs::create_dir_all(&out_dir).map_err(|e| format!("create {out_dir:?}: {e}"))?;
        let needles_file = keyed.join("needles.txt");
        let joined = needles
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .join("\n");
        std::fs::write(&needles_file, joined)
            .map_err(|e| format!("write {needles_file:?}: {e}"))?;

        crate::cov_fuzz_ext::progress(
            "verus_spec_check cov_fuzz: building the MIR branch manifest \
             (cargo check -Z build-std under covdriver) — cached per needle set",
        );
        let out = nightly_cargo("cargo")
            .args(["check", "--lib", "-Z", "build-std", "--target", host])
            .current_dir(crate_dir)
            .env("CARGO_TARGET_DIR", keyed.join("target"))
            .env("RUSTC_WRAPPER", &driver)
            .env("VERUS_SPEC_CHECK_COVDRIVER_OUT", &out_dir)
            .env("VERUS_SPEC_CHECK_COVDRIVER_NEEDLES", &needles_file)
            .env("VERUS_SPEC_CHECK_COVDRIVER_SYSROOT", nightly_sysroot)
            // The wrapper is the nightly compiler; outer pins would fight it.
            .env_remove("RUSTC")
            .env_remove("RUSTFLAGS")
            .env_remove("CARGO_ENCODED_RUSTFLAGS")
            .env("VERUS_SPEC_CHECK_COV_FUZZ_EXT_INNER", "1")
            .output()
            .map_err(|e| format!("spawn nightly cargo for the MIR manifest pass: {e}"))?;
        if !out.status.success() {
            let stderr = String::from_utf8_lossy(&out.stderr);
            return Err(format!(
                "MIR manifest pass failed:\n{}",
                sanitize_compiler_output(&crate::cov_fuzz_ext::tail_of(&stderr, 12))
            ));
        }
        std::fs::write(&stamp, &expected_stamp).map_err(|e| format!("write {stamp:?}: {e}"))?;
    }

    load_entries(&out_dir)
}

/// Fail-closed: a truncated manifest must not quietly reclassify targets.
fn load_entries(out_dir: &Path) -> Result<Vec<MirEntry>, String> {
    let mut entries = Vec::new();
    let dir = std::fs::read_dir(out_dir).map_err(|e| format!("read {out_dir:?}: {e}"))?;
    for item in dir {
        let path = item.map_err(|e| format!("read {out_dir:?}: {e}"))?.path();
        if path.extension().map(|e| e != "json").unwrap_or(true) {
            continue;
        }
        let text = std::fs::read_to_string(&path).map_err(|e| format!("read {path:?}: {e}"))?;
        let value: serde_json::Value = serde_json::from_str(&text)
            .map_err(|e| format!("malformed manifest fragment {path:?}: {e}"))?;
        let crate_name = value["crate"]
            .as_str()
            .ok_or_else(|| format!("manifest fragment {path:?} missing `crate`"))?;
        let list = value["entries"]
            .as_array()
            .ok_or_else(|| format!("manifest fragment {path:?} missing `entries`"))?;
        for entry in list {
            let def_path = entry["def_path"]
                .as_str()
                .ok_or_else(|| format!("manifest fragment {path:?} entry missing `def_path`"))?;
            let arms = entry["branch_arms"]
                .as_u64()
                .ok_or_else(|| format!("manifest fragment {path:?} entry missing `branch_arms`"))?;
            // Parse failures are caught by the consumer, which requires exactly `arms` spans.
            let mut arm_spans = Vec::new();
            if let Some(switches) = entry["switches"].as_array() {
                for switch in switches {
                    if let Some(spans) = switch["arm_spans"].as_array() {
                        for span in spans {
                            if let Some(parsed) = span.as_str().and_then(MirArmSpan::parse) {
                                arm_spans.push(parsed);
                            }
                        }
                    }
                }
            }
            entries.push(MirEntry {
                full_path: format!("{crate_name}::{def_path}"),
                branch_arms: arms,
                arm_spans,
            });
        }
    }
    if entries.is_empty() {
        return Err(format!(
            "MIR manifest at {} contains no entries",
            out_dir.display()
        ));
    }
    Ok(entries)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(full_path: &str, arms: u64) -> MirEntry {
        MirEntry {
            full_path: full_path.to_string(),
            branch_arms: arms,
            arm_spans: Vec::new(),
        }
    }

    #[test]
    fn arm_span_parsing_handles_diagnostic_strings() {
        let s = MirArmSpan::parse(
            "/Users/x/.rustup/lib/rustlib/src/rust/library/core/src/option.rs:643:9: 643:15",
        )
        .expect("parses");
        assert_eq!(s.line, 643);
        assert_eq!(s.col, 9);
        assert!(s.file.ends_with("core/src/option.rs"));
        let s = MirArmSpan::parse("src/lib.rs:5:8: 5:15").expect("parses");
        assert_eq!((s.line, s.col), (5, 8));
        assert_eq!(s.file, "src/lib.rs");
        assert!(MirArmSpan::parse("no-span-here").is_none());
        assert!(MirArmSpan::parse("").is_none());
    }

    /// Real def-path shapes from the covdriver build-std smoke run.
    fn corpus() -> Vec<MirEntry> {
        vec![
            entry("core::num::<impl i64>::checked_add", 2),
            entry("core::num::<impl i8>::checked_add", 2),
            entry("core::num::nonzero::NonZero::<u8>::checked_add", 3),
            entry("core::clone::impls::<impl clone::Clone for i8>::clone", 0),
            entry("core::clone::impls::<impl clone::Clone for i64>::clone", 0),
            entry(
                "core::num::imp::bignum::<impl clone::Clone for Big32x40>::clone",
                0,
            ),
            entry("core::option::Option::<T>::is_some", 3),
            entry("core::mem::swap", 0),
            entry("core::slice::<impl [T]>::first", 2),
            entry("alloc::vec::Vec::<T>::new", 0),
            entry("alloc::vec::Vec::<T, A>::push", 4),
            entry("alloc::vec::Vec::<T, A>::is_empty", 0),
            entry("alloc::<vec::Vec<T, A> as core::ops::Deref>::deref", 0),
            entry("alloc::<vec::Vec<T> as core::default::Default>::default", 0),
            entry("alloc::raw_vec::RawVec::<T>::new", 0),
            entry("alloc::rc::Rc::<T>::new", 0),
            entry("alloc::sync::Arc::<T>::new", 2),
            entry("core::char::methods::<impl char>::len_utf8", 4),
            entry("std::collections::hash::map::HashMap::<K, V>::new", 0),
        ]
    }

    #[test]
    fn primitive_clone_resolves_branchless() {
        assert_eq!(
            resolve("<i8 as Clone>::clone", &corpus()),
            MirResolution::Branchless {
                def_path: "core::clone::impls::<impl clone::Clone for i8>::clone".into()
            }
        );
        assert_eq!(
            resolve("<i64 as Clone>::clone", &corpus()),
            MirResolution::Branchless {
                def_path: "core::clone::impls::<impl clone::Clone for i64>::clone".into()
            }
        );
    }

    #[test]
    fn qualified_primitive_inherent_resolves_and_rejects_lookalikes() {
        // Must not match `NonZero::<u8>::checked_add`.
        assert_eq!(
            resolve("<i64>::checked_add", &corpus()),
            MirResolution::Branches {
                def_path: "core::num::<impl i64>::checked_add".into(),
                arms: 2,
                arm_spans: vec![]
            }
        );
    }

    #[test]
    fn container_paths_resolve() {
        assert_eq!(
            resolve("Vec::<T,A>::push", &corpus()),
            MirResolution::Branches {
                def_path: "alloc::vec::Vec::<T, A>::push".into(),
                arms: 4,
                arm_spans: vec![]
            }
        );
        // Must not match `raw_vec::RawVec`.
        assert_eq!(
            resolve("Vec::<T>::new", &corpus()),
            MirResolution::Branchless {
                def_path: "alloc::vec::Vec::<T>::new".into()
            }
        );
        assert_eq!(
            resolve("Rc::<T>::new", &corpus()),
            MirResolution::Branchless {
                def_path: "alloc::rc::Rc::<T>::new".into()
            }
        );
        assert_eq!(
            resolve("Arc::<T>::new", &corpus()),
            MirResolution::Branches {
                def_path: "alloc::sync::Arc::<T>::new".into(),
                arms: 2,
                arm_spans: vec![]
            }
        );
        assert_eq!(
            resolve("HashMap::<Key,Value>::new", &corpus()),
            MirResolution::Branchless {
                def_path: "std::collections::hash::map::HashMap::<K, V>::new".into()
            }
        );
    }

    #[test]
    fn trait_impls_resolve_and_kinds_do_not_cross() {
        assert_eq!(
            resolve("<Vec<T,A> as core::ops::Deref>::deref", &corpus()),
            MirResolution::Branchless {
                def_path: "alloc::<vec::Vec<T, A> as core::ops::Deref>::deref".into()
            }
        );
        assert_eq!(
            resolve("<Vec<T> as core::default::Default>::default", &corpus()),
            MirResolution::Branchless {
                def_path: "alloc::<vec::Vec<T> as core::default::Default>::default".into()
            }
        );
        assert_eq!(resolve("i8::clone", &corpus()), MirResolution::Unresolved);
    }

    #[test]
    fn slices_free_fns_and_char_resolve() {
        assert_eq!(
            resolve("<[T]>::first", &corpus()),
            MirResolution::Branches {
                def_path: "core::slice::<impl [T]>::first".into(),
                arms: 2,
                arm_spans: vec![]
            }
        );
        assert_eq!(
            resolve("core::mem::swap::<T>", &corpus()),
            MirResolution::Branchless {
                def_path: "core::mem::swap".into()
            }
        );
        assert_eq!(
            resolve("Option::<T>::is_some", &corpus()),
            MirResolution::Branches {
                def_path: "core::option::Option::<T>::is_some".into(),
                arms: 3,
                arm_spans: vec![]
            }
        );
        assert_eq!(
            resolve("char::len_utf8", &corpus()),
            MirResolution::Branches {
                def_path: "core::char::methods::<impl char>::len_utf8".into(),
                arms: 4,
                arm_spans: vec![]
            }
        );
    }

    #[test]
    fn unknown_targets_stay_unresolved() {
        assert_eq!(
            resolve("BTreeMap::<Key,Value>::new", &corpus()),
            MirResolution::Unresolved
        );
        assert_eq!(resolve("", &corpus()), MirResolution::Unresolved);
    }

    #[test]
    fn disagreeing_duplicates_are_ambiguous() {
        let entries = vec![entry("a::Widget::step", 0), entry("b::Widget::step", 3)];
        let MirResolution::Ambiguous { candidates } = resolve("Widget::step", &entries) else {
            panic!("disagreeing duplicates must be ambiguous");
        };
        assert_eq!(candidates.len(), 2);
        let agree = vec![entry("a::Widget::step", 2), entry("b::Widget::step", 3)];
        assert_eq!(
            resolve("Widget::step", &agree),
            MirResolution::Branches {
                def_path: "b::Widget::step".into(),
                arms: 3,
                arm_spans: vec![]
            }
        );
    }

    #[test]
    fn needles_are_final_segments() {
        assert_eq!(needle_of("Vec::<T,A>::push").as_deref(), Some("push"));
        assert_eq!(needle_of("<i8 as Clone>::clone").as_deref(), Some("clone"));
        assert_eq!(needle_of("core::mem::swap::<T>").as_deref(), Some("swap"));
        assert_eq!(needle_of("<[T]>::first").as_deref(), Some("first"));
    }
}
