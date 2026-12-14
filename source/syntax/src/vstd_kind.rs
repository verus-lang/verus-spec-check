//! `VstdKind` detection forked from Verus `builtin_macros`; drops the `expand_expr` cfg fallbacks (unavailable outside proc-macro crates), relying on `VSTD_KIND`.

use std::sync::OnceLock;

#[derive(Clone, Copy, Debug)]
pub enum VstdKind {
    IsVstd,
    /// Really only used for testing.
    NoVstd,
    Imported,
    /// Embeds vstd as modules, for verifying `core`.
    IsCore,
    ImportedViaCore,
}

/// `VSTD_KIND` wins, then the `CARGO_PKG_NAME == "vstd"` heuristic, else `Imported`.
pub fn vstd_kind() -> VstdKind {
    static VSTD_KIND: OnceLock<VstdKind> = OnceLock::new();
    *VSTD_KIND.get_or_init(|| {
        if let Ok(s) = std::env::var("VSTD_KIND") {
            if &s == "IsVstd" {
                return VstdKind::IsVstd;
            } else if &s == "NoVstd" {
                return VstdKind::NoVstd;
            } else if &s == "Imported" {
                return VstdKind::Imported;
            } else if &s == "IsCore" {
                return VstdKind::IsCore;
            } else if &s == "ImportedViaCore" {
                return VstdKind::ImportedViaCore;
            } else {
                panic!(
                    "The environment variable VSTD_KIND was set but its value ('{:}') is invalid. \
                     Allowed values are 'IsVstd', 'NoVstd', 'Imported', 'IsCore', and 'ImportedViaCore'",
                    s
                );
            }
        }

        // Plain cargo builds of vstd do not set VSTD_KIND.
        let is_vstd = std::env::var("CARGO_PKG_NAME").map_or(false, |s| s == "vstd");
        if is_vstd {
            return VstdKind::IsVstd;
        }

        VstdKind::Imported
    })
}
