use verus_spec_check::*;

#[cfg(all(test, feature = "bolero"))]
mod bolero_reexport_check {
    #[test]
    fn bolero_paths_resolve() {
        #[allow(unused_imports)]
        use crate::bolero_generator::prelude::*;
        let _g = crate::bolero_generator::produce::<u32>();

        #[allow(unused_imports)]
        use crate::bolero::check;
    }

    // The engine's exact umbrella bolero paths work under a plain `cargo test`.
    #[test]
    fn bolero_generator_produces_value_via_umbrella_paths() {
        use crate::bolero_generator::driver::ByteSliceDriver;
        use crate::bolero_generator::prelude::*;

        let gen = crate::vcheck_gen::<u32>();
        let bytes = 0x9E37_79B9_7F4A_7C15u64.to_le_bytes();
        let mut driver = ByteSliceDriver::new(&bytes, &Default::default());
        let value = gen.generate(&mut driver);
        assert!(value.is_some(), "vcheck_gen::<u32>() produced no value");
    }
}

// `spec_real` paths the contract rewriter emits resolve and are not feature gated.
#[cfg(test)]
mod spec_real_reexport_check {
    #[test]
    fn vcheck_real_paths_resolve() {
        // Exact arithmetic, the property f64 gets wrong.
        crate::__vcheck_real::reset_defined();
        let half = crate::__vcheck_real::div(crate::__vcheck_real::from_int(1u8), 2u8);
        let one = crate::__vcheck_real::mul(&half, 2u8);
        assert!(crate::__vcheck_real::eq(one, crate::__vcheck_real::from_int(1u8)));
        assert!(crate::__vcheck_real::is_defined());

        // Undefined reals make the harness skip the case.
        crate::__vcheck_real::reset_defined();
        let _ = crate::__vcheck_real::div(crate::__vcheck_real::from_int(1u8), 0u8);
        assert!(!crate::__vcheck_real::is_defined());
        crate::__vcheck_real::reset_defined();
        let _ = crate::__vcheck_real::from_f64(f64::NAN);
        assert!(!crate::__vcheck_real::is_defined());

        let _r: crate::SpecReal = crate::__vcheck_real::from_f64(0.5);
    }
}

// Deliberately not gated on `bolero`: checks manifest text so an opt-out build cannot mask a regression.
#[cfg(test)]
mod default_feature_manifest_check {
    /// Hand-rolled scan of the single-line `default = [...]` key (no `toml` dep).
    fn default_feature_list(manifest: &str) -> Vec<String> {
        for line in manifest.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with('#') {
                continue;
            }
            // Must not match `default-features` on dependency lines.
            let Some(after_key) = trimmed.strip_prefix("default") else {
                continue;
            };
            let after_key = after_key.trim_start();
            let Some(after_eq) = after_key.strip_prefix('=') else {
                continue;
            };
            let rhs = after_eq.trim();
            if let Some(inner) = rhs.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
                return inner
                    .split(',')
                    .map(|s| s.trim().trim_matches('"').to_string())
                    .filter(|s| !s.is_empty())
                    .collect();
            }
        }
        Vec::new()
    }

    #[test]
    fn umbrella_defaults_include_bolero() {
        let manifest = include_str!("../Cargo.toml");
        let defaults = default_feature_list(manifest);
        assert!(
            defaults.iter().any(|f| f == "bolero"),
            "verus_spec_check umbrella `default` features must include \"bolero\" \
             (bolero is packaged by default); found {defaults:?}"
        );
    }

    #[test]
    fn runtime_defaults_include_bolero() {
        let manifest = include_str!("../../runtime/Cargo.toml");
        let defaults = default_feature_list(manifest);
        assert!(
            defaults.iter().any(|f| f == "bolero"),
            "verus_spec_check_runtime `default` features must include \"bolero\" \
             (bolero is packaged by default); found {defaults:?}"
        );
    }

    // Guards the parser so the checks above cannot pass vacuously.
    #[test]
    fn parser_extracts_and_ignores_correctly() {
        assert_eq!(
            default_feature_list("[features]\ndefault = [\"bolero\"]\n"),
            vec!["bolero".to_string()]
        );
        assert_eq!(
            default_feature_list("default = [\"a\", \"b\"]\n"),
            vec!["a".to_string(), "b".to_string()]
        );
        assert!(default_feature_list("dep = { default-features = false }\n").is_empty());
        assert!(default_feature_list("# default = [\"bolero\"]\n").is_empty());
        assert!(default_feature_list("[features]\nbolero = []\n").is_empty());
    }
}
