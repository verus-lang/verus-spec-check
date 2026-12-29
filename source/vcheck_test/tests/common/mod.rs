//! Snippet-based e2e suite modeled on verus's `rust_verify_test`; cases share one target dir per scaffold and mode.
//! Name verify tests `verify_*` so harness-only runs can `--skip verify_`.

#![allow(dead_code)]

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

// Each test binary compiles its own copy, hence the unused allows.

/// Snippet wrapped in the standard prelude and `verus! {}`.
#[allow(unused_macros)]
macro_rules! vcheck_code {
    ($($t:tt)*) => {
        crate::common::wrap_verus(stringify!($($t)*))
    };
}
#[allow(unused_imports)]
pub(crate) use vcheck_code;

/// Whole-file snippet: no prelude, no `verus! {}`.
#[allow(unused_macros)]
macro_rules! vcheck_code_raw {
    ($($t:tt)*) => {
        String::from(stringify!($($t)*))
    };
}
#[allow(unused_imports)]
pub(crate) use vcheck_code_raw;

/// Runs the snippet's harnesses via `cargo test --lib`.
#[allow(unused_macros)]
macro_rules! test_vcheck_one_file {
    ($(#[$attr:meta])* $name:ident $code:expr => $outcome:expr) => {
        $(#[$attr])*
        fn $name() {
            crate::common::run_harness_case(
                concat!(env!("CARGO_CRATE_NAME"), "_", stringify!($name)),
                &$code,
                $outcome,
                crate::common::Scaffold::Default,
            );
        }
    };
}
#[allow(unused_imports)]
pub(crate) use test_vcheck_one_file;

/// Like [`test_vcheck_one_file!`] with the bolero scaffold (for `mode = "fuzz" | "kani"`).
#[allow(unused_macros)]
macro_rules! test_bolero_one_file {
    ($(#[$attr:meta])* $name:ident $code:expr => $outcome:expr) => {
        $(#[$attr])*
        fn $name() {
            crate::common::run_harness_case(
                concat!(env!("CARGO_CRATE_NAME"), "_", stringify!($name)),
                &$code,
                $outcome,
                crate::common::Scaffold::Bolero,
            );
        }
    };
}
#[allow(unused_imports)]
pub(crate) use test_bolero_one_file;

/// Covext scaffold with external-coverage orchestration enabled; skips without llvm-tools.
#[allow(unused_macros)]
macro_rules! test_covext_one_file {
    ($(#[$attr:meta])* $name:ident $code:expr => $outcome:expr) => {
        $(#[$attr])*
        fn $name() {
            crate::common::run_covext_case(
                concat!(env!("CARGO_CRATE_NAME"), "_", stringify!($name)),
                &$code,
                $outcome,
            );
        }
    };
}
#[allow(unused_imports)]
pub(crate) use test_covext_one_file;

/// Runs `cargo kani --tests` on the bolero scaffold; skips without cargo-kani.
#[allow(unused_macros)]
macro_rules! test_kani_one_file {
    ($(#[$attr:meta])* $name:ident $code:expr => $outcome:expr) => {
        $(#[$attr])*
        fn $name() {
            crate::common::run_kani_case(
                concat!(env!("CARGO_CRATE_NAME"), "_", stringify!($name)),
                &$code,
                $outcome,
            );
        }
    };
}
#[allow(unused_imports)]
pub(crate) use test_kani_one_file;

/// Plain `cargo test` with the kani report orchestration enabled.
#[allow(unused_macros)]
macro_rules! test_kani_report_one_file {
    ($(#[$attr:meta])* $name:ident $code:expr => $outcome:expr) => {
        $(#[$attr])*
        fn $name() {
            crate::common::run_kani_report_case(
                concat!(env!("CARGO_CRATE_NAME"), "_", stringify!($name)),
                &$code,
                $outcome,
            );
        }
    };
}
#[allow(unused_imports)]
pub(crate) use test_kani_report_one_file;

/// Runs `cargo verus focus`; name these `verify_*`.
#[allow(unused_macros)]
macro_rules! test_verify_one_file {
    ($(#[$attr:meta])* $name:ident $code:expr => $outcome:expr) => {
        $(#[$attr])*
        fn $name() {
            crate::common::run_verify_case(
                concat!(env!("CARGO_CRATE_NAME"), "_", stringify!($name)),
                &$code,
                $outcome,
                crate::common::Scaffold::Default,
            );
        }
    };
}
#[allow(unused_imports)]
pub(crate) use test_verify_one_file;

/// Each scaffold gets its own target dir so differing features don't thrash fingerprints.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Scaffold {
/// examples/ template, proptest backend.
    Default,
    Bolero,
/// Default plus a local `covext_dep` crate as the external-coverage subject.
    CovExt,
}

impl Scaffold {
    fn template(self) -> &'static str {
        match self {
            Scaffold::Default => "Cargo.toml.in",
            Scaffold::Bolero => "Cargo.bolero.toml.in",
            Scaffold::CovExt => "Cargo.covext.toml.in",
        }
    }

/// Per mode too, since `cargo verus` passes different flags.
    fn shared_dir(self, mode: &str) -> String {
        match self {
            Scaffold::Default => format!("shared-{mode}"),
            Scaffold::Bolero => format!("shared-bolero-{mode}"),
            Scaffold::CovExt => format!("shared-covext-{mode}"),
        }
    }
}

/// Coarse branches so the default 256 samples reach every arm, keeping `threshold = 100` deterministic.
const COVEXT_DEP_LIB: &str = r#"
/// Stand-in for "code we do not control".
pub fn classify(x: u8) -> u8 {
    if x < 128 {
        1
    } else {
        2
    }
}

/// MATCH-based (no `if` anywhere): rustc's branch instrumentation emits
/// NO llvm branch records for this shape, so a 100% branch threshold on
/// it can only be satisfied through MIR-arm witnessing (each arm's body
/// is its own counted region; the covdriver manifest anchors them).
/// Four uniform 64-wide buckets keep every arm reachable with
/// certainty at the default sample counts.
pub fn grade(x: u8) -> u8 {
    match x / 64 {
        0 => 10,
        1 => 20,
        2 => 30,
        _ => 40,
    }
}
"#;

const COVEXT_DEP_MANIFEST: &str = r#"[package]
name = "covext_dep"
version = "0.1.0"
edition = "2021"
"#;

#[derive(Debug, Clone, Copy)]
pub enum HarnessOutcome {
/// All tests pass and exactly `harnesses` harnesses ran (catches silent non-generation).
    Pass { harnesses: usize },
/// Also requires the `#[vcheck_cov_mutate]` reporter test ran.
    PassWithMutationReport { harnesses: usize },
/// Also requires the `#[vcheck_cov_fuzz]` reporter test ran.
    PassWithCovFuzzReport { harnesses: usize },
/// Also requires every needle in the report output.
    PassWithCovFuzzReportContaining {
        harnesses: usize,
        needles: &'static [&'static str],
    },
/// Also requires the `mode = "kani"` reporter test ran and passed.
    PassWithKaniReport { harnesses: usize },
/// Builds but some harness fails: the detector must flag a known-unsound spec.
    FailsHarness,
/// Like `FailsHarness`, and the output contains `needle`.
    FailsHarnessWith { needle: &'static str },
/// Compilation fails and emits `needle`.
    FailsBuildWith { needle: &'static str },
}

#[derive(Debug, Clone, Copy)]
pub enum KaniOutcome {
    Proves,
/// Some harness is refuted; distinguishes real checking from vacuous analysis.
    Refutes,
}

#[derive(Debug, Clone, Copy)]
pub enum VerifyOutcome {
    Verifies,
/// Non-zero exit that is not a missing cargo-verus.
    VerifyErr,
}

pub fn run_harness_case(case: &str, code: &str, outcome: HarnessOutcome, scaffold: Scaffold) {
    let dir = materialize(case, code, scaffold);
    let args: &[&str] = if matches!(
        outcome,
        HarnessOutcome::PassWithCovFuzzReportContaining { .. }
    ) {
        &["test", "--lib", "--", "--nocapture"]
    } else {
        &["test", "--lib"]
    };
    let out = run_cargo(&dir, args, &scaffold.shared_dir("harness"));
    assert_harness_outcome(case, &dir, &out, outcome);
}

/// Skips without llvm-tools, which would otherwise surface as a threshold failure.
pub fn run_covext_case(case: &str, code: &str, outcome: HarnessOutcome) {
    if let Err(why) = llvm_tools_status() {
        eprintln!(
            "{case}: SKIPPED — {why}. External-coverage cases need the \
             llvm-tools rustup component (`rustup component add llvm-tools`)."
        );
        return;
    }
    // Without nightly branch instrumentation the stable proxy cannot meet `threshold = 100`.
    if let Err(why) = nightly_toolchain_status() {
        eprintln!(
            "{case}: SKIPPED — {why}. External-coverage cases need a nightly \
             toolchain (`rustup toolchain install nightly`)."
        );
        return;
    }
    let scaffold = Scaffold::CovExt;
    let dir = materialize(case, code, scaffold);
    let out = run_cargo_env(
        &dir,
        &["test", "--lib"],
        &scaffold.shared_dir("harness"),
        &[("VERUS_SPEC_CHECK_COV_FUZZ_EXT", "1")],
    );
    assert_harness_outcome(case, &dir, &out, outcome);
}

/// Campaign mode: exactly one elected report test fails with every expansion's violations; the rest no-op.
pub fn run_campaign_case(case: &str, code: &str, violation_needles: &[&str]) {
    let scaffold = Scaffold::Default;
    let dir = materialize(case, code, scaffold);
    let out = run_cargo_env(
        &dir,
        &["test", "--lib"],
        &scaffold.shared_dir("harness"),
        &[("VERUS_SPEC_CHECK_COV_CAMPAIGN", "1")],
    );
    let combined = combined_output(&out);
    assert!(
        !is_build_error(&combined),
        "{case}: fixture failed to BUILD:\n{}",
        tail(&combined, 60),
    );
    assert!(
        !out.status.success(),
        "{case}: campaign case must fail its thresholds\n{}",
        tail(&combined, 60),
    );
    let report_line = |l: &&str| l.starts_with("test ") && l.contains("__vcheck_cov_fuzz_report");
    let report_ok = combined
        .lines()
        .filter(report_line)
        .filter(|l| l.trim_end().ends_with("ok"))
        .count();
    let report_failed = combined
        .lines()
        .filter(report_line)
        .filter(|l| l.trim_end().ends_with("FAILED"))
        .count();
    assert_eq!(
        report_failed,
        1,
        "{case}: exactly one elected report test must run (and fail) the \
         aggregated campaign; got {report_failed} failing report tests\n{}",
        tail(&combined, 60),
    );
    assert!(
        report_ok >= 1,
        "{case}: the non-elected report test(s) must no-op and pass\n{}",
        tail(&combined, 60),
    );
    for needle in violation_needles {
        assert!(
            combined.contains(needle),
            "{case}: aggregated campaign violation message must include \
             `{needle}` (all expansions' targets in ONE report)\n{}",
            tail(&combined, 80),
        );
    }
    assert!(
        combined.contains("per-module summary:"),
        "{case}: campaign report must include the per-module summary table\n{}",
        tail(&combined, 80),
    );
}

/// Like [`run_covext_case`] with MIR arm witnessing; also needs nightly rust-src and rustc-dev.
pub fn run_covext_mir_case(case: &str, code: &str, outcome: HarnessOutcome) {
    if let Err(why) = llvm_tools_status() {
        eprintln!("{case}: SKIPPED — {why}.");
        return;
    }
    if let Err(why) = covdriver_toolchain_status() {
        eprintln!(
            "{case}: SKIPPED — {why}. Arm-witnessing cases need \
             `rustup component add rustc-dev rust-src --toolchain nightly`."
        );
        return;
    }
    let scaffold = Scaffold::CovExt;
    let dir = materialize(case, code, scaffold);
    let out = run_cargo_env(
        &dir,
        &["test", "--lib"],
        &scaffold.shared_dir("harness"),
        &[
            ("VERUS_SPEC_CHECK_COV_FUZZ_EXT", "1"),
            ("VERUS_SPEC_CHECK_COVEXT_MIR", "1"),
        ],
    );
    assert_harness_outcome(case, &dir, &out, outcome);
}

fn nightly_toolchain_status() -> Result<(), String> {
    let ok = Command::new("rustup")
        .args(["run", "nightly", "rustc", "--print", "sysroot"])
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if ok {
        Ok(())
    } else {
        Err("no nightly toolchain reachable via rustup".to_string())
    }
}

fn covdriver_toolchain_status() -> Result<(), String> {
    let out = Command::new("rustup")
        .args(["component", "list", "--toolchain", "nightly", "--installed"])
        .output()
        .map_err(|e| format!("spawn rustup: {e}"))?;
    if !out.status.success() {
        return Err("no nightly toolchain reachable via rustup".to_string());
    }
    let installed = String::from_utf8_lossy(&out.stdout);
    for needed in ["rustc-dev", "rust-src"] {
        if !installed.lines().any(|l| l.starts_with(needed)) {
            return Err(format!("nightly `{needed}` component not installed"));
        }
    }
    Ok(())
}

fn llvm_tools_status() -> Result<(), String> {
    let out = Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .map_err(|e| format!("spawn rustc: {e}"))?;
    if !out.status.success() {
        return Err("rustc --print sysroot failed".to_string());
    }
    let sysroot = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let host = Command::new("rustc")
        .args(["-vV"])
        .output()
        .ok()
        .and_then(|o| {
            String::from_utf8_lossy(&o.stdout)
                .lines()
                .find_map(|l| l.strip_prefix("host: ").map(|s| s.trim().to_string()))
        })
        .ok_or_else(|| "could not determine host triple".to_string())?;
    let bin = std::path::Path::new(&sysroot)
        .join("lib/rustlib")
        .join(host)
        .join("bin");
    if bin.join("llvm-profdata").exists() && bin.join("llvm-cov").exists() {
        return Ok(());
    }
    // Non-rustup toolchains (nixpkgs) put the tools on PATH instead of the sysroot.
    let on_path = |name: &str| {
        std::env::var_os("PATH")
            .map(|p| std::env::split_paths(&p).any(|d| d.join(name).is_file()))
            .unwrap_or(false)
    };
    if on_path("llvm-profdata") && on_path("llvm-cov") {
        Ok(())
    } else {
        Err("llvm-tools not installed in the active toolchain (and not on PATH)".to_string())
    }
}

fn assert_harness_outcome(case: &str, dir: &PathBuf, out: &Output, outcome: HarnessOutcome) {
    let combined = combined_output(out);
    let t = harness_results(out);
    let (ok, failed) = (t.ok, t.failed);

    match outcome {
        HarnessOutcome::Pass { harnesses }
        | HarnessOutcome::PassWithMutationReport { harnesses }
        | HarnessOutcome::PassWithCovFuzzReport { harnesses }
        | HarnessOutcome::PassWithCovFuzzReportContaining { harnesses, .. }
        | HarnessOutcome::PassWithKaniReport { harnesses } => {
            assert!(
                out.status.success(),
                "{case}: expected all tests to pass (crate at {}):\n{}",
                dir.display(),
                tail(&combined, 60),
            );
            assert_eq!(
                ok,
                harnesses,
                "{case}: expected {harnesses} generated harness test(s), saw {ok} \
                 — if 0, harness generation silently produced nothing \
                 (crate at {}):\n{}",
                dir.display(),
                tail(&combined, 60),
            );
            if matches!(outcome, HarnessOutcome::PassWithMutationReport { .. }) {
                assert!(
                    t.mutation_report,
                    "{case}: expected a #[vcheck_cov_mutate] mutation report test, \
                     none ran (crate at {}):\n{}",
                    dir.display(),
                    tail(&combined, 60),
                );
            }
            if matches!(
                outcome,
                HarnessOutcome::PassWithCovFuzzReport { .. }
                    | HarnessOutcome::PassWithCovFuzzReportContaining { .. }
            ) {
                assert!(
                    t.cov_fuzz_report,
                    "{case}: expected a #[vcheck_cov_fuzz] branch coverage report test, \
                     none ran (crate at {}):\n{}",
                    dir.display(),
                    tail(&combined, 60),
                );
            }
            if let HarnessOutcome::PassWithCovFuzzReportContaining { needles, .. } = outcome {
                for needle in needles {
                    assert!(
                        combined.contains(needle),
                        "{case}: passing coverage report lacks {needle:?} \
                         (crate at {}):\n{}",
                        dir.display(),
                        tail(&combined, 80),
                    );
                }
            }
            if matches!(outcome, HarnessOutcome::PassWithKaniReport { .. }) {
                assert!(
                    t.kani_report,
                    "{case}: expected a mode=\"kani\" proof report test, none ran \
                     (crate at {}):\n{}",
                    dir.display(),
                    tail(&combined, 60),
                );
            }
        }
        HarnessOutcome::FailsHarness | HarnessOutcome::FailsHarnessWith { .. } => {
            assert!(
                !is_build_error(&combined),
                "{case}: soundness fixture must BUILD and fail at test time, \
                 got a build error (crate at {}):\n{}",
                dir.display(),
                tail(&combined, 60),
            );
            assert!(
                !out.status.success() && failed > 0,
                "{case}: unsound-spec fixture PASSED ({ok} ok, {failed} failed) — \
                 detector regression (crate at {}):\n{}",
                dir.display(),
                tail(&combined, 60),
            );
            if let HarnessOutcome::FailsHarnessWith { needle } = outcome {
                assert!(
                    combined.contains(needle),
                    "{case}: harness failed as expected, but the output lacks \
                     {needle:?} (crate at {}):\n{}",
                    dir.display(),
                    tail(&combined, 60),
                );
            }
        }
        HarnessOutcome::FailsBuildWith { needle } => {
            assert!(
                !out.status.success() && is_build_error(&combined),
                "{case}: expected compilation to fail (crate at {}):\n{}",
                dir.display(),
                tail(&combined, 60),
            );
            assert!(
                combined.contains(needle),
                "{case}: compilation failed, but the output lacks {needle:?} \
                 (crate at {}):\n{}",
                dir.display(),
                tail(&combined, 60),
            );
        }
    }
}

/// Only tier exercising `requires` -> `kani::assume` and the 256-bit spec-int model; skips without cargo-kani.
pub fn run_kani_case(case: &str, code: &str, outcome: KaniOutcome) {
    if let Err(why) = kani_toolchain_status() {
        eprintln!(
            "{case}: SKIPPED — {why}. Kani cases need cargo-kani \
             (`cargo install --locked kani-verifier && cargo kani setup`)."
        );
        return;
    }
    let scaffold = Scaffold::Bolero;
    let dir = materialize(case, code, scaffold);
    // Dedicated target dir: kani's codegen backend would thrash the harness cache.
    let out = run_cargo(&dir, &["kani", "--tests"], &scaffold.shared_dir("kani"));
    let combined = combined_output(&out);

    match outcome {
        KaniOutcome::Proves => {
            assert!(
                out.status.success() && combined.contains("VERIFICATION:- SUCCESSFUL"),
                "{case}: expected every kani harness to verify (crate at {}):\n{}",
                dir.display(),
                tail(&combined, 60),
            );
        }
        KaniOutcome::Refutes => {
            assert!(
                !is_build_error(&combined),
                "{case}: refutation fixture must BUILD and fail at verification \
                 time, got a build error (crate at {}):\n{}",
                dir.display(),
                tail(&combined, 60),
            );
            assert!(
                !out.status.success() && combined.contains("VERIFICATION:- FAILED"),
                "{case}: broken-contract fixture VERIFIED — kani-tier detector \
                 regression (crate at {}):\n{}",
                dir.display(),
                tail(&combined, 60),
            );
        }
    }
}

/// Plain `cargo test` with kani orchestration enabled; skips without cargo-kani.
pub fn run_kani_report_case(case: &str, code: &str, outcome: HarnessOutcome) {
    if let Err(why) = kani_toolchain_status() {
        eprintln!(
            "{case}: SKIPPED — {why}. Kani cases need cargo-kani \
             (`cargo install --locked kani-verifier && cargo kani setup`)."
        );
        return;
    }
    let scaffold = Scaffold::Bolero;
    let dir = materialize(case, code, scaffold);
    let out = run_cargo_env(
        &dir,
        &["test", "--lib"],
        &scaffold.shared_dir("harness"),
        &[
            ("VERUS_SPEC_CHECK_KANI", "1"),
            // Avoid /dev/tty, which bypasses this suite's capture.
            ("VERUS_SPEC_CHECK_KANI_QUIET", "1"),
        ],
    );
    assert_harness_outcome(case, &dir, &out, outcome);
}

fn kani_toolchain_status() -> Result<(), String> {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let ok = Command::new(cargo)
        .args(["kani", "--version"])
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if ok {
        Ok(())
    } else {
        Err("no working `cargo kani` on PATH".to_string())
    }
}

pub fn run_verify_case(case: &str, code: &str, outcome: VerifyOutcome, scaffold: Scaffold) {
    let dir = materialize(case, code, scaffold);
    // Probe first: a stale `cargo-verus` without `verus` fails with an unrecognizable message.
    if let Err(why) = verus_toolchain_status() {
        panic!(
            "{case}: {why}\n\
             Verify tests need the pinned Verus toolchain. Either run them \
             inside the dev shell:\n\
             \x20   nix develop --command cargo test -p verus_spec_check_test\n\
             or skip them:\n\
             \x20   cargo test -p verus_spec_check_test -- --skip verify_"
        );
    }

    let out = run_cargo(&dir, &["verus", "focus"], &scaffold.shared_dir("verify"));
    let combined = combined_output(&out);

    match outcome {
        VerifyOutcome::Verifies => assert!(
            out.status.success(),
            "{case}: expected clean verification (crate at {}):\n{}",
            dir.display(),
            tail(&combined, 60),
        ),
        VerifyOutcome::VerifyErr => assert!(
            !out.status.success(),
            "{case}: expected a verification error but it verified clean \
             (crate at {}):\n{}",
            dir.display(),
            tail(&combined, 60),
        ),
    }
}

pub fn wrap_verus(snippet: &str) -> String {
    format!(
        "#![allow(unused_imports)]\n\
         use vstd::prelude::*;\n\
         use verus_spec_check::*;\n\
         use verus_spec_check_vstd_ext::*;\n\
         \n\
         verus! {{\n\
         \n\
         {snippet}\n\
         \n\
         }} // verus!\n"
    )
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("repo root")
}

/// Read from vstd_ext's manifest so sync-verus.sh stays the single version bump point.
fn version_pin() -> String {
    let manifest = repo_root().join("source/vstd_ext/Cargo.toml");
    let text = fs::read_to_string(&manifest)
        .unwrap_or_else(|e| panic!("read {}: {e}", manifest.display()));
    for line in text.lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("vstd = \"=") {
            if let Some(v) = rest.split('"').next() {
                return v.to_string();
            }
        }
    }
    panic!("no `vstd = \"=...\"` pin found in {}", manifest.display());
}

fn materialize(case: &str, code: &str, scaffold: Scaffold) -> PathBuf {
    let root = repo_root();
    let dir = root.join("target/vcheck_test/cases").join(case);
    fs::create_dir_all(dir.join("src")).expect("create case dir");

    let template = root
        .join("source/vcheck_test/scaffold")
        .join(scaffold.template());
    let manifest = fs::read_to_string(&template)
        .unwrap_or_else(|e| panic!("read {}: {e}", template.display()))
        .replace("@NAME@", case)
        .replace("@ROOT@", root.to_str().expect("utf-8 repo root path"))
        .replace("@PIN@", &version_pin());

    fs::write(dir.join("Cargo.toml"), manifest).expect("write Cargo.toml");
    fs::write(dir.join("src/lib.rs"), code).expect("write src/lib.rs");

    if scaffold == Scaffold::CovExt {
        let dep = dir.join("covext_dep");
        fs::create_dir_all(dep.join("src")).expect("create covext_dep dir");
        fs::write(dep.join("Cargo.toml"), COVEXT_DEP_MANIFEST)
            .expect("write covext_dep Cargo.toml");
        fs::write(dep.join("src/lib.rs"), COVEXT_DEP_LIB).expect("write covext_dep lib.rs");
    }
    dir
}

fn run_cargo(dir: &PathBuf, args: &[&str], shared: &str) -> Output {
    run_cargo_env(dir, args, shared, &[])
}

/// `extra_env` applies after the defaults so a case can re-enable what they disable.
fn run_cargo_env(dir: &PathBuf, args: &[&str], shared: &str, extra_env: &[(&str, &str)]) -> Output {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let target_dir = repo_root().join("target/vcheck_test").join(shared);
    Command::new(cargo)
        .args(args)
        .current_dir(dir)
        .env("CARGO_TARGET_DIR", &target_dir)
        // Reporters default to /dev/tty, which would bypass this suite's capture.
        .env("VERUS_SPEC_CHECK_COV_MUTATE_QUIET", "1")
        .env("VERUS_SPEC_CHECK_COV_FUZZ_QUIET", "1")
        // Host-dependent orchestrations are off by default; dedicated cases opt back in.
        .env("VERUS_SPEC_CHECK_COV_FUZZ_EXT", "0")
        .env("VERUS_SPEC_CHECK_COVEXT_MIR", "0")
        .env("VERUS_SPEC_CHECK_KANI", "0")
        .envs(
            extra_env
                .iter()
                .map(|(k, v)| (k.to_string(), v.to_string())),
        )
        .output()
        .expect("spawn cargo")
}

fn combined_output(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

#[derive(Debug, Default, Clone, Copy)]
pub struct Tally {
    pub ok: usize,
    pub failed: usize,
    pub mutation_report: bool,
    pub cov_fuzz_report: bool,
    pub kani_report: bool,
}

/// Counts `vcheck_<fn>` and `__vcheck_assert*` harnesses; reporter and replay tests are tracked separately.
fn harness_results(out: &Output) -> Tally {
    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut t = Tally::default();
    for line in stdout.lines() {
        let line = line.trim();
        let Some(rest) = line.strip_prefix("test __verus_spec_check") else {
            continue;
        };
        let leaf = rest.rsplit("::").next().unwrap_or("");
        // Reporters stay out of the `ok` count, but a FAILED reporter is a real failure.
        if leaf.starts_with("__vcheck_mutation_report") {
            t.mutation_report = true;
            if line.ends_with("... FAILED") {
                t.failed += 1;
            }
            continue;
        }
        if leaf.starts_with("__vcheck_cov_fuzz_report") {
            t.cov_fuzz_report = true;
            if line.ends_with("... FAILED") {
                t.failed += 1;
            }
            continue;
        }
        if leaf.starts_with("__vcheck_covext_replay_") {
            if line.ends_with("... FAILED") {
                t.failed += 1;
            }
            continue;
        }
        if leaf.starts_with("__vcheck_kani_report") {
            t.kani_report = true;
            if line.ends_with("... FAILED") {
                t.failed += 1;
            }
            continue;
        }
        if line.ends_with("... ok") {
            t.ok += 1;
        } else if line.ends_with("... FAILED") {
            t.failed += 1;
        }
    }
    t
}

/// `error:` alone also matches ordinary test failures.
fn is_build_error(combined: &str) -> bool {
    combined.contains("could not compile") || combined.lines().any(|l| l.starts_with("error["))
}

/// Checks `verus` and `cargo-verus` separately; a stale partial install can have one without the other.
fn verus_toolchain_status() -> Result<(), String> {
    let verus_ok = Command::new("verus")
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if !verus_ok {
        return Err("no working `verus` binary on PATH.".to_string());
    }

    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let subcmd_ok = Command::new(cargo)
        .args(["verus", "--help"])
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    if !subcmd_ok {
        return Err(
            "`verus` is on PATH but the `cargo verus` subcommand is not \
                    available."
                .to_string(),
        );
    }

    Ok(())
}

fn tail(s: &str, n: usize) -> String {
    let lines: Vec<&str> = s.lines().collect();
    let start = lines.len().saturating_sub(n);
    lines[start..].join("\n")
}
