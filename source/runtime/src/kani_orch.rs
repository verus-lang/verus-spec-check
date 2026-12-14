//! Makes `cargo test` drive one `cargo kani --tests` side run for `#[vcheck(mode = "kani")]` targets.
//! Knobs: `VERUS_SPEC_CHECK_KANI=0` (opt out), `_TIMEOUT` (secs), `_INSTALL=1` (self-install), `_QUIET=1` (stderr).

use std::collections::BTreeMap;
use std::io::Read;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
pub struct HarnessResult {
    /// Full path as kani prints it, e.g. `__verus_spec_check_0::vcheck_safe_add`.
    pub path: String,
    pub verified: bool,
    /// Display only.
    pub time: Option<String>,
}

/// Shared across all report tests in the process so the side build runs once.
static SIDE_RUN: OnceLock<Result<BTreeMap<String, HarnessResult>, String>> = OnceLock::new();

/// Matches `expected` bare names by `::<name>` suffix; panics if kani is missing, any harness is refuted, or any never ran.
pub fn run_kani_report(crate_dir: &str, expected: &[&str]) {
    if expected.is_empty() {
        return;
    }
    // Only passing path without proof; requires an explicit user opt-out.
    if std::env::var("VERUS_SPEC_CHECK_KANI").as_deref() == Ok("0") {
        eprintln!(
            "verus_spec_check: kani tier disabled (VERUS_SPEC_CHECK_KANI=0) — {} `mode = \"kani\"` \
             harness(es) NOT proven in this run",
            expected.len()
        );
        return;
    }

    let results = SIDE_RUN
        .get_or_init(|| side_run(crate_dir))
        .as_ref()
        .unwrap_or_else(|why| panic!("verus_spec_check: kani tier failed: {why}"));

    let mut report = String::new();
    report.push_str("kani proof report (mode = \"kani\")\n");
    report.push_str("──────────────────────────────────\n");
    let mut refuted: Vec<&str> = Vec::new();
    let mut missing: Vec<&str> = Vec::new();
    for name in expected {
        let matches: Vec<&HarnessResult> = results
            .values()
            .filter(|r| r.path == *name || r.path.ends_with(&format!("::{name}")))
            .collect();
        if matches.is_empty() {
            missing.push(name);
            report.push_str(&format!("{name}    NOT ANALYZED\n"));
            continue;
        }
        for m in matches {
            if m.verified {
                let t = m.time.as_deref().unwrap_or("");
                report.push_str(&format!("{name}    verified  {t}\n"));
            } else {
                refuted.push(name);
                report.push_str(&format!("{name}    REFUTED\n"));
            }
        }
    }
    print_report(&report);

    if !refuted.is_empty() || !missing.is_empty() {
        let mut msg = String::from("verus_spec_check: kani tier failed:\n");
        for r in &refuted {
            msg.push_str(&format!(
                "  {r}: REFUTED — kani found an input violating the contract \
                 (rerun `cargo kani --tests --harness {r}` for the counterexample trace)\n"
            ));
        }
        for m in &missing {
            msg.push_str(&format!(
                "  {m}: expected proof harness never appeared in kani's output — \
                 the gate must not pass vacuously\n"
            ));
        }
        panic!("{msg}");
    }
}

fn side_run(crate_dir: &str) -> Result<BTreeMap<String, HarnessResult>, String> {
    probe_or_install()?;

    // Separate target dir so kani codegen does not thrash the primary cache.
    let base = std::env::var("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| PathBuf::from("target"));
    let scratch = base.join("verus-spec-check-kani");

    eprintln!(
        "verus_spec_check: running `cargo kani --tests` (first run compiles the dependency \
         graph under kani's codegen — minutes; later runs reuse {scratch:?})"
    );

    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let mut child = Command::new(&cargo)
        .args(["kani", "--tests"])
        .current_dir(crate_dir)
        .env("CARGO_TARGET_DIR", &scratch)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawn `cargo kani --tests`: {e}"))?;

    // Drain pipes on threads; reading after wait can deadlock on full buffers.
    let timeout: Option<Duration> = std::env::var("VERUS_SPEC_CHECK_KANI_TIMEOUT")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .map(Duration::from_secs);
    let mut stdout_pipe = child.stdout.take().expect("piped stdout");
    let mut stderr_pipe = child.stderr.take().expect("piped stderr");
    let out_thread = std::thread::spawn(move || {
        let mut s = String::new();
        let _ = stdout_pipe.read_to_string(&mut s);
        s
    });
    let err_thread = std::thread::spawn(move || {
        let mut s = String::new();
        let _ = stderr_pipe.read_to_string(&mut s);
        s
    });
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child
            .try_wait()
            .map_err(|e| format!("wait on cargo kani: {e}"))?
        {
            break status;
        }
        if let Some(cap) = timeout {
            if start.elapsed() > cap {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!(
                    "`cargo kani --tests` exceeded VERUS_SPEC_CHECK_KANI_TIMEOUT ({}s) and was \
                     killed. Raise the timeout, or investigate the slow harness with \
                     `cargo kani --tests --harness <name>`.",
                    cap.as_secs()
                ));
            }
        }
        std::thread::sleep(Duration::from_millis(200));
    };
    let stdout = out_thread.join().unwrap_or_default();
    let stderr = err_thread.join().unwrap_or_default();
    let combined = format!("{stdout}\n{stderr}");

    let results = parse_kani_output(&combined);

    // No results plus failure is a build/setup problem, not a refutation.
    if results.is_empty() {
        let tail: String = combined
            .lines()
            .rev()
            .take(30)
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .collect::<Vec<_>>()
            .join("\n");
        return Err(format!(
            "`cargo kani --tests` produced no harness results (exit: {status}). \
             Output tail:\n{tail}"
        ));
    }
    Ok(results)
}

fn probe_or_install() -> Result<(), String> {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let probe = |cargo: &str| {
        Command::new(cargo)
            .args(["kani", "--version"])
            .output()
            .map(|o| o.status.success())
            .unwrap_or(false)
    };
    if probe(&cargo) {
        return Ok(());
    }
    if std::env::var("VERUS_SPEC_CHECK_KANI_INSTALL").as_deref() == Ok("1") {
        eprintln!(
            "verus_spec_check: cargo-kani not found; VERUS_SPEC_CHECK_KANI_INSTALL=1 — installing \
             (downloads kani's toolchain + CBMC; this can take a while)"
        );
        let install_ok = Command::new(&cargo)
            .args(["install", "--locked", "kani-verifier"])
            .status()
            .map(|s| s.success())
            .unwrap_or(false);
        let setup_ok = install_ok
            && Command::new(&cargo)
                .args(["kani", "setup"])
                .status()
                .map(|s| s.success())
                .unwrap_or(false);
        if setup_ok && probe(&cargo) {
            return Ok(());
        }
        return Err("self-install failed — install manually: \
                    `cargo install --locked kani-verifier && cargo kani setup`"
            .to_string());
    }
    Err(
        "cargo-kani is not installed, but this crate has `#[vcheck(mode = \"kani\")]` \
         harnesses. Install it:\n    cargo install --locked kani-verifier && cargo kani setup\n\
         or set VERUS_SPEC_CHECK_KANI_INSTALL=1 to let the report install it, \
         or set VERUS_SPEC_CHECK_KANI=0 to skip the kani tier on this machine."
            .to_string(),
    )
}

/// Expects kani 0.6x `Checking harness X...` opening a block and `VERIFICATION:-` closing it.
fn parse_kani_output(out: &str) -> BTreeMap<String, HarnessResult> {
    let mut results = BTreeMap::new();
    let mut current: Option<String> = None;
    let mut time: Option<String> = None;
    for line in out.lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("Checking harness ") {
            current = Some(rest.trim_end_matches("...").to_string());
            time = None;
            continue;
        }
        if let Some(t) = line.strip_prefix("Verification Time: ") {
            time = Some(t.to_string());
        }
        if line.starts_with("VERIFICATION:-") {
            if let Some(path) = current.take() {
                let verified = line.contains("SUCCESSFUL");
                results.insert(
                    path.clone(),
                    HarnessResult {
                        path,
                        verified,
                        time: time.take(),
                    },
                );
            }
        }
    }
    // Times are display-only, so best-effort attachment is fine.
    results
}

/// `/dev/tty` by default so `cargo test` shows it inline; stderr in quiet mode.
fn print_report(s: &str) {
    #[cfg(unix)]
    if std::env::var("VERUS_SPEC_CHECK_KANI_QUIET").as_deref() != Ok("1") {
        use std::io::Write;
        if let Ok(mut tty) = std::fs::OpenOptions::new().write(true).open("/dev/tty") {
            if tty.write_all(s.as_bytes()).is_ok() {
                return;
            }
        }
    }
    eprintln!("{s}");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_successful_and_failed_blocks() {
        let out = "\
Checking harness __verus_spec_check_0::vcheck_good...

VERIFICATION:- SUCCESSFUL
Verification Time: 0.32s

Checking harness __verus_spec_check_0::vcheck_bad...

VERIFICATION:- FAILED

Complete - 1 successfully verified harnesses, 1 failures, 2 total.";
        let r = parse_kani_output(out);
        assert_eq!(r.len(), 2);
        assert!(r["__verus_spec_check_0::vcheck_good"].verified);
        assert!(!r["__verus_spec_check_0::vcheck_bad"].verified);
    }

    #[test]
    fn ignores_noise_outside_blocks() {
        let out = "Compiling foo\nVERIFICATION:- SUCCESSFUL\nwarning: bar";
        assert!(parse_kani_output(out).is_empty());
    }
}
