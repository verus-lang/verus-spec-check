//! Runtime for `#[vcheck_cov_mutate]`: measures how well each fn's `ensures` kills body mutants, fully in-process.

use std::collections::BTreeMap;

#[derive(Clone, Debug)]
pub struct VcheckCovMutateTarget {
    /// Qualified for impl methods (`"Counter::step"`), bare ident for free fns.
    pub fn_name: &'static str,
    /// Informational only; the report uses per-mutant `line`.
    pub file: &'static str,
    pub mutants: &'static [VcheckCovMutant],
    /// Kill-rate percent (0..=100); below it the report panics.
    pub threshold: Option<u8>,
    /// Listed in the report but mutants are not run.
    pub skip: bool,
}

#[derive(Clone, Debug)]
pub struct VcheckCovMutant {
    pub idx: u32,
    pub line: u32,
    /// e.g. `"+ -> -"`.
    pub description: &'static str,
    /// Runs the mutant's in-process proptest harness.
    pub run: fn() -> MutantOutcome,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MutantOutcome {
    Killed,
    Survived,
    /// Every input rejected by the precondition; excluded from the kill-rate denominator.
    Inconclusive,
}

#[derive(Default, Debug)]
struct TargetResult {
    killed: u32,
    survived: u32,
    inconclusive: u32,
    survivors: Vec<&'static VcheckCovMutant>,
}

impl TargetResult {
    fn kill_rate_pct(&self) -> u32 {
        let denom = self.killed + self.survived;
        if denom == 0 {
            return 0;
        }
        (self.killed * 100) / denom
    }
}

/// Writes to `/dev/tty` so plain `cargo test` shows the report without `--nocapture`.
pub fn run_mutation_report(_crate_dir: &str, targets: &[VcheckCovMutateTarget]) {
    if targets.is_empty() {
        return;
    }
    let mut results: BTreeMap<&'static str, TargetResult> = BTreeMap::new();
    let mut skipped: Vec<&'static str> = Vec::new();
    for target in targets {
        if target.skip {
            skipped.push(target.fn_name);
            continue;
        }
        let mut tr = TargetResult::default();
        for m in target.mutants {
            match (m.run)() {
                MutantOutcome::Killed => tr.killed += 1,
                MutantOutcome::Survived => {
                    tr.survived += 1;
                    tr.survivors.push(m);
                }
                MutantOutcome::Inconclusive => tr.inconclusive += 1,
            }
        }
        results.insert(target.fn_name, tr);
    }

    let report = format_report(targets, &results, &skipped);
    print_to_terminal(&report);

    let mut violations: Vec<(String, u32, u8)> = Vec::new();
    for target in targets {
        if target.skip {
            continue;
        }
        if let Some(thr) = target.threshold {
            if let Some(tr) = results.get(target.fn_name) {
                let pct = tr.kill_rate_pct();
                if (pct as u8) < thr {
                    violations.push((target.fn_name.to_string(), pct, thr));
                }
            }
        }
    }
    if !violations.is_empty() {
        let lines: Vec<String> = violations
            .iter()
            .map(|(n, pct, thr)| format!("  {n}: kill rate {pct}% < threshold {thr}%"))
            .collect();
        panic!(
            "verus_spec_check cov_mutate threshold(s) violated:\n{}",
            lines.join("\n")
        );
    }
}

/// `VERUS_SPEC_CHECK_COV_MUTATE_QUIET=1` uses stderr instead, for nested harnesses and CI logs.
fn print_to_terminal(s: &str) {
    #[cfg(unix)]
    if !quiet_requested() {
        use std::io::Write;
        if let Ok(mut tty) = std::fs::OpenOptions::new().write(true).open("/dev/tty") {
            if tty.write_all(s.as_bytes()).is_ok() {
                return;
            }
        }
    }
    // No tty (e.g. headless CI) or quiet: stderr, visible only with `--nocapture`.
    eprint!("{}", s);
}

/// Any value except unset, empty, or `0` counts as quiet.
fn quiet_requested() -> bool {
    match std::env::var("VERUS_SPEC_CHECK_COV_MUTATE_QUIET") {
        Ok(v) => !v.is_empty() && v != "0",
        Err(_) => false,
    }
}

fn format_report(
    targets: &[VcheckCovMutateTarget],
    results: &BTreeMap<&'static str, TargetResult>,
    skipped: &[&'static str],
) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();

    let _ = writeln!(out);
    let _ = writeln!(out, "mutation coverage report");
    let _ = writeln!(out, "────────────────────────");

    let max_name = targets
        .iter()
        .map(|t| t.fn_name.len())
        .max()
        .unwrap_or(0)
        .max(20);

    let mut grand_killed: u32 = 0;
    let mut grand_total: u32 = 0;
    for target in targets {
        if target.skip {
            let _ = writeln!(out, "{:<width$}  skipped", target.fn_name, width = max_name);
            continue;
        }
        let Some(tr) = results.get(target.fn_name) else {
            continue;
        };
        if target.mutants.is_empty() {
            let _ = writeln!(
                out,
                "{:<width$}  (no mutation sites — body too small or only spec syntax)",
                target.fn_name,
                width = max_name
            );
            continue;
        }
        let scored = tr.killed + tr.survived;
        let pct = tr.kill_rate_pct();
        let threshold_note = match target.threshold {
            Some(t) => format!("  (threshold {}%)", t),
            None => String::new(),
        };
        let _ = writeln!(
            out,
            "{:<width$}  ensures clause kills {}/{} body mutants  ({}%){}",
            target.fn_name,
            tr.killed,
            scored,
            pct,
            threshold_note,
            width = max_name
        );
        if !tr.survivors.is_empty() {
            let _ = writeln!(out, "  surviving:");
            for s in &tr.survivors {
                let _ = writeln!(out, "    {}:{}  {}", target.file, s.line, s.description);
                let _ = writeln!(out, "                  ensures clause did not detect");
            }
        }
        if tr.inconclusive > 0 {
            let _ = writeln!(
                out,
                "  ({} inconclusive — all inputs rejected by prop_assume!)",
                tr.inconclusive
            );
        }
        grand_killed += tr.killed;
        grand_total += scored;
    }
    if grand_total > 0 {
        let overall_pct = (grand_killed * 100) / grand_total;
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "overall:  {} / {}  ({}%)",
            grand_killed, grand_total, overall_pct
        );
    } else {
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "overall:  no mutation sites found in any target — \
             coverage assessment doesn't apply to these bodies."
        );
    }
    if !skipped.is_empty() {
        let _ = writeln!(out, "skipped: {}", skipped.join(", "));
    }
    let _ = writeln!(out);
    out
}
