//! Runtime for `#[vcheck_cov_fuzz]`: branch arms reached by spec-domain inputs, and those reached while an `ensures` clause engages.
//! Both are search-based lower bounds; engagement is antecedent truth only, so trivially true consequents need `#[vcheck_cov_mutate]`.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, Ordering};

// `#[distributed_slice(...)]` in generated code needs a nameable path.
#[doc(hidden)]
pub use linkme;

/// One entry per macro expansion; populated only in test builds.
#[linkme::distributed_slice]
pub static VCHECK_COV_FUZZ_REGISTRY: [VcheckCovFuzzRegistryEntry];

#[derive(Debug)]
pub struct VcheckCovFuzzRegistryEntry {
    /// Expanding crate's `CARGO_MANIFEST_DIR`; the side-profile build runs here.
    pub crate_dir: &'static str,
    pub targets: &'static [VcheckCovFuzzTarget],
}

#[derive(Debug)]
pub struct VcheckCovFuzzTarget {
    /// Collision-safe key for maps, replay selection, and artifacts; `fn_name` is display-only.
    pub target_id: &'static str,
    /// Qualified for impl methods (`"Counter::step"`), bare ident for free fns.
    pub fn_name: &'static str,
    pub file: &'static str,
    /// Arm cap hit: partial evidence that can never satisfy a threshold.
    pub branch_cap_hit: bool,
    /// `branches[i]` describes `hits[i]`.
    pub branches: &'static [VcheckCovFuzzBranch],
    pub hits: &'static [AtomicBool],
    /// Arms reached while some `ensures` clause engaged (antecedent held); the statistic `threshold` gates.
    pub covered: &'static [AtomicBool],
    /// Arms reached only when engagement was unknowable (unlowerable antecedent); neither covered nor unspecified.
    pub indeterminate: &'static [AtomicBool],
    pub unlowerable_ensures: &'static [VcheckCovFuzzUnlowerableClause],
    pub run: fn() -> CovFuzzRunStats,
    /// Percent (0..=100); below it the report panics.
    pub threshold: Option<u8>,
    /// Listed in the report but the search is not run.
    pub skip: bool,
    /// Set for `assume_specification` wrappers: no twin (`branches`/`hits` empty, `run` a stub); measured by llvm-cov side profile.
    pub external: Option<VcheckCovFuzzExternal>,
}

/// One ensures clause whose engagement antecedent has no runtime lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VcheckCovFuzzUnlowerableClause {
    pub clause: usize,
    pub reason: &'static str,
}

#[derive(Debug)]
pub struct VcheckCovFuzzExternal {
    /// e.g. `<[u8]>::binary_search`; matched against demangled names in the profile.
    pub target_path: &'static str,
    /// Lets the matcher tell generic `[T]` from concrete `[u8]` without naming conventions.
    pub generic_type_params: &'static [&'static str],
    /// Compile-time rescue selector; cannot use `module_path!()` like `target_id`.
    pub compile_selector: &'static str,
    pub replay_test: &'static str,
    pub recorder: fn() -> CovExtRecording,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ClauseMask {
    words: Vec<u64>,
}

impl ClauseMask {
    pub fn new(clause_count: usize) -> Self {
        Self {
            words: vec![0; clause_count.saturating_add(63) / 64],
        }
    }

    pub fn set(&mut self, clause: usize) {
        if let Some(word) = self.words.get_mut(clause / 64) {
            *word |= 1u64 << (clause % 64);
        }
    }

    pub fn contains(&self, clause: usize) -> bool {
        self.words
            .get(clause / 64)
            .map(|word| word & (1u64 << (clause % 64)) != 0)
            .unwrap_or(false)
    }

    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|word| *word == 0)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CovExtSample {
    pub genome: Vec<u8>,
    pub engaged_clauses: ClauseMask,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CovExtRecording {
    pub clause_count: usize,
    pub samples: Vec<CovExtSample>,
    pub unlowerable_clauses: Vec<VcheckCovFuzzUnlowerableClause>,
    pub probes: Vec<CovFuzzProbeResult>,
}

#[derive(Clone, Debug)]
pub struct VcheckCovFuzzBranch {
    pub idx: u32,
    pub line: u32,
    /// e.g. `"if (then branch)"`.
    pub description: &'static str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExecOutcome {
    Tested,
    /// Rejected by `requires`, or an unspecified-`real` case.
    Skipped,
    Invalid,
}

/// Advisory result of a non-failing spec-strengthening probe.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CovFuzzProbeResult {
    /// Verifier-facing clause the observed invariant suggests adding.
    pub suggestion: &'static str,
    pub checks: u64,
    pub violations: u64,
}

#[derive(Clone, Debug, Default)]
pub struct CovFuzzRunStats {
    pub tested: u64,
    pub skipped: u64,
    pub invalid: u64,
    /// Also counted as tested; hit bits up to the panic stand.
    pub panicked: u64,
    pub corpus: usize,
    pub executions: u64,
    /// Never affect pass/fail by themselves.
    pub probes: Vec<CovFuzzProbeResult>,
}

fn env_u64(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .unwrap_or(default)
}

/// Executions per target; modest default keeps the report test fast.
pub fn budget_from_env() -> u64 {
    env_u64("VERUS_SPEC_CHECK_COV_FUZZ_BUDGET", 4096)
}

fn seed_from_env() -> u64 {
    // Fixed default so runs are deterministic.
    env_u64("VERUS_SPEC_CHECK_COV_FUZZ_SEED", 0x9E37_79B9_7F4A_7C15)
}

/// splitmix64: tiny, deterministic, plenty good for mutation scheduling.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Requires `n > 0`.
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// Feedback is monotone, so a recount after each execution detects novelty.
fn count_set(feedback: &[&[AtomicBool]]) -> usize {
    feedback
        .iter()
        .flat_map(|arr| arr.iter())
        .filter(|b| b.load(Ordering::Relaxed))
        .count()
}

fn mutate(buf: &mut Vec<u8>, rng: &mut Rng, donor: Option<&[u8]>) {
    const INTERESTING: [u8; 8] = [0x00, 0x01, 0x7F, 0x80, 0xFF, 0x10, 0x40, 0xFE];
    if buf.is_empty() {
        buf.push(rng.next() as u8);
        return;
    }
    match rng.below(8) {
        0 => {
            let i = rng.below(buf.len());
            buf[i] ^= 1 << rng.below(8);
        }
        1 => {
            let i = rng.below(buf.len());
            buf[i] = rng.next() as u8;
        }
        2 => {
            let i = rng.below(buf.len());
            let delta = (rng.below(8) as u8).wrapping_add(1);
            buf[i] = if rng.next() & 1 == 0 {
                buf[i].wrapping_add(delta)
            } else {
                buf[i].wrapping_sub(delta)
            };
        }
        3 => {
            let i = rng.below(buf.len());
            buf[i] = INTERESTING[rng.below(INTERESTING.len())];
        }
        4 => {
            let i = rng.below(buf.len() + 1);
            buf.insert(i, rng.next() as u8);
        }
        5 => {
            let i = rng.below(buf.len());
            buf.remove(i);
        }
        6 => {
            // Growing lets collection generators draw more elements.
            let start = rng.below(buf.len());
            let chunk: Vec<u8> = buf[start..].to_vec();
            buf.extend_from_slice(&chunk);
            buf.truncate(MAX_BUF_LEN);
        }
        _ => {
            if let Some(d) = donor.filter(|d| !d.is_empty()) {
                let cut = rng.below(buf.len());
                let dcut = rng.below(d.len());
                buf.truncate(cut);
                buf.extend_from_slice(&d[dcut..]);
                buf.truncate(MAX_BUF_LEN);
            } else {
                let extra = rng.below(8) + 1;
                for _ in 0..extra {
                    buf.push(rng.next() as u8);
                }
                buf.truncate(MAX_BUF_LEN);
            }
        }
    }
}

/// The bolero driver zero-fills past the end, so short genomes always decode.
const MAX_BUF_LEN: usize = 4096;

/// Must match `bolero_gen.rs` edge buckets (`sel % 30` signed, `sel % 24` unsigned).
const BOUNDARY_SELECTORS: [u8; 8] = [0, 2, 4, 6, 8, 10, 14, 16];

/// `(draw width, first sel, second sel)`; ahead of the broad sweep so low budgets keep them.
const FOCUSED_UNSIGNED_PAIR_SEEDS: [(usize, u8, u8); 6] = [
    (2, 0, 6), // u8:  (MIN, 1), checked_sub underflow
    (2, 2, 0), // u8:  (MAX, 0), zero rhs
    (2, 2, 8), // u8:  (MAX, MAX - 1), next-multiple overflow
    (3, 0, 6), // u16: (MIN, 1), checked_sub underflow
    (3, 2, 0), // u16: (MAX, 0), zero rhs
    (3, 2, 8), // u16: (MAX, MAX - 1), next-multiple overflow
];

/// Selector byte plus primitive width (8..128-bit); 64-bit first since random search misses those most.
const BOUNDARY_SPLITS: [usize; 5] = [9, 5, 3, 2, 17];

const BOUNDARY_FILL_LEN: usize = 40;

/// Selector-byte fills that pin parameters to edge pairs like `(i64::MIN, -1)` random mutation never coordinates.
/// Capped at half the budget so seeding never crowds out the search.
pub(crate) fn boundary_seed_genomes(budget: u64) -> Vec<Vec<u8>> {
    let mut seeds: Vec<Vec<u8>> = Vec::new();
    for (split, first, second) in FOCUSED_UNSIGNED_PAIR_SEEDS {
        let mut genome = vec![first; split];
        genome.resize(BOUNDARY_FILL_LEN.max(split), second);
        seeds.push(genome);
    }
    for k in BOUNDARY_SELECTORS {
        seeds.push(vec![k; BOUNDARY_FILL_LEN]);
    }
    for k in [0x7Fu8, 0x80, 0xFF] {
        seeds.push(vec![k; BOUNDARY_FILL_LEN]);
    }
    for split in BOUNDARY_SPLITS {
        for a in BOUNDARY_SELECTORS {
            for b in BOUNDARY_SELECTORS {
                if a == b {
                    continue; // identical to the constant fill above
                }
                let mut genome = vec![a; split];
                genome.resize(BOUNDARY_FILL_LEN.max(split), b);
                seeds.push(genome);
            }
        }
    }
    let cap = usize::try_from(budget / 2).unwrap_or(usize::MAX);
    seeds.truncate(cap);
    seeds
}

/// Panic hook is not suppressed: swapping the global hook would race concurrent tests.
pub fn coverage_guided_loop(
    feedback: &[&[AtomicBool]],
    exec: &mut dyn FnMut(&[u8]) -> ExecOutcome,
) -> CovFuzzRunStats {
    let budget = budget_from_env();
    let mut rng = Rng(seed_from_env());
    let mut stats = CovFuzzRunStats::default();
    let mut corpus: Vec<Vec<u8>> = Vec::new();
    let mut known_bits = count_set(feedback);

    // Unwind-safe: the closure only touches atomics and its own locals.
    let mut run_one = |bytes: &[u8], stats: &mut CovFuzzRunStats| -> ExecOutcome {
        stats.executions += 1;
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| exec(bytes)));
        match result {
            Ok(outcome) => outcome,
            Err(_) => {
                stats.panicked += 1;
                ExecOutcome::Tested
            }
        }
    };

    // Small seeds concentrate later mutations on few bytes.
    let mut seeds: Vec<Vec<u8>> = vec![Vec::new()];
    seeds.extend(boundary_seed_genomes(budget));
    for len in [4usize, 16, 64] {
        let mut b = Vec::with_capacity(len);
        for _ in 0..len {
            b.push(rng.next() as u8);
        }
        seeds.push(b);
    }
    for seed in seeds {
        if stats.executions >= budget {
            break;
        }
        let outcome = run_one(&seed, &mut stats);
        tally(outcome, &mut stats);
        let now = count_set(feedback);
        if now > known_bits {
            known_bits = now;
            corpus.push(seed);
        }
    }

    while stats.executions < budget {
        // Occasional fresh buffers keep exploring globally.
        let mut candidate: Vec<u8> = if corpus.is_empty() || rng.below(8) == 0 {
            let len = rng.below(32) + 1;
            let mut b = Vec::with_capacity(len);
            for _ in 0..len {
                b.push(rng.next() as u8);
            }
            b
        } else {
            corpus[rng.below(corpus.len())].clone()
        };
        if !corpus.is_empty() {
            let donor_idx = rng.below(corpus.len());
            let donor = corpus[donor_idx].clone();
            let n_mut = rng.below(4) + 1;
            for _ in 0..n_mut {
                mutate(&mut candidate, &mut rng, Some(&donor));
            }
        }

        let outcome = run_one(&candidate, &mut stats);
        tally(outcome, &mut stats);
        let now = count_set(feedback);
        if now > known_bits {
            known_bits = now;
            corpus.push(candidate);
        }
    }

    stats.corpus = corpus.len();
    stats
}

fn tally(outcome: ExecOutcome, stats: &mut CovFuzzRunStats) {
    match outcome {
        ExecOutcome::Tested => stats.tested += 1,
        ExecOutcome::Skipped => stats.skipped += 1,
        ExecOutcome::Invalid => stats.invalid += 1,
    }
}

/// `clauses` is this input's own engagement mask, not cumulative feedback.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordOutcome {
    Tested { clauses: ClauseMask },
    Skipped,
    Invalid,
}

pub fn covext_samples_per_clause_from_env() -> usize {
    let value = std::env::var("VERUS_SPEC_CHECK_COVEXT_SAMPLES_PER_CLAUSE")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .unwrap_or_else(|| env_u64("VERUS_SPEC_CHECK_COVEXT_SAMPLES", 256));
    usize::try_from(value).unwrap_or(usize::MAX)
}

/// Replay samples are quota'd per ensures clause, independent of feedback-based corpus admission.
pub fn covext_record_loop(
    feedback: &[&[AtomicBool]],
    clause_count: usize,
    exec: &mut dyn FnMut(&[u8]) -> RecordOutcome,
) -> CovExtRecording {
    let budget = budget_from_env();
    let per_clause_cap = covext_samples_per_clause_from_env();
    let mut rng = Rng(seed_from_env());
    let mut stats = CovFuzzRunStats::default();
    let mut corpus: Vec<Vec<u8>> = Vec::new();
    let mut samples: Vec<CovExtSample> = Vec::new();
    let mut saved_per_clause = vec![0usize; clause_count];
    let mut seen: BTreeSet<Vec<u8>> = BTreeSet::new();
    let mut known_bits = count_set(feedback);

    let mut run_one = |bytes: &[u8], stats: &mut CovFuzzRunStats| -> RecordOutcome {
        stats.executions += 1;
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| exec(bytes))) {
            Ok(outcome) => outcome,
            Err(_) => {
                stats.panicked += 1;
                RecordOutcome::Invalid
            }
        }
    };

    let mut retain = |genome: &[u8], outcome: RecordOutcome| {
        let RecordOutcome::Tested { clauses } = outcome else {
            return;
        };
        if clauses.is_empty() || seen.contains(genome) {
            return;
        }
        let serves_open_clause =
            (0..clause_count).any(|j| clauses.contains(j) && saved_per_clause[j] < per_clause_cap);
        if !serves_open_clause {
            return;
        }
        for (j, saved) in saved_per_clause.iter_mut().enumerate() {
            if clauses.contains(j) && *saved < per_clause_cap {
                *saved += 1;
            }
        }
        seen.insert(genome.to_vec());
        samples.push(CovExtSample {
            genome: genome.to_vec(),
            engaged_clauses: clauses,
        });
    };

    // Boundary seeds first so per-clause quotas keep edge values before ordinary inputs fill them.
    let mut seeds: Vec<Vec<u8>> = vec![Vec::new()];
    seeds.extend(boundary_seed_genomes(budget));
    for len in [4usize, 16, 64] {
        let mut b = Vec::with_capacity(len);
        for _ in 0..len {
            b.push(rng.next() as u8);
        }
        seeds.push(b);
    }
    for seed in seeds {
        if stats.executions >= budget {
            break;
        }
        let outcome = run_one(&seed, &mut stats);
        retain(&seed, outcome);
        let now = count_set(feedback);
        if now > known_bits {
            known_bits = now;
            corpus.push(seed);
        }
    }

    while stats.executions < budget {
        let mut candidate: Vec<u8> = if corpus.is_empty() || rng.below(8) == 0 {
            let len = rng.below(32) + 1;
            let mut b = Vec::with_capacity(len);
            for _ in 0..len {
                b.push(rng.next() as u8);
            }
            b
        } else {
            corpus[rng.below(corpus.len())].clone()
        };
        if !corpus.is_empty() {
            let donor_idx = rng.below(corpus.len());
            let donor = corpus[donor_idx].clone();
            let n_mut = rng.below(4) + 1;
            for _ in 0..n_mut {
                mutate(&mut candidate, &mut rng, Some(&donor));
            }
        }

        let outcome = run_one(&candidate, &mut stats);
        retain(&candidate, outcome);
        let now = count_set(feedback);
        if now > known_bits {
            known_bits = now;
            corpus.push(candidate);
        }
    }

    CovExtRecording {
        clause_count,
        samples,
        unlowerable_clauses: Vec::new(),
        probes: Vec::new(),
    }
}

pub(crate) fn covext_target_file_key(target_id: &str) -> String {
    // Two FNV-1a lanes: negligible collisions without a hashing dependency.
    fn lane(s: &str, mut hash: u64) -> u64 {
        for byte in s.bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01B3);
        }
        hash
    }
    format!(
        "{:016x}{:016x}",
        lane(target_id, 0xcbf2_9ce4_8422_2325),
        lane(target_id, 0x8422_2325_cbf2_9ce4)
    )
}

/// `const` so `option_env!` callers let MIR const-prop drop nonselected targets before codegen.
pub const fn covext_rescue_selector_enabled(list: &str, selector: &str) -> bool {
    let list = list.as_bytes();
    let selector = selector.as_bytes();
    let mut start = 0usize;
    while start <= list.len() {
        let mut end = start;
        while end < list.len() && list[end] != b',' {
            end += 1;
        }
        if end - start == selector.len() {
            let mut i = 0usize;
            let mut equal = true;
            while i < selector.len() {
                if list[start + i] != selector[i] {
                    equal = false;
                    break;
                }
                i += 1;
            }
            if equal {
                return true;
            }
        }
        if end == list.len() {
            break;
        }
        start = end + 1;
    }
    false
}

/// `Ok(None)` unless this target is selected; once selected, missing or malformed artifacts are errors.
pub fn covext_replay_genomes(target_id: &str) -> Result<Option<Vec<Vec<u8>>>, String> {
    let Some(selected) = std::env::var_os("VERUS_SPEC_CHECK_COVEXT_TARGET_ID") else {
        return Ok(None);
    };
    if selected != std::ffi::OsStr::new(target_id) {
        return Ok(None);
    }
    let dir = std::env::var_os("VERUS_SPEC_CHECK_COVEXT_GENOME_DIR")
        .ok_or_else(|| "selected replay has no genome directory".to_string())?;
    let path =
        std::path::Path::new(&dir).join(format!("{}.genomes", covext_target_file_key(target_id)));
    let bytes =
        std::fs::read(&path).map_err(|e| format!("read selected replay genomes {path:?}: {e}"))?;
    parse_genomes(&bytes)
        .map(Some)
        .map_err(|e| format!("parse selected replay genomes {path:?}: {e}"))
}

/// Needed because libtest also exits 0 when an exact filter matches zero tests.
pub fn covext_mark_replay_complete(target_id: &str) -> Result<(), String> {
    let selected = std::env::var("VERUS_SPEC_CHECK_COVEXT_TARGET_ID")
        .map_err(|_| "replay completion without selected target".to_string())?;
    if selected != target_id {
        return Err(format!(
            "replay target mismatch: selected `{selected}`, executed `{target_id}`"
        ));
    }
    let marker = std::env::var_os("VERUS_SPEC_CHECK_COVEXT_COMPLETION_FILE")
        .ok_or_else(|| "selected replay has no completion marker path".to_string())?;
    std::fs::write(&marker, target_id.as_bytes())
        .map_err(|e| format!("write replay completion marker {marker:?}: {e}"))
}

/// Serialize genomes: `u32 LE count`, then per genome `u32 LE len` + bytes.
pub(crate) fn encode_genomes(genomes: &[Vec<u8>]) -> Result<Vec<u8>, String> {
    let count = u32::try_from(genomes.len())
        .map_err(|_| "too many replay genomes to serialize".to_string())?;
    let mut out = Vec::new();
    out.extend_from_slice(&count.to_le_bytes());
    for genome in genomes {
        let len = u32::try_from(genome.len())
            .map_err(|_| "replay genome is too large to serialize".to_string())?;
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(genome);
    }
    Ok(out)
}

fn parse_genomes(bytes: &[u8]) -> Result<Vec<Vec<u8>>, String> {
    const MAX_GENOMES: usize = 1_000_000;
    let mut at = 0usize;
    let take = |at: &mut usize, n: usize| -> Result<&[u8], String> {
        let end = at
            .checked_add(n)
            .ok_or_else(|| "replay genome length overflow".to_string())?;
        let slice = bytes
            .get(*at..end)
            .ok_or_else(|| "truncated replay genome data".to_string())?;
        *at = end;
        Ok(slice)
    };
    let count = u32::from_le_bytes(
        take(&mut at, 4)?
            .try_into()
            .map_err(|_| "invalid replay genome count".to_string())?,
    ) as usize;
    if count > MAX_GENOMES {
        return Err(format!("replay genome count {count} exceeds safety limit"));
    }
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let len = u32::from_le_bytes(
            take(&mut at, 4)?
                .try_into()
                .map_err(|_| "invalid replay genome length".to_string())?,
        ) as usize;
        if len > MAX_BUF_LEN {
            return Err(format!("replay genome length {len} exceeds {MAX_BUF_LEN}"));
        }
        out.push(take(&mut at, len)?.to_vec());
    }
    if at != bytes.len() {
        return Err("trailing bytes after replay genomes".to_string());
    }
    Ok(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContractExec {
    Tested,
    Skipped,
    Invalid,
    /// Stringified text of the `ensures` clause that evaluated false.
    Failed(&'static str),
}

#[derive(Debug)]
pub enum ContractVerdict {
    Passed(CovFuzzRunStats),
    /// `genome` is shrunk; `failure` is the clause text or panic message.
    Failed {
        genome: Vec<u8>,
        failure: String,
        stats: CovFuzzRunStats,
    },
}

/// Executions per `mode = "fuzz"` harness; lower default under Miri, which is far slower.
pub fn fuzz_budget_from_env() -> u64 {
    let default = if cfg!(miri) { 64 } else { 4096 };
    env_u64("VERUS_SPEC_CHECK_FUZZ_BUDGET", default)
}

fn fuzz_seed_from_env() -> u64 {
    env_u64("VERUS_SPEC_CHECK_FUZZ_SEED", 0x9E37_79B9_7F4A_7C15)
}

/// Separate from the search budget so a failure found on the last execution still shrinks.
const SHRINK_BUDGET: u64 = 768;

fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "<non-string panic payload>".to_string()
    }
}

/// `mode = "fuzz"` engine: like [`coverage_guided_loop`], but a failure or panic stops and shrinks.
pub fn guided_contract_loop(
    feedback: &[&[AtomicBool]],
    exec: &mut dyn FnMut(&[u8]) -> ContractExec,
) -> ContractVerdict {
    let budget = fuzz_budget_from_env();
    let mut rng = Rng(fuzz_seed_from_env());
    let mut stats = CovFuzzRunStats::default();
    let mut corpus: Vec<Vec<u8>> = Vec::new();
    let mut known_bits = count_set(feedback);

    let mut run_one = |bytes: &[u8], stats: &mut CovFuzzRunStats| -> ContractExec {
        stats.executions += 1;
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| exec(bytes))) {
            Ok(outcome) => outcome,
            Err(payload) => {
                stats.panicked += 1;
                // Panic text is recovered by the final re-run after shrinking.
                let _ = payload;
                ContractExec::Failed("<panicked>")
            }
        }
    };

    fn digest(outcome: ContractExec, stats: &mut CovFuzzRunStats) -> Option<&'static str> {
        match outcome {
            ContractExec::Tested => {
                stats.tested += 1;
                None
            }
            ContractExec::Skipped => {
                stats.skipped += 1;
                None
            }
            ContractExec::Invalid => {
                stats.invalid += 1;
                None
            }
            ContractExec::Failed(clause) => {
                stats.tested += 1;
                Some(clause)
            }
        }
    }

    let mut failure: Option<(Vec<u8>, &'static str)> = None;

    let mut seeds: Vec<Vec<u8>> = vec![Vec::new()];
    for len in [4usize, 16, 64] {
        let mut b = Vec::with_capacity(len);
        for _ in 0..len {
            b.push(rng.next() as u8);
        }
        seeds.push(b);
    }
    'search: {
        for seed in seeds {
            if stats.executions >= budget {
                break 'search;
            }
            let outcome = run_one(&seed, &mut stats);
            if let Some(clause) = digest(outcome, &mut stats) {
                failure = Some((seed, clause));
                break 'search;
            }
            let now = count_set(feedback);
            if now > known_bits {
                known_bits = now;
                corpus.push(seed);
            }
        }

        while stats.executions < budget {
            let mut candidate: Vec<u8> = if corpus.is_empty() || rng.below(8) == 0 {
                let len = rng.below(32) + 1;
                let mut b = Vec::with_capacity(len);
                for _ in 0..len {
                    b.push(rng.next() as u8);
                }
                b
            } else {
                corpus[rng.below(corpus.len())].clone()
            };
            if !corpus.is_empty() {
                let donor_idx = rng.below(corpus.len());
                let donor = corpus[donor_idx].clone();
                let n_mut = rng.below(4) + 1;
                for _ in 0..n_mut {
                    mutate(&mut candidate, &mut rng, Some(&donor));
                }
            }

            let outcome = run_one(&candidate, &mut stats);
            if let Some(clause) = digest(outcome, &mut stats) {
                failure = Some((candidate, clause));
                break 'search;
            }
            let now = count_set(feedback);
            if now > known_bits {
                known_bits = now;
                corpus.push(candidate);
            }
        }
    }

    stats.corpus = corpus.len();

    let Some((genome, _clause)) = failure else {
        return ContractVerdict::Passed(stats);
    };

    // Re-run: the shrunk input may fail a different clause, and panic text needs a live run.
    let genome = shrink_genome(genome, exec, &mut stats);
    stats.executions += 1;
    let failure_text =
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| exec(&genome))) {
            Ok(ContractExec::Failed(clause)) => clause.to_string(),
            Ok(_) => {
                // Unexpected, but never mask the original find.
                "ensures clause failed (unstable reproduction — rerun with \
                 VERUS_SPEC_CHECK_FUZZ_SEED to investigate)"
                    .to_string()
            }
            Err(payload) => format!("body panicked: {}", panic_message(payload.as_ref())),
        };
    ContractVerdict::Failed {
        genome,
        failure: failure_text,
        stats,
    }
}

/// Any failure counts (clause may drift); zero-fill decoding makes truncation and zeroing minimize values.
fn shrink_genome(
    mut genome: Vec<u8>,
    exec: &mut dyn FnMut(&[u8]) -> ContractExec,
    stats: &mut CovFuzzRunStats,
) -> Vec<u8> {
    let mut spent: u64 = 0;
    let mut still_fails = |bytes: &[u8], spent: &mut u64, stats: &mut CovFuzzRunStats| -> bool {
        *spent += 1;
        stats.executions += 1;
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| exec(bytes))) {
            Ok(outcome) => matches!(outcome, ContractExec::Failed(_)),
            Err(_) => {
                stats.panicked += 1;
                true
            }
        }
    };

    loop {
        let before = genome.clone();

        // Binary search assumes monotone failure in length; not guaranteed, fine in practice.
        let mut lo = 0usize; // longest known-passing length (as prefix)
        let mut hi = genome.len(); // known-failing length
        while lo < hi && spent < SHRINK_BUDGET {
            let mid = lo + (hi - lo) / 2;
            if still_fails(&genome[..mid], &mut spent, stats) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        genome.truncate(hi);

        let mut chunk = (genome.len() / 2).max(1);
        while chunk >= 1 && spent < SHRINK_BUDGET {
            let mut start = 0usize;
            while start < genome.len() && spent < SHRINK_BUDGET {
                let end = (start + chunk).min(genome.len());
                let mut candidate = Vec::with_capacity(genome.len() - (end - start));
                candidate.extend_from_slice(&genome[..start]);
                candidate.extend_from_slice(&genome[end..]);
                if still_fails(&candidate, &mut spent, stats) {
                    genome = candidate;
                    // Same start now names the next chunk; don't advance.
                } else {
                    start += chunk;
                }
            }
            if chunk == 1 {
                break;
            }
            chunk /= 2;
        }

        for i in 0..genome.len() {
            if genome[i] == 0 || spent >= SHRINK_BUDGET {
                continue;
            }
            let saved = genome[i];
            genome[i] = 0;
            if !still_fails(&genome, &mut spent, stats) {
                genome[i] = saved;
            }
        }

        // Halving helps when zero flips the branch away from the failure.
        for i in 0..genome.len() {
            while genome[i] > 0 && spent < SHRINK_BUDGET {
                let saved = genome[i];
                genome[i] /= 2;
                if !still_fails(&genome, &mut spent, stats) {
                    genome[i] = saved;
                    break;
                }
            }
        }

        if genome == before || spent >= SHRINK_BUDGET {
            return genome;
        }
    }
}

#[derive(Debug)]
struct TargetResult {
    /// Generator-adequacy signal, regardless of engagement.
    reached: u32,
    /// Reached with an engaged ensures clause; the gated statistic.
    covered: u32,
    total: u32,
    unreached: Vec<&'static VcheckCovFuzzBranch>,
    indeterminate: Vec<&'static VcheckCovFuzzBranch>,
    /// Reached only by inputs no ensures clause speaks about (spec gap).
    unspecified: Vec<&'static VcheckCovFuzzBranch>,
    stats: CovFuzzRunStats,
}

impl TargetResult {
    fn covered_pct(&self) -> u32 {
        if self.total == 0 {
            return 100;
        }
        (self.covered * 100) / self.total
    }
}

/// Panics on threshold violations; `VERUS_SPEC_CHECK_COV_CAMPAIGN=1` defers to [`run_cov_fuzz_campaign`].
pub fn run_cov_fuzz_report(crate_dir: &str, targets: &[VcheckCovFuzzTarget]) {
    if campaign_requested() {
        run_cov_fuzz_campaign();
        return;
    }
    let refs: Vec<&VcheckCovFuzzTarget> = targets.iter().collect();
    run_cov_fuzz_report_refs(crate_dir, &refs);
}

fn campaign_requested() -> bool {
    match std::env::var("VERUS_SPEC_CHECK_COV_CAMPAIGN") {
        Ok(v) => !v.is_empty() && v != "0",
        Err(_) => false,
    }
}

/// Audits every registered target once per process; the first caller runs it, later callers no-op.
pub fn run_cov_fuzz_campaign() {
    // Not `Once`: a panic would poison it and fail every other report test.
    static CLAIMED: AtomicBool = AtomicBool::new(false);
    if CLAIMED.swap(true, Ordering::SeqCst) {
        return;
    }
    let mut by_crate: BTreeMap<&'static str, Vec<&'static VcheckCovFuzzTarget>> = BTreeMap::new();
    for entry in VCHECK_COV_FUZZ_REGISTRY {
        for target in entry.targets {
            by_crate.entry(entry.crate_dir).or_default().push(target);
        }
    }
    assert!(
        !by_crate.is_empty(),
        "VERUS_SPEC_CHECK_COV_CAMPAIGN is set but no #[vcheck_cov_fuzz] targets are \
         registered in this binary"
    );
    for (crate_dir, targets) in &by_crate {
        run_cov_fuzz_report_refs(crate_dir, targets);
    }
}

/// Whole-binary needle set so every module shares one cached MIR manifest pass.
pub(crate) fn registry_external_target_paths() -> Vec<&'static str> {
    let mut out = Vec::new();
    for entry in VCHECK_COV_FUZZ_REGISTRY {
        for target in entry.targets {
            if target.skip {
                continue;
            }
            if let Some(ext) = &target.external {
                out.push(ext.target_path);
            }
        }
    }
    out
}

fn run_cov_fuzz_report_refs(crate_dir: &str, targets: &[&VcheckCovFuzzTarget]) {
    if targets.is_empty() {
        return;
    }
    let mut target_ids = BTreeSet::new();
    for target in targets {
        assert!(
            target_ids.insert(target.target_id),
            "duplicate vcheck_cov_fuzz target_id `{}`",
            target.target_id
        );
    }
    let mut results: BTreeMap<&'static str, TargetResult> = BTreeMap::new();
    let mut skipped_targets: Vec<&'static str> = Vec::new();
    for target in targets {
        if target.skip {
            skipped_targets.push(target.fn_name);
            continue;
        }
        // External targets are measured below by the side profile.
        if target.external.is_some() {
            continue;
        }
        let stats = (target.run)();
        let mut reached = 0u32;
        let mut covered = 0u32;
        let mut unreached: Vec<&'static VcheckCovFuzzBranch> = Vec::new();
        let mut indeterminate: Vec<&'static VcheckCovFuzzBranch> = Vec::new();
        let mut unspecified: Vec<&'static VcheckCovFuzzBranch> = Vec::new();
        for branch in target.branches {
            let hit = target
                .hits
                .get(branch.idx as usize)
                .map(|b| b.load(Ordering::Relaxed))
                .unwrap_or(false);
            let cov = target
                .covered
                .get(branch.idx as usize)
                .map(|b| b.load(Ordering::Relaxed))
                .unwrap_or(false);
            let indet = target
                .indeterminate
                .get(branch.idx as usize)
                .map(|b| b.load(Ordering::Relaxed))
                .unwrap_or(false);
            if cov {
                covered += 1;
            }
            if hit {
                reached += 1;
                if !cov && indet {
                    indeterminate.push(branch);
                } else if !cov {
                    unspecified.push(branch);
                }
            } else {
                unreached.push(branch);
            }
        }
        results.insert(
            target.target_id,
            TargetResult {
                reached,
                covered,
                total: target.branches.len() as u32,
                unreached,
                indeterminate,
                unspecified,
                stats,
            },
        );
    }

    // Never panics; failures come back as per-target explanations.
    let ext_inputs: Vec<(&'static str, &VcheckCovFuzzExternal)> = targets
        .iter()
        .filter(|t| !t.skip)
        .filter_map(|t| t.external.as_ref().map(|e| (t.target_id, e)))
        .collect();
    let ext_results = if ext_inputs.is_empty() {
        BTreeMap::new()
    } else {
        crate::cov_fuzz_ext::measure_external_targets(crate_dir, &ext_inputs)
    };

    let report = format_report(targets, &results, &skipped_targets, &ext_results);
    print_to_terminal(&report);

    // With multiple crate roots in one campaign, the last group wins.
    if let Some(path) = std::env::var_os("VERUS_SPEC_CHECK_COV_JSON") {
        let value = json_dump(crate_dir, targets, &results, &ext_results);
        if let Err(error) = std::fs::write(&path, value.to_string()) {
            eprintln!("verus_spec_check cov_fuzz: could not write VERUS_SPEC_CHECK_COV_JSON: {error}");
        }
    }

    let mut violations: Vec<String> = Vec::new();
    for target in targets {
        if target.skip {
            continue;
        }
        let Some(thr) = target.threshold else {
            continue;
        };
        if !target.unlowerable_ensures.is_empty() {
            let clauses = target
                .unlowerable_ensures
                .iter()
                .map(|entry| format!("ensures[{}] ({})", entry.clause, entry.reason))
                .collect::<Vec<_>>()
                .join(", ");
            violations.push(format!(
                "  {}: threshold {thr}% cannot be evaluated because spec engagement is indeterminate for {clauses}",
                target.fn_name
            ));
            continue;
        }
        if target.branch_cap_hit {
            violations.push(format!(
                "  {}: threshold {thr}% cannot be evaluated because branch instrumentation hit its cap",
                target.fn_name
            ));
            continue;
        }
        // A threshold on an unmeasured external target must fail, never pass vacuously.
        if let Some(ext) = &target.external {
            match ext_results.get(target.target_id) {
                Some(crate::cov_fuzz_ext::ExtResult::Measured(m)) => {
                    match m.branch_pct() {
                        Some(pct) if (pct as u8) < thr => violations.push(format!(
                            "  {}: external branch coverage {pct}% < threshold {thr}% (target `{}`)",
                            target.fn_name, ext.target_path
                        )),
                        Some(_) => {}
                        None => violations.push(format!(
                            "  {}: threshold {thr}% requires true LLVM branch-arm evidence for `{}`, but only a reachability proxy was available",
                            target.fn_name, ext.target_path
                        )),
                    }
                }
                Some(crate::cov_fuzz_ext::ExtResult::Branchless { def_path, .. }) => {
                    violations.push(format!(
                        "  {}: threshold {thr}% requires branch-arm evidence, but \
                         `{}` is branchless per the MIR manifest (`{def_path}`)",
                        target.fn_name, ext.target_path
                    ));
                }
                Some(crate::cov_fuzz_ext::ExtResult::Unavailable(why)) => {
                    violations.push(format!(
                        "  {}: threshold {thr}% set, but external target `{}` was \
                         not measured: {why}",
                        target.fn_name, ext.target_path
                    ));
                }
                None => {
                    violations.push(format!(
                        "  {}: threshold {thr}% set, but external target `{}` was \
                         not measured (orchestration did not run)",
                        target.fn_name, ext.target_path
                    ));
                }
            }
            continue;
        }
        if let Some(tr) = results.get(target.target_id) {
            if tr.total == 0 {
                violations.push(format!(
                    "  {}: threshold {thr}% requires branch-arm evidence, but the body has no instrumented branch sites",
                    target.fn_name
                ));
                continue;
            }
            let pct = tr.covered_pct();
            if (pct as u8) < thr {
                violations.push(format!(
                    "  {}: spec covers {pct}% of implementation branch arms \
                     < threshold {thr}% ({}/{} arms have an engaged ensures \
                     clause; {} reached)",
                    target.fn_name, tr.covered, tr.total, tr.reached
                ));
            }
        }
    }

    // Strict audit: green must never mean "measurement did not happen".
    if strict_audit_requested() {
        for target in targets {
            if target.skip {
                continue;
            }
            // Measured externals report unlowerable clauses via `measurement.clauses` instead.
            if !matches!(
                ext_results.get(target.target_id),
                Some(crate::cov_fuzz_ext::ExtResult::Measured(_))
            ) {
                for entry in target.unlowerable_ensures {
                    violations.push(format!(
                        "  {}: strict audit cannot determine engagement for ensures[{}]: {}",
                        target.fn_name, entry.clause, entry.reason
                    ));
                }
            }
            let Some(ext) = &target.external else {
                continue;
            };
            match ext_results.get(target.target_id) {
                Some(crate::cov_fuzz_ext::ExtResult::Measured(measurement)) => {
                    for clause in &measurement.clauses {
                        match clause {
                            crate::cov_fuzz_ext::ExtClauseResult::Measured { .. } => {}
                            crate::cov_fuzz_ext::ExtClauseResult::NoSamples { clause } => {
                                violations.push(format!(
                                    "  {}: strict audit found no sampled engagement for ensures[{clause}] of `{}`",
                                    target.fn_name, ext.target_path
                                ));
                            }
                            crate::cov_fuzz_ext::ExtClauseResult::Unlowerable {
                                clause,
                                reason,
                            } => violations.push(format!(
                                "  {}: strict audit cannot determine engagement for ensures[{clause}] of `{}`: {reason}",
                                target.fn_name, ext.target_path
                            )),
                            crate::cov_fuzz_ext::ExtClauseResult::Unavailable {
                                clause, reason, ..
                            } => violations.push(format!(
                                "  {}: strict audit could not measure ensures[{clause}] of `{}`: {reason}",
                                target.fn_name, ext.target_path
                            )),
                        }
                    }
                }
                // Branchless passes strict mode: answered by the MIR manifest, not unmeasured.
                Some(crate::cov_fuzz_ext::ExtResult::Branchless { .. }) => {}
                Some(crate::cov_fuzz_ext::ExtResult::Unavailable(why)) => {
                    violations.push(format!(
                        "  {}: strict audit requires a measurement for `{}`, but it \
                         was unavailable: {}",
                        target.fn_name, ext.target_path, why
                    ));
                }
                None => {
                    violations.push(format!(
                        "  {}: strict audit requires a measurement for `{}`, but \
                         orchestration produced no result",
                        target.fn_name, ext.target_path
                    ));
                }
            }
        }
    }

    if !violations.is_empty() {
        panic!(
            "verus_spec_check cov_fuzz threshold(s) violated:\n{}",
            violations.join("\n")
        );
    }
}

/// `/dev/tty` bypasses cargo's capture; quiet mode or no tty uses stderr.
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
    eprint!("{}", s);
}

pub(crate) fn quiet_requested() -> bool {
    match std::env::var("VERUS_SPEC_CHECK_COV_FUZZ_QUIET") {
        Ok(v) => !v.is_empty() && v != "0",
        Err(_) => false,
    }
}

/// Requires every non-skipped external target to produce a real measurement.
fn strict_audit_requested() -> bool {
    match std::env::var("VERUS_SPEC_CHECK_COV_FUZZ_STRICT") {
        Ok(v) => !v.is_empty() && v != "0",
        Err(_) => false,
    }
}

/// Consumed by CI trending: keep fields stable and flat.
fn json_dump(
    crate_dir: &str,
    targets: &[&VcheckCovFuzzTarget],
    results: &BTreeMap<&'static str, TargetResult>,
    ext_results: &BTreeMap<&'static str, crate::cov_fuzz_ext::ExtResult>,
) -> serde_json::Value {
    let rows: Vec<serde_json::Value> = targets
        .iter()
        .map(|target| {
            let mut row = serde_json::json!({
                "target_id": target.target_id,
                "fn_name": target.fn_name,
            });
            let obj = row.as_object_mut().expect("object literal");
            if !target.unlowerable_ensures.is_empty() {
                obj.insert(
                    "unlowerable_ensures".into(),
                    serde_json::Value::Array(
                        target
                            .unlowerable_ensures
                            .iter()
                            .map(|entry| {
                                serde_json::json!({
                                    "clause": entry.clause,
                                    "reason": entry.reason,
                                })
                            })
                            .collect(),
                    ),
                );
            }
            if target.skip {
                obj.insert("disposition".into(), "skipped".into());
                return row;
            }
            let Some(ext) = &target.external else {
                obj.insert("disposition".into(), "local".into());
                if let Some(tr) = results.get(target.target_id) {
                    obj.insert("arms_covered".into(), tr.covered.into());
                    obj.insert("arms_reached".into(), tr.reached.into());
                    obj.insert("arms_indeterminate".into(), tr.indeterminate.len().into());
                    obj.insert("arms_total".into(), tr.total.into());
                    obj.insert(
                        "strengthening_probes".into(),
                        serde_json::Value::Array(
                            tr.stats
                                .probes
                                .iter()
                                .map(|probe| {
                                    serde_json::json!({
                                        "suggestion": probe.suggestion,
                                        "checks": probe.checks,
                                        "violations": probe.violations,
                                    })
                                })
                                .collect(),
                        ),
                    );
                }
                return row;
            };
            obj.insert("target_path".into(), ext.target_path.into());
            match ext_results.get(target.target_id) {
                Some(crate::cov_fuzz_ext::ExtResult::Measured(m)) => {
                    obj.insert("disposition".into(), "measured".into());
                    obj.insert("evidence".into(), format!("{:?}", m.evidence).into());
                    obj.insert("backend".into(), format!("{:?}", m.backend).into());
                    if let Some(reason) = &m.line_only_reason {
                        obj.insert("line_only_reason".into(), reason.as_str().into());
                    }
                    obj.insert(
                        "hit".into(),
                        m.branch_pct()
                            .map(|_| m.branches_hit)
                            .unwrap_or(m.regions_hit)
                            .into(),
                    );
                    obj.insert(
                        "total".into(),
                        m.branch_pct()
                            .map(|_| m.branches_total)
                            .unwrap_or(m.regions_total)
                            .into(),
                    );
                    obj.insert("regions_hit".into(), m.regions_hit.into());
                    obj.insert("regions_total".into(), m.regions_total.into());
                    if let Some(arms) = m.mir_arms {
                        obj.insert("mir_arms".into(), arms.into());
                    }
                    if let Some(note) = &m.arm_witness_note {
                        obj.insert("arm_witness_note".into(), note.as_str().into());
                    }
                    obj.insert(
                        "strengthening_probes".into(),
                        serde_json::Value::Array(
                            m.probes
                                .iter()
                                .map(|probe| {
                                    serde_json::json!({
                                        "suggestion": probe.suggestion,
                                        "checks": probe.checks,
                                        "violations": probe.violations,
                                    })
                                })
                                .collect(),
                        ),
                    );
                }
                Some(crate::cov_fuzz_ext::ExtResult::Branchless { def_path, probes }) => {
                    obj.insert("disposition".into(), "branchless".into());
                    obj.insert("def_path".into(), def_path.as_str().into());
                    obj.insert(
                        "strengthening_probes".into(),
                        serde_json::Value::Array(
                            probes
                                .iter()
                                .map(|probe| {
                                    serde_json::json!({
                                        "suggestion": probe.suggestion,
                                        "checks": probe.checks,
                                        "violations": probe.violations,
                                    })
                                })
                                .collect(),
                        ),
                    );
                }
                Some(crate::cov_fuzz_ext::ExtResult::Unavailable(reason)) => {
                    obj.insert("disposition".into(), "unavailable".into());
                    obj.insert("reason".into(), reason.as_str().into());
                }
                None => {
                    obj.insert("disposition".into(), "unavailable".into());
                    obj.insert("reason".into(), "orchestration did not run".into());
                }
            }
            row
        })
        .collect();
    serde_json::json!({
        "crate_dir": crate_dir,
        "targets": rows,
    })
}

fn format_report(
    targets: &[&VcheckCovFuzzTarget],
    results: &BTreeMap<&'static str, TargetResult>,
    skipped: &[&'static str],
    ext_results: &BTreeMap<&'static str, crate::cov_fuzz_ext::ExtResult>,
) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();

    let _ = writeln!(out);
    let _ = writeln!(out, "branch coverage report (cov_fuzz)");
    let _ = writeln!(out, "─────────────────────────────────");

    let max_name = targets
        .iter()
        .map(|t| t.fn_name.len())
        .max()
        .unwrap_or(0)
        .max(20);

    let mut branch_covered: u32 = 0;
    let mut branch_total: u32 = 0;
    let mut region_only_covered: u32 = 0;
    let mut region_only_total: u32 = 0;
    let mut external_unavailable: u32 = 0;
    let mut external_measured: u32 = 0;
    let mut external_branchless: u32 = 0;
    for target in targets {
        if target.skip {
            let _ = writeln!(out, "{:<width$}  skipped", target.fn_name, width = max_name);
            continue;
        }
        // Measured externals render these from per-clause results below instead.
        if !matches!(
            ext_results.get(target.target_id),
            Some(crate::cov_fuzz_ext::ExtResult::Measured(_))
        ) {
            for entry in target.unlowerable_ensures {
                let _ = writeln!(
                    out,
                    "  {} ensures[{}]: engagement indeterminate ({})",
                    target.fn_name, entry.clause, entry.reason
                );
            }
        }
        if let Some(ext) = &target.external {
            // Replayed inputs are spec-engaged genomes, so this responds to ensures ablation.
            match ext_results.get(target.target_id) {
                Some(crate::cov_fuzz_ext::ExtResult::Measured(m)) => {
                    external_measured += 1;
                    let threshold_note = match target.threshold {
                        Some(t) => format!("  (branch threshold {}%)", t),
                        None => String::new(),
                    };
                    let pct = m
                        .observed_pct()
                        .map(|value| format!("{value}%"))
                        .unwrap_or_else(|| "N/A".to_string());
                    match m.evidence {
                        crate::cov_fuzz_ext::ExtEvidenceKind::MirArmsWitnessed => {
                            let _ = writeln!(
                                out,
                                "{:<width$}  external `{}`: {}/{} MIR branch arms witnessed via coverage counters ({}){}",
                                target.fn_name,
                                ext.target_path,
                                m.branches_hit,
                                m.branches_total,
                                pct,
                                threshold_note,
                                width = max_name
                            );
                        }
                        crate::cov_fuzz_ext::ExtEvidenceKind::BranchArms => {
                            let _ = writeln!(
                                out,
                                "{:<width$}  external `{}`: {}/{} true LLVM branch arms ({}){}",
                                target.fn_name,
                                ext.target_path,
                                m.branches_hit,
                                m.branches_total,
                                pct,
                                threshold_note,
                                width = max_name
                            );
                        }
                        crate::cov_fuzz_ext::ExtEvidenceKind::RegionsProxy => {
                            let _ = writeln!(
                                out,
                                "{:<width$}  external `{}`: {}/{} code regions ({}; REGION REACHABILITY PROXY){}",
                                target.fn_name,
                                ext.target_path,
                                m.regions_hit,
                                m.regions_total,
                                pct,
                                threshold_note,
                                width = max_name
                            );
                        }
                        crate::cov_fuzz_ext::ExtEvidenceKind::LinesProxy => {
                            let _ = writeln!(
                                out,
                                "{:<width$}  external `{}`: {}/{} source lines ({}; LINE REACHABILITY PROXY){}",
                                target.fn_name,
                                ext.target_path,
                                m.regions_hit,
                                m.regions_total,
                                pct,
                                threshold_note,
                                width = max_name
                            );
                        }
                    }
                    let _ = writeln!(
                        out,
                        "  [isolated side profile: {}; {:?} backend; {} matched instantiation(s)]",
                        m.tier, m.backend, m.instantiations
                    );
                    if let Some(reason) = &m.line_only_reason {
                        let _ = writeln!(out, "  [line-only reason: {reason}]");
                    } else if let Some(note) = &m.arm_witness_note {
                        let _ = writeln!(out, "  [{note}]");
                    }
                    // Show the MIR arm count so a proxy percentage is read against it.
                    if m.evidence != crate::cov_fuzz_ext::ExtEvidenceKind::MirArmsWitnessed {
                        if let Some(arms) = m.mir_arms {
                            let _ =
                                writeln!(out, "  [MIR manifest denominator: {arms} branch arm(s)]");
                        }
                    }
                    if m.observed_pct() == Some(100) {
                        let _ = writeln!(
                            out,
                            "  [100% means every observed site was reached by sampled engaged inputs; it does not prove specification strength or correctness]"
                        );
                    }
                    for clause in &m.clauses {
                        match clause {
                            crate::cov_fuzz_ext::ExtClauseResult::Measured {
                                clause,
                                samples,
                                measurement,
                            } => {
                                let clause_pct = measurement
                                    .observed_pct()
                                    .map(|value| format!("{value}%"))
                                    .unwrap_or_else(|| "N/A".to_string());
                                let _ = writeln!(
                                    out,
                                    "  ensures[{clause}]: {clause_pct} from {samples} isolated sample(s) [{:?}]",
                                    measurement.evidence
                                );
                            }
                            crate::cov_fuzz_ext::ExtClauseResult::NoSamples { clause } => {
                                let _ = writeln!(out, "  ensures[{clause}]: no sampled engagement");
                            }
                            crate::cov_fuzz_ext::ExtClauseResult::Unlowerable {
                                clause,
                                reason,
                            } => {
                                let _ = writeln!(
                                    out,
                                    "  ensures[{clause}]: engagement indeterminate ({reason})"
                                );
                            }
                            crate::cov_fuzz_ext::ExtClauseResult::Unavailable {
                                clause,
                                samples,
                                reason,
                            } => {
                                let _ = writeln!(
                                    out,
                                    "  ensures[{clause}]: unavailable after {samples} sample(s): {reason}"
                                );
                            }
                        }
                    }
                    for probe in &m.probes {
                        if probe.checks == 0 {
                            continue;
                        }
                        if probe.violations == 0 {
                            let _ = writeln!(
                                out,
                                "  strengthening candidate (held {}/{}; not syntactically claimed): {}",
                                probe.checks, probe.checks, probe.suggestion
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "  strengthening probe rejected ({}/{} violations): {}",
                                probe.violations, probe.checks, probe.suggestion
                            );
                        }
                    }
                    if !m.unreached.is_empty() {
                        let _ = writeln!(out, "  unreached:");
                        for (file, line) in &m.unreached {
                            let _ = writeln!(out, "    {}:{}", file, line);
                        }
                    }
                }
                Some(crate::cov_fuzz_ext::ExtResult::Branchless { def_path, probes }) => {
                    external_branchless += 1;
                    let _ = writeln!(
                        out,
                        "{:<width$}  external `{}`: BRANCHLESS — 0 MIR branch arms, \
                         nothing to measure (N/A)",
                        target.fn_name,
                        ext.target_path,
                        width = max_name
                    );
                    let _ = writeln!(out, "  [MIR manifest def-path: `{def_path}`]");
                    for probe in probes {
                        if probe.checks == 0 {
                            continue;
                        }
                        if probe.violations == 0 {
                            let _ = writeln!(
                                out,
                                "  strengthening candidate (held {}/{}; not syntactically claimed): {}",
                                probe.checks, probe.checks, probe.suggestion
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "  strengthening probe rejected ({}/{} violations): {}",
                                probe.violations, probe.checks, probe.suggestion
                            );
                        }
                    }
                }
                Some(crate::cov_fuzz_ext::ExtResult::Unavailable(why)) => {
                    external_unavailable += 1;
                    let _ = writeln!(
                        out,
                        "{:<width$}  external target `{}` — not measured: {}",
                        target.fn_name,
                        ext.target_path,
                        why,
                        width = max_name
                    );
                }
                None => {
                    external_unavailable += 1;
                    let _ = writeln!(
                        out,
                        "{:<width$}  external target `{}` — not measured \
                         (orchestration did not run)",
                        target.fn_name,
                        ext.target_path,
                        width = max_name
                    );
                }
            }
            continue;
        }
        let Some(tr) = results.get(target.target_id) else {
            continue;
        };
        if target.branch_cap_hit {
            let _ = writeln!(
                out,
                "{:<width$}  PARTIAL: branch instrumentation cap reached; reported denominator is truncated",
                target.fn_name,
                width = max_name
            );
        }
        if tr.total == 0 {
            let _ = writeln!(
                out,
                "{:<width$}  (no branch sites — body is straight-line)",
                target.fn_name,
                width = max_name
            );
            for probe in &tr.stats.probes {
                if probe.checks == 0 {
                    continue;
                }
                if probe.violations == 0 {
                    let _ = writeln!(
                        out,
                        "  strengthening candidate (held {}/{}; not syntactically claimed): {}",
                        probe.checks, probe.checks, probe.suggestion
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "  strengthening probe rejected ({}/{} violations): {}",
                        probe.violations, probe.checks, probe.suggestion
                    );
                }
            }
            continue;
        }
        let threshold_note = match target.threshold {
            Some(t) => format!("  (threshold {}%)", t),
            None => String::new(),
        };
        let _ = writeln!(
            out,
            "{:<width$}  spec covers {}/{} implementation branch arms  ({}%){}  \
             [inputs reach {}/{}]",
            target.fn_name,
            tr.covered,
            tr.total,
            tr.covered_pct(),
            threshold_note,
            tr.reached,
            tr.total,
            width = max_name
        );
        let s = &tr.stats;
        let _ = writeln!(
            out,
            "  [{} executions: {} tested, {} skipped by requires, {} undecodable, {} panicked; corpus {}]",
            s.executions, s.tested, s.skipped, s.invalid, s.panicked, s.corpus
        );
        for probe in &s.probes {
            if probe.checks == 0 {
                continue;
            }
            if probe.violations == 0 {
                let _ = writeln!(
                    out,
                    "  strengthening candidate (held {}/{}; not syntactically claimed): {}",
                    probe.checks, probe.checks, probe.suggestion
                );
            } else {
                let _ = writeln!(
                    out,
                    "  strengthening probe rejected ({}/{} violations): {}",
                    probe.violations, probe.checks, probe.suggestion
                );
            }
        }
        if s.tested == 0 && s.skipped > 0 {
            let _ = writeln!(
                out,
                "  (inconclusive: every input was rejected by `requires` — the search \
                 never reached the body; narrow the generator or raise \
                 VERUS_SPEC_CHECK_COV_FUZZ_BUDGET)"
            );
        }
        if !tr.indeterminate.is_empty() {
            let _ = writeln!(
                out,
                "  indeterminate (reached, but clause engagement could not be evaluated):"
            );
            for b in &tr.indeterminate {
                let _ = writeln!(out, "    {}:{}  {}", target.file, b.line, b.description);
            }
        }
        if !tr.unspecified.is_empty() {
            let _ = writeln!(
                out,
                "  unspecified (reached, but no ensures clause engages on any \
                 input that gets there):"
            );
            for b in &tr.unspecified {
                let _ = writeln!(out, "    {}:{}  {}", target.file, b.line, b.description);
            }
        }
        if !tr.unreached.is_empty() {
            let _ = writeln!(out, "  unreached:");
            for b in &tr.unreached {
                let _ = writeln!(out, "    {}:{}  {}", target.file, b.line, b.description);
            }
        }
        branch_covered += tr.covered;
        branch_total += tr.total;
    }
    // Evidence kinds are different units; never combine them into one percentage.
    let mut witnessed_covered: u32 = 0;
    let mut witnessed_total: u32 = 0;
    for target in targets {
        if target.skip || target.external.is_none() {
            continue;
        }
        if let Some(crate::cov_fuzz_ext::ExtResult::Measured(m)) = ext_results.get(target.target_id)
        {
            match m.evidence {
                crate::cov_fuzz_ext::ExtEvidenceKind::MirArmsWitnessed => {
                    witnessed_covered += m.branches_hit;
                    witnessed_total += m.branches_total;
                }
                crate::cov_fuzz_ext::ExtEvidenceKind::BranchArms => {
                    branch_covered += m.branches_hit;
                    branch_total += m.branches_total;
                }
                crate::cov_fuzz_ext::ExtEvidenceKind::RegionsProxy
                | crate::cov_fuzz_ext::ExtEvidenceKind::LinesProxy => {
                    region_only_covered += m.regions_hit;
                    region_only_total += m.regions_total;
                }
            }
        }
    }

    let _ = writeln!(out);
    if witnessed_total > 0 {
        let pct = (witnessed_covered * 100) / witnessed_total;
        let _ = writeln!(
            out,
            "MIR arms witnessed:        {} / {}  ({}%)",
            witnessed_covered, witnessed_total, pct
        );
    }
    match (branch_covered * 100).checked_div(branch_total) {
        Some(pct) => {
            let _ = writeln!(
                out,
                "true branch-arm coverage:  {} / {}  ({}%)",
                branch_covered, branch_total, pct
            );
        }
        None if witnessed_total == 0 => {
            let _ = writeln!(
                out,
                "true branch-arm coverage:  not available (no branch-arm records)"
            );
        }
        None => {}
    }
    if region_only_total > 0 {
        let pct = (region_only_covered * 100) / region_only_total;
        let _ = writeln!(
            out,
            "region reachability proxy:   {} / {}  ({}%; reported separately)",
            region_only_covered, region_only_total, pct
        );
    }
    if external_branchless > 0 {
        let _ = writeln!(
            out,
            "external measurement status:  {} measured, {} branchless (N/A), {} unavailable",
            external_measured, external_branchless, external_unavailable
        );
    } else {
        let _ = writeln!(
            out,
            "external measurement status:  {} measured, {} unavailable",
            external_measured, external_unavailable
        );
    }
    if external_unavailable > 0 || targets.iter().any(|target| target.branch_cap_hit) {
        let _ = writeln!(
            out,
            "coverage completeness: INCOMPLETE — unavailable or partially instrumented targets are not counted as covered"
        );
    }
    if !skipped.is_empty() {
        let _ = writeln!(out, "skipped: {}", skipped.join(", "));
    }

    let module_of = |target_id: &str| -> String {
        target_id
            .split("::cov_fuzz:")
            .next()
            .unwrap_or(target_id)
            .to_string()
    };
    #[derive(Default)]
    struct ModuleTally {
        local: u32,
        witnessed: u32,
        llvm_arms: u32,
        proxy: u32,
        branchless: u32,
        unavailable: u32,
        skipped: u32,
    }
    let mut modules: BTreeMap<String, ModuleTally> = BTreeMap::new();
    for target in targets {
        let tally = modules.entry(module_of(target.target_id)).or_default();
        if target.skip {
            tally.skipped += 1;
            continue;
        }
        if target.external.is_none() {
            tally.local += 1;
            continue;
        }
        match ext_results.get(target.target_id) {
            Some(crate::cov_fuzz_ext::ExtResult::Measured(m)) => match m.evidence {
                crate::cov_fuzz_ext::ExtEvidenceKind::MirArmsWitnessed => tally.witnessed += 1,
                crate::cov_fuzz_ext::ExtEvidenceKind::BranchArms => tally.llvm_arms += 1,
                crate::cov_fuzz_ext::ExtEvidenceKind::RegionsProxy
                | crate::cov_fuzz_ext::ExtEvidenceKind::LinesProxy => tally.proxy += 1,
            },
            Some(crate::cov_fuzz_ext::ExtResult::Branchless { .. }) => tally.branchless += 1,
            Some(crate::cov_fuzz_ext::ExtResult::Unavailable(_)) | None => tally.unavailable += 1,
        }
    }
    if modules.len() >= 2 {
        let name_width = modules
            .keys()
            .map(String::len)
            .max()
            .unwrap_or(6)
            .max("module".len());
        let _ = writeln!(out);
        let _ = writeln!(out, "per-module summary:");
        let _ = writeln!(
            out,
            "  {:<name_width$}  {:>5}  {:>9}  {:>9}  {:>5}  {:>10}  {:>11}  {:>7}",
            "module",
            "local",
            "witnessed",
            "llvm-arms",
            "proxy",
            "branchless",
            "unavailable",
            "skipped"
        );
        for (module, t) in &modules {
            let _ = writeln!(
                out,
                "  {:<name_width$}  {:>5}  {:>9}  {:>9}  {:>5}  {:>10}  {:>11}  {:>7}",
                module,
                t.local,
                t.witnessed,
                t.llvm_arms,
                t.proxy,
                t.branchless,
                t.unavailable,
                t.skipped
            );
        }
    }
    let _ = writeln!(out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Bit i needs the first i+1 bytes >= 0xF0: unreachable one-shot, easy by climbing.
    #[test]
    fn guided_loop_climbs_gradient() {
        const FALSE: AtomicBool = AtomicBool::new(false);
        static BITS: [AtomicBool; 4] = [FALSE; 4];
        for b in &BITS {
            b.store(false, Ordering::Relaxed);
        }
        let mut exec = |bytes: &[u8]| {
            for i in 0..4 {
                if bytes.len() > i && bytes[..=i].iter().all(|&x| x >= 0xF0) {
                    BITS[i].store(true, Ordering::Relaxed);
                } else {
                    break;
                }
            }
            ExecOutcome::Tested
        };
        let stats = coverage_guided_loop(&[&BITS[..]], &mut exec);
        assert!(stats.tested > 0);
        assert!(
            BITS[3].load(Ordering::Relaxed),
            "guided search failed to climb a 4-level gradient in {} execs",
            stats.executions
        );
    }

    #[test]
    fn panics_are_caught_and_counted() {
        static HIT: [AtomicBool; 1] = [AtomicBool::new(false)];
        let mut exec = |bytes: &[u8]| -> ExecOutcome {
            if bytes.first().copied().unwrap_or(0) > 100 {
                panic!("boom");
            }
            HIT[0].store(true, Ordering::Relaxed);
            ExecOutcome::Tested
        };
        let stats = coverage_guided_loop(&[&HIT[..]], &mut exec);
        assert!(stats.panicked > 0, "expected some panicking executions");
        assert_eq!(
            stats.executions,
            stats.tested + stats.skipped + stats.invalid
        );
    }

    fn stub_run() -> CovFuzzRunStats {
        CovFuzzRunStats::default()
    }

    fn stub_recorder() -> CovExtRecording {
        CovExtRecording::default()
    }

    fn external_target(threshold: Option<u8>) -> VcheckCovFuzzTarget {
        static NO_HITS: [AtomicBool; 0] = [];
        VcheckCovFuzzTarget {
            target_id: "test::checked_add",
            fn_name: "__vcheck_assume_u32_checked_add",
            file: "src/lib.rs",
            branch_cap_hit: false,
            branches: &[],
            hits: &NO_HITS,
            covered: &NO_HITS,
            indeterminate: &NO_HITS,
            unlowerable_ensures: &[],
            run: stub_run,
            threshold,
            skip: false,
            external: Some(VcheckCovFuzzExternal {
                target_path: "u32::checked_add",
                generic_type_params: &[],
                compile_selector: "deadbeefdeadbeef",
                replay_test: "test::replay_checked_add",
                recorder: stub_recorder,
            }),
        }
    }

    #[test]
    fn external_target_is_annotated_and_informational() {
        // Keep orchestration from spawning a cargo build inside a unit test.
        std::env::set_var("VERUS_SPEC_CHECK_COV_FUZZ_EXT", "0");
        std::env::set_var("VERUS_SPEC_CHECK_COV_FUZZ_QUIET", "1");
        let targets = [external_target(None)];
        run_cov_fuzz_report("/tmp", &targets);
        let mut ext = BTreeMap::new();
        ext.insert(
            "test::checked_add",
            crate::cov_fuzz_ext::ExtResult::Unavailable("disabled".to_string()),
        );
        let report = format_report(&[&targets[0]], &BTreeMap::new(), &[], &ext);
        assert!(
            report.contains("u32::checked_add"),
            "row missing path:\n{report}"
        );
        assert!(
            report.contains("not measured"),
            "row missing annotation:\n{report}"
        );
    }

    #[test]
    fn external_target_with_threshold_fails() {
        std::env::set_var("VERUS_SPEC_CHECK_COV_FUZZ_EXT", "0");
        std::env::set_var("VERUS_SPEC_CHECK_COV_FUZZ_QUIET", "1");
        let targets = [external_target(Some(100))];
        let err = std::panic::catch_unwind(|| run_cov_fuzz_report("/tmp", &targets))
            .expect_err("threshold on unmeasured external target must panic");
        let msg = err.downcast_ref::<String>().cloned().unwrap_or_default();
        assert!(
            msg.contains("not measured"),
            "unexpected panic message: {msg}"
        );
    }

    #[test]
    fn measured_external_target_renders_counts() {
        let targets = [external_target(None)];
        let mut ext = BTreeMap::new();
        ext.insert(
            "test::checked_add",
            crate::cov_fuzz_ext::ExtResult::Measured(crate::cov_fuzz_ext::ExtMeasurement {
                regions_total: 4,
                regions_hit: 3,
                branches_total: 2,
                branches_hit: 1,
                instantiations: 1,
                tier: "nightly, branches",
                evidence: crate::cov_fuzz_ext::ExtEvidenceKind::BranchArms,
                backend: crate::cov_fuzz_ext::ExtExtractionBackend::Export,
                line_only_reason: None,
                unreached: vec![("core/src/num/mod.rs".to_string(), 899)],
                arm_witness_note: None,
                mir_arms: None,
                clauses: Vec::new(),
                probes: Vec::new(),
            }),
        );
        let report = format_report(&[&targets[0]], &BTreeMap::new(), &[], &ext);
        assert!(
            report.contains("1/2 true LLVM branch arms"),
            "branch evidence missing:\n{report}"
        );
        assert!(
            report.contains("core/src/num/mod.rs:899"),
            "unreached missing:\n{report}"
        );
        assert!(
            report.contains("isolated side profile"),
            "isolation annotation missing:\n{report}"
        );
    }

    #[test]
    fn branchless_external_target_renders_as_na() {
        let targets = [external_target(None)];
        let mut ext = BTreeMap::new();
        ext.insert(
            "test::checked_add",
            crate::cov_fuzz_ext::ExtResult::Branchless {
                def_path: "core::clone::impls::<impl clone::Clone for i8>::clone".to_string(),
                probes: vec![CovFuzzProbeResult {
                    suggestion: "final(vec).len() == old(vec).len()",
                    checks: 64,
                    violations: 0,
                }],
            },
        );
        let report = format_report(&[&targets[0]], &BTreeMap::new(), &[], &ext);
        assert!(
            report.contains("BRANCHLESS") && report.contains("(N/A)"),
            "branchless row missing:\n{report}"
        );
        assert!(
            report.contains("<impl clone::Clone for i8>::clone"),
            "def-path evidence missing:\n{report}"
        );
        assert!(
            report.contains("strengthening candidate (held 64/64")
                && report.contains("final(vec).len() == old(vec).len()"),
            "branchless strengthening probe missing:\n{report}"
        );
        assert!(
            report.contains("0 measured, 1 branchless (N/A), 0 unavailable"),
            "branchless must count separately:\n{report}"
        );
        assert!(
            !report.contains("INCOMPLETE"),
            "branchless is answered, not incomplete:\n{report}"
        );

        let dump = json_dump("/tmp", &[&targets[0]], &BTreeMap::new(), &ext);
        assert_eq!(
            dump["targets"][0]["strengthening_probes"],
            serde_json::json!([{
                "suggestion": "final(vec).len() == old(vec).len()",
                "checks": 64,
                "violations": 0,
            }])
        );
    }

    #[test]
    fn genome_encoding_round_trips() {
        for genomes in [
            vec![],
            vec![vec![]],
            vec![vec![1, 2, 3], vec![], vec![0xFF; 300]],
        ] {
            let encoded = encode_genomes(&genomes).expect("encode");
            let parsed = parse_genomes(&encoded).expect("parse");
            assert_eq!(parsed, genomes);
        }
        let encoded = encode_genomes(&[vec![1, 2, 3]]).expect("encode");
        assert!(parse_genomes(&encoded[..encoded.len() - 1]).is_err());
        let mut trailing = encoded.clone();
        trailing.push(0);
        assert!(parse_genomes(&trailing).is_err());
    }

    #[test]
    fn record_loop_saves_only_engaged() {
        static ENGAGE: [AtomicBool; 1] = [AtomicBool::new(false)];
        ENGAGE[0].store(false, Ordering::Relaxed);
        let mut exec = |bytes: &[u8]| {
            let engaged = bytes.first().copied().unwrap_or(0) >= 0xC0;
            let mut clauses = ClauseMask::new(1);
            if engaged {
                ENGAGE[0].store(true, Ordering::Relaxed);
                clauses.set(0);
            }
            RecordOutcome::Tested { clauses }
        };
        let saved = covext_record_loop(&[&ENGAGE[..]], 1, &mut exec);
        assert!(
            !saved.samples.is_empty(),
            "engaged inputs exist in the domain"
        );
        for sample in &saved.samples {
            assert!(
                sample.genome.first().copied().unwrap_or(0) >= 0xC0,
                "non-engaged genome saved: {:?}",
                sample.genome
            );
            assert!(sample.engaged_clauses.contains(0));
        }
        assert!(
            saved.samples.len() <= covext_samples_per_clause_from_env(),
            "per-clause cap ignored: {} genomes",
            saved.samples.len()
        );
    }

    /// A saved panicking genome would fail the replay test.
    #[test]
    fn record_loop_drops_panicking_genomes() {
        static NO_BITS: [AtomicBool; 0] = [];
        let mut exec = |bytes: &[u8]| -> RecordOutcome {
            if bytes.first().copied().unwrap_or(0) > 8 {
                panic!("external fn panicked");
            }
            let mut clauses = ClauseMask::new(1);
            clauses.set(0);
            RecordOutcome::Tested { clauses }
        };
        let saved = covext_record_loop(&[&NO_BITS[..]], 1, &mut exec);
        for sample in &saved.samples {
            assert!(
                sample.genome.first().copied().unwrap_or(0) <= 8,
                "panicking genome saved: {:?}",
                sample.genome
            );
        }
    }

    #[test]
    fn contract_loop_finds_gated_violation() {
        const FALSE: AtomicBool = AtomicBool::new(false);
        static BITS: [AtomicBool; 3] = [FALSE; 3];
        for b in &BITS {
            b.store(false, Ordering::Relaxed);
        }
        let mut exec = |bytes: &[u8]| {
            for i in 0..3 {
                if bytes.len() > i && bytes[..=i].iter().all(|&x| x >= 0xF0) {
                    BITS[i].store(true, Ordering::Relaxed);
                } else {
                    return ContractExec::Tested;
                }
            }
            ContractExec::Failed("deep clause")
        };
        match guided_contract_loop(&[&BITS[..]], &mut exec) {
            ContractVerdict::Failed {
                genome, failure, ..
            } => {
                assert_eq!(failure, "deep clause");
                assert!(
                    genome.len() >= 3 && genome[..3].iter().all(|&x| x >= 0xF0),
                    "shrunk genome no longer fails: {genome:?}"
                );
            }
            ContractVerdict::Passed(stats) => panic!(
                "guided contract search missed a 3-level-gated violation in {} execs",
                stats.executions
            ),
        }
    }

    #[test]
    fn contract_loop_shrinks_counterexample() {
        static NO_BITS: [AtomicBool; 0] = [];
        let mut exec = |bytes: &[u8]| {
            if bytes.first().copied().unwrap_or(0) >= 0x10 {
                ContractExec::Failed("byte0 too big")
            } else {
                ContractExec::Tested
            }
        };
        match guided_contract_loop(&[&NO_BITS[..]], &mut exec) {
            ContractVerdict::Failed { genome, .. } => {
                assert_eq!(genome.len(), 1, "expected 1-byte genome, got {genome:?}");
                // Halving stops in 0x10..0x20, the last value before /2 crosses the boundary.
                assert!(
                    genome[0] >= 0x10 && genome[0] < 0x20,
                    "expected boundary-adjacent byte, got {:#04x}",
                    genome[0]
                );
            }
            ContractVerdict::Passed(_) => panic!("trivially-findable violation missed"),
        }
    }

    #[test]
    fn contract_loop_treats_panic_as_failure() {
        static NO_BITS: [AtomicBool; 0] = [];
        let mut exec = |bytes: &[u8]| -> ContractExec {
            if bytes.first().copied().unwrap_or(0) > 4 {
                panic!("overflow in body");
            }
            ContractExec::Tested
        };
        match guided_contract_loop(&[&NO_BITS[..]], &mut exec) {
            ContractVerdict::Failed { failure, .. } => {
                assert!(
                    failure.contains("overflow in body"),
                    "panic text lost: {failure}"
                );
            }
            ContractVerdict::Passed(_) => panic!("panicking target reported as passing"),
        }
    }

    #[test]
    fn contract_loop_passes_clean_target() {
        static NO_BITS: [AtomicBool; 0] = [];
        let mut exec = |bytes: &[u8]| {
            if bytes.first().copied().unwrap_or(0) > 200 {
                ContractExec::Skipped
            } else {
                ContractExec::Tested
            }
        };
        match guided_contract_loop(&[&NO_BITS[..]], &mut exec) {
            ContractVerdict::Passed(stats) => {
                assert!(stats.tested > 0);
                assert!(stats.skipped > 0);
                assert_eq!(
                    stats.executions,
                    stats.tested + stats.skipped + stats.invalid
                );
            }
            ContractVerdict::Failed { failure, .. } => {
                panic!("clean target reported failing: {failure}")
            }
        }
    }

    /// The threshold gates spec-covered arms, not reached arms.
    #[test]
    fn threshold_gates_covered_not_reached() {
        static HITS: [AtomicBool; 2] = [AtomicBool::new(true), AtomicBool::new(true)];
        static COVERED: [AtomicBool; 2] = [AtomicBool::new(true), AtomicBool::new(false)];
        static INDETERMINATE: [AtomicBool; 2] = [AtomicBool::new(false), AtomicBool::new(false)];
        static BRANCHES: [VcheckCovFuzzBranch; 2] = [
            VcheckCovFuzzBranch {
                idx: 0,
                line: 10,
                description: "if (then branch)",
            },
            VcheckCovFuzzBranch {
                idx: 1,
                line: 10,
                description: "if (else branch)",
            },
        ];
        let target = VcheckCovFuzzTarget {
            target_id: "test::half_specified",
            fn_name: "half_specified",
            file: "src/lib.rs",
            branch_cap_hit: false,
            branches: &BRANCHES,
            hits: &HITS,
            covered: &COVERED,
            indeterminate: &INDETERMINATE,
            unlowerable_ensures: &[],
            run: stub_run,
            threshold: Some(100),
            skip: false,
            external: None,
        };
        std::env::set_var("VERUS_SPEC_CHECK_COV_FUZZ_QUIET", "1");
        let err =
            std::panic::catch_unwind(|| run_cov_fuzz_report("/tmp", std::slice::from_ref(&target)))
                .expect_err("50% covered under threshold 100 must panic");
        let msg = err.downcast_ref::<String>().cloned().unwrap_or_default();
        assert!(
            msg.contains("spec covers 50%"),
            "unexpected panic message: {msg}"
        );
        let probes = vec![
            CovFuzzProbeResult {
                suggestion: "final(v).len() == old(v).len()",
                checks: 64,
                violations: 0,
            },
            CovFuzzProbeResult {
                suggestion: "final(ret.0).len() == mid",
                checks: 64,
                violations: 3,
            },
        ];
        let mut results = BTreeMap::new();
        results.insert(
            "test::half_specified",
            TargetResult {
                reached: 2,
                covered: 1,
                total: 2,
                unreached: vec![],
                indeterminate: vec![],
                unspecified: vec![&BRANCHES[1]],
                stats: CovFuzzRunStats {
                    probes,
                    ..CovFuzzRunStats::default()
                },
            },
        );
        let report = format_report(&[&target], &results, &[], &BTreeMap::new());
        assert!(
            report.contains("spec covers 1/2"),
            "covered missing:\n{report}"
        );
        assert!(
            report.contains("[inputs reach 2/2]"),
            "reached missing:\n{report}"
        );
        assert!(
            report.contains("strengthening candidate (held 64/64"),
            "accepted probe missing:\n{report}"
        );
        assert!(
            report.contains("final(v).len() == old(v).len()"),
            "accepted probe suggestion missing:\n{report}"
        );
        assert!(
            report.contains("strengthening probe rejected (3/64 violations)"),
            "rejected probe missing:\n{report}"
        );
        assert!(
            report.contains("final(ret.0).len() == mid"),
            "rejected probe suggestion missing:\n{report}"
        );
        assert!(
            report.contains("unspecified"),
            "unspecified listing missing:\n{report}"
        );
        assert!(
            report.contains("if (else branch)"),
            "arm description missing:\n{report}"
        );

        let dump = json_dump("/tmp", &[&target], &results, &BTreeMap::new());
        assert_eq!(
            dump["targets"][0]["strengthening_probes"],
            serde_json::json!([
                {
                    "suggestion": "final(v).len() == old(v).len()",
                    "checks": 64,
                    "violations": 0,
                },
                {
                    "suggestion": "final(ret.0).len() == mid",
                    "checks": 64,
                    "violations": 3,
                },
            ])
        );
    }

    #[test]
    fn deterministic_for_fixed_seed() {
        let run = || {
            static B: [AtomicBool; 2] = [AtomicBool::new(false), AtomicBool::new(false)];
            B[0].store(false, Ordering::Relaxed);
            B[1].store(false, Ordering::Relaxed);
            let mut exec = |bytes: &[u8]| {
                if bytes.len() > 2 {
                    B[0].store(true, Ordering::Relaxed);
                }
                if bytes.first().copied().unwrap_or(0) == 0x7F {
                    B[1].store(true, Ordering::Relaxed);
                }
                ExecOutcome::Tested
            };
            coverage_guided_loop(&[&B[..]], &mut exec)
        };
        let a = run();
        let b = run();
        assert_eq!(a.tested, b.tested);
        assert_eq!(a.executions, b.executions);
    }
}

#[cfg(test)]
mod additional_tests {
    use super::*;

    fn empty_run() -> CovFuzzRunStats {
        CovFuzzRunStats::default()
    }

    #[test]
    fn clause_mask_supports_more_than_sixty_four_clauses() {
        let mut mask = ClauseMask::new(130);
        for clause in [0, 63, 64, 65, 129] {
            mask.set(clause);
        }
        for clause in 0..130 {
            assert_eq!(
                mask.contains(clause),
                [0, 63, 64, 65, 129].contains(&clause)
            );
        }
    }

    #[test]
    fn per_clause_recording_does_not_starve_later_clauses() {
        const FALSE: AtomicBool = AtomicBool::new(false);
        static ENGAGED: [AtomicBool; 3] = [FALSE; 3];
        for bit in &ENGAGED {
            bit.store(false, Ordering::Relaxed);
        }
        let mut exec = |bytes: &[u8]| {
            let value = bytes.first().copied().unwrap_or(0);
            let mut clauses = ClauseMask::new(3);
            let partition = if value < 128 { 0 } else { 1 };
            clauses.set(partition);
            clauses.set(2);
            ENGAGED[partition].store(true, Ordering::Relaxed);
            ENGAGED[2].store(true, Ordering::Relaxed);
            RecordOutcome::Tested { clauses }
        };
        let recording = covext_record_loop(&[&ENGAGED], 3, &mut exec);
        let replay_counts: Vec<usize> = (0..3)
            .map(|clause| {
                recording
                    .samples
                    .iter()
                    .filter(|sample| sample.engaged_clauses.contains(clause))
                    .take(covext_samples_per_clause_from_env())
                    .count()
            })
            .collect();
        assert!(
            replay_counts.iter().all(|count| *count > 0),
            "replay_counts={replay_counts:?}"
        );
        assert!(
            replay_counts
                .iter()
                .all(|count| *count <= covext_samples_per_clause_from_env()),
            "replay_counts={replay_counts:?}"
        );
        let unique: BTreeSet<&[u8]> = recording
            .samples
            .iter()
            .map(|sample| sample.genome.as_slice())
            .collect();
        assert_eq!(unique.len(), recording.samples.len());
        assert!(
            recording.samples.len() <= 3 * covext_samples_per_clause_from_env(),
            "retained {} unique genomes for three clause quotas",
            recording.samples.len()
        );
    }

    #[test]
    fn branch_cap_cannot_satisfy_a_threshold() {
        static HIT: [AtomicBool; 1] = [AtomicBool::new(true)];
        static INDETERMINATE: [AtomicBool; 1] = [AtomicBool::new(false)];
        static BRANCH: [VcheckCovFuzzBranch; 1] = [VcheckCovFuzzBranch {
            idx: 0,
            line: 1,
            description: "capped arm",
        }];
        let target = VcheckCovFuzzTarget {
            target_id: "test::capped",
            fn_name: "capped",
            file: "src/lib.rs",
            branch_cap_hit: true,
            branches: &BRANCH,
            hits: &HIT,
            covered: &HIT,
            indeterminate: &INDETERMINATE,
            unlowerable_ensures: &[],
            run: empty_run,
            threshold: Some(100),
            skip: false,
            external: None,
        };
        std::env::set_var("VERUS_SPEC_CHECK_COV_FUZZ_QUIET", "1");
        let failure =
            std::panic::catch_unwind(|| run_cov_fuzz_report("/tmp", std::slice::from_ref(&target)))
                .expect_err("truncated branch evidence must not satisfy a threshold");
        let message = failure
            .downcast_ref::<String>()
            .cloned()
            .unwrap_or_default();
        assert!(message.contains("instrumentation hit its cap"), "{message}");
    }

    #[test]
    fn boundary_seeds_respect_budget_cap() {
        assert!(boundary_seed_genomes(10).len() <= 5);
        assert!(boundary_seed_genomes(0).is_empty());
        let full = boundary_seed_genomes(u64::MAX);
        assert!(full.len() < 2048, "seed list too large: {}", full.len());
    }

    /// Pins selector addressing: if generator buckets or driver byte use change, re-derive the seed tables.
    #[cfg(feature = "bolero")]
    #[test]
    fn boundary_seeds_decode_to_critical_pairs() {
        use bolero_generator::driver::ByteSliceDriver;
        use bolero_generator::ValueGenerator;

        let seeds = boundary_seed_genomes(u64::MAX);
        let decode_all = |check: &mut dyn FnMut(&[u8])| {
            for seed in &seeds {
                check(seed);
            }
        };

        let signed_pair = (crate::vcheck_gen::<i64>(), crate::vcheck_gen::<i64>());
        let mut min_neg1 = false;
        let mut neg1_min = false;
        decode_all(&mut |bytes| {
            let mut d = ByteSliceDriver::new(bytes, &Default::default());
            if let Some((x, y)) = ValueGenerator::generate(&signed_pair, &mut d) {
                min_neg1 |= x == i64::MIN && y == -1;
                neg1_min |= x == -1 && y == i64::MIN;
            }
        });
        assert!(min_neg1, "no seed decodes to (i64::MIN, -1)");
        assert!(neg1_min, "no seed decodes to (-1, i64::MIN)");

        let unsigned_pair = (crate::vcheck_gen::<u32>(), crate::vcheck_gen::<u32>());
        let mut max_one = false;
        let mut one_max = false;
        decode_all(&mut |bytes| {
            let mut d = ByteSliceDriver::new(bytes, &Default::default());
            if let Some((x, y)) = ValueGenerator::generate(&unsigned_pair, &mut d) {
                max_one |= x == u32::MAX && y == 1;
                one_max |= x == 1 && y == u32::MAX;
            }
        });
        assert!(max_one, "no seed decodes to (u32::MAX, 1)");
        assert!(one_max, "no seed decodes to (1, u32::MAX)");

        let mixed_pair = (crate::vcheck_gen::<i64>(), crate::vcheck_gen::<u64>());
        let mut min_one = false;
        decode_all(&mut |bytes| {
            let mut d = ByteSliceDriver::new(bytes, &Default::default());
            if let Some((x, y)) = ValueGenerator::generate(&mixed_pair, &mut d) {
                min_one |= x == i64::MIN && y == 1;
            }
        });
        assert!(min_one, "no seed decodes to (i64::MIN, 1u64)");
    }

    #[cfg(feature = "bolero")]
    #[test]
    fn guided_loop_finds_min_neg1_via_seeds() {
        use bolero_generator::driver::ByteSliceDriver;
        use bolero_generator::ValueGenerator;

        const FALSE: AtomicBool = AtomicBool::new(false);
        static HIT: [AtomicBool; 1] = [FALSE; 1];
        HIT[0].store(false, Ordering::Relaxed);

        let gen = (crate::vcheck_gen::<i64>(), crate::vcheck_gen::<i64>());
        let stats = coverage_guided_loop(&[&HIT], &mut |bytes| {
            let mut d = ByteSliceDriver::new(bytes, &Default::default());
            let Some((x, y)) = ValueGenerator::generate(&gen, &mut d) else {
                return ExecOutcome::Invalid;
            };
            if x == i64::MIN && y == -1 {
                HIT[0].store(true, Ordering::Relaxed);
            }
            ExecOutcome::Tested
        });
        assert!(
            HIT[0].load(Ordering::Relaxed),
            "guided loop never produced (i64::MIN, -1) in {} executions",
            stats.executions
        );
    }

    #[test]
    fn unlowerable_engagement_fails_threshold_closed() {
        static HIT: [AtomicBool; 1] = [AtomicBool::new(true)];
        static COVERED: [AtomicBool; 1] = [AtomicBool::new(false)];
        static INDETERMINATE: [AtomicBool; 1] = [AtomicBool::new(true)];
        static BRANCH: [VcheckCovFuzzBranch; 1] = [VcheckCovFuzzBranch {
            idx: 0,
            line: 7,
            description: "if (then branch)",
        }];
        static UNKNOWN: [VcheckCovFuzzUnlowerableClause; 1] = [VcheckCovFuzzUnlowerableClause {
            clause: 0,
            reason: "inline quantified antecedent has no runtime engagement lowering",
        }];
        fn no_run() -> CovFuzzRunStats {
            CovFuzzRunStats::default()
        }
        let target = VcheckCovFuzzTarget {
            target_id: "test::unknown",
            fn_name: "unknown",
            file: "src/lib.rs",
            branch_cap_hit: false,
            branches: &BRANCH,
            hits: &HIT,
            covered: &COVERED,
            indeterminate: &INDETERMINATE,
            unlowerable_ensures: &UNKNOWN,
            run: no_run,
            threshold: Some(0),
            skip: false,
            external: None,
        };
        std::env::set_var("VERUS_SPEC_CHECK_COV_FUZZ_QUIET", "1");
        let failure =
            std::panic::catch_unwind(|| run_cov_fuzz_report("/tmp", std::slice::from_ref(&target)))
                .expect_err("even a zero threshold must fail when engagement is unknown");
        let message = failure
            .downcast_ref::<String>()
            .cloned()
            .unwrap_or_default();
        assert!(
            message.contains("spec engagement is indeterminate"),
            "{message}"
        );

        let mut results = BTreeMap::new();
        results.insert(
            "test::unknown",
            TargetResult {
                reached: 1,
                covered: 0,
                total: 1,
                unreached: vec![],
                indeterminate: vec![&BRANCH[0]],
                unspecified: vec![],
                stats: CovFuzzRunStats::default(),
            },
        );
        let report = format_report(&[&target], &results, &[], &BTreeMap::new());
        assert!(
            report.contains(
                "unknown ensures[0]: engagement indeterminate (inline quantified antecedent has no runtime engagement lowering)"
            ),
            "target-level unlowerable clause missing:\n{report}"
        );
        assert!(
            report
                .contains("indeterminate (reached, but clause engagement could not be evaluated):"),
            "indeterminate-arm section missing:\n{report}"
        );
        assert!(
            report.contains("if (then branch)"),
            "indeterminate arm description missing:\n{report}"
        );

        let dump = json_dump("/tmp", &[&target], &results, &BTreeMap::new());
        assert_eq!(dump["targets"][0]["arms_indeterminate"], 1);
        assert_eq!(
            dump["targets"][0]["unlowerable_ensures"],
            serde_json::json!([{
                "clause": 0,
                "reason": "inline quantified antecedent has no runtime engagement lowering",
            }])
        );
    }

    #[test]
    fn artifact_keys_use_registration_identity() {
        assert_ne!(
            covext_target_file_key("module_a::same_display"),
            covext_target_file_key("module_b::same_display")
        );
    }
}
