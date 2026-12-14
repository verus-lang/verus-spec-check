//! `RUSTC_WRAPPER` that runs rustc and, when `VERUS_SPEC_CHECK_COVDRIVER_OUT`/`_NEEDLES` are set, writes a MIR branch manifest per crate.
//! Reads functions before codegen so inlined std targets keep a def-path and arm inventory.

#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

use std::path::{Path, PathBuf};

use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def::DefKind;
use rustc_interface::interface;
use rustc_middle::mir::TerminatorKind;
use rustc_middle::ty::TyCtxt;

struct CovManifest {
    out_dir: Option<PathBuf>,
    needles: Vec<String>,
}

impl Callbacks for CovManifest {
    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        if let Some(out_dir) = &self.out_dir {
            if !self.needles.is_empty() {
                emit_manifest(tcx, out_dir, &self.needles);
            }
        }
        Compilation::Continue
    }
}

fn crate_name_arg(args: &[String]) -> Option<&str> {
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        if arg == "--crate-name" {
            return iter.next().map(String::as_str);
        }
        if let Some(name) = arg.strip_prefix("--crate-name=") {
            return Some(name);
        }
    }
    None
}

/// `<alloc::vec::Vec<T, A> as Deref>::deref` -> `deref`.
fn last_segment(def_path: &str) -> &str {
    let tail = def_path.rsplit("::").next().unwrap_or(def_path);
    tail.split('<').next().unwrap_or(tail).trim_end_matches('>')
}

fn emit_manifest(tcx: TyCtxt<'_>, out_dir: &Path, needles: &[String]) {
    if tcx
        .crate_types()
        .iter()
        .any(|t| matches!(t, rustc_session::config::CrateType::ProcMacro))
    {
        return;
    }
    let crate_name = tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE);
    if crate_name.as_str().starts_with("build_script") {
        return;
    }

    let mut entries: Vec<serde_json::Value> = Vec::new();
    for local_def_id in tcx.mir_keys(()) {
        let def_id = local_def_id.to_def_id();
        if !matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn) {
            continue;
        }
        let def_path = tcx.def_path_str(def_id);
        if !needles.iter().any(|n| last_segment(&def_path) == n) {
            continue;
        }
        if !tcx.is_mir_available(def_id) {
            continue;
        }
        let body = tcx.optimized_mir(def_id);
        let source_map = tcx.sess.source_map();
        let mut arms: Vec<serde_json::Value> = Vec::new();
        let mut arm_count: u64 = 0;
        for (block, data) in body.basic_blocks.iter_enumerated() {
            let Some(terminator) = &data.terminator else {
                continue;
            };
            let TerminatorKind::SwitchInt { targets, .. } = &terminator.kind else {
                continue;
            };
            // Arm spans anchor llvm-cov region records; match bodies get no "branches" records.
            // Bare `unreachable` otherwise-edges are excluded, else exhaustive matches stay one arm short.
            let arm_spans: Vec<String> = targets
                .all_targets()
                .iter()
                .filter(|&&succ| {
                    let target_block = &body.basic_blocks[succ];
                    !(target_block.statements.is_empty()
                        && matches!(
                            target_block.terminator.as_ref().map(|t| &t.kind),
                            Some(TerminatorKind::Unreachable)
                        ))
                })
                .map(|&succ| {
                    let target_block = &body.basic_blocks[succ];
                    let span = target_block
                        .statements
                        .first()
                        .map(|s| s.source_info.span)
                        .or_else(|| {
                            target_block
                                .terminator
                                .as_ref()
                                .map(|t| t.source_info.span)
                        })
                        .unwrap_or(terminator.source_info.span);
                    source_map.span_to_diagnostic_string(span)
                })
                .collect();
            let successors = arm_spans.len() as u64;
            arm_count += successors;
            arms.push(serde_json::json!({
                "block": block.as_u32(),
                "successors": successors,
                "span": source_map.span_to_diagnostic_string(terminator.source_info.span),
                "arm_spans": arm_spans,
            }));
        }
        entries.push(serde_json::json!({
            "def_path": def_path,
            "branch_arms": arm_count,
            "branchless": arm_count == 0,
            "switches": arms,
        }));
    }
    if entries.is_empty() {
        return;
    }

    let fragment = serde_json::json!({
        "crate": crate_name.as_str(),
        "entries": entries,
    });
    // Stable id keeps distinct versions of one crate name in separate files.
    let stable_id = tcx.stable_crate_id(rustc_hir::def_id::LOCAL_CRATE);
    let file = out_dir.join(format!(
        "{}-{:016x}.json",
        crate_name.as_str(),
        stable_id.as_u64(),
    ));
    let _ = std::fs::create_dir_all(out_dir);
    let _ = std::fs::write(&file, fragment.to_string());
}

fn read_needles(path: &Path) -> Vec<String> {
    std::fs::read_to_string(path)
        .map(|text| {
            text.lines()
                .map(str::trim)
                .filter(|l| !l.is_empty())
                .map(str::to_string)
                .collect()
        })
        .unwrap_or_default()
}

fn main() -> std::process::ExitCode {
    let mut args: Vec<String> = std::env::args().collect();
    // argv[1] is the real rustc; rustc_driver replaces it.
    if args.len() > 1 {
        let arg1 = Path::new(&args[1]);
        if arg1
            .file_stem()
            .map(|s| s == "rustc" || s.to_string_lossy().starts_with("rustc"))
            .unwrap_or(false)
        {
            args.remove(1);
        }
    }
    // Sysroot inference fails since this binary lives outside the toolchain.
    let has_sysroot = args
        .iter()
        .any(|a| a == "--sysroot" || a.starts_with("--sysroot="));
    if !has_sysroot {
        if let Ok(sysroot) = std::env::var("VERUS_SPEC_CHECK_COVDRIVER_SYSROOT") {
            args.push("--sysroot".to_string());
            args.push(sysroot);
        }
    }

    // MIR inlining erases coverage records; `compiler_builtins` must keep it to avoid upstream monomorphizations.
    let no_mir_inline = matches!(
        std::env::var("VERUS_SPEC_CHECK_COVDRIVER_NO_MIR_INLINE"),
        Ok(v) if !v.is_empty() && v != "0"
    );
    if no_mir_inline && crate_name_arg(&args) != Some("compiler_builtins") {
        args.push("-Zinline-mir=no".to_string());
    }

    let out_dir = std::env::var_os("VERUS_SPEC_CHECK_COVDRIVER_OUT").map(PathBuf::from);
    let needles = std::env::var_os("VERUS_SPEC_CHECK_COVDRIVER_NEEDLES")
        .map(|p| read_needles(Path::new(&p)))
        .unwrap_or_default();
    let mut callbacks = CovManifest { out_dir, needles };

    rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&args, &mut callbacks))
}
