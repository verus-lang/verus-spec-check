//! Golden-file expansion snapshots for the vcheck engine.
//!
//! These tests pin the exact token output of the two public engine
//! entry points (`vcheck_provide_preprocess`, `expand_verus_spec_check`)
//! for a set of representative inputs drawn from
//! the `examples/` crates. They exist to make refactors of the engine
//! internals provably behavior-preserving: any change to emitted
//! tokens shows up as a snapshot diff.
//!
//! ## Updating snapshots
//!
//! ```bash
//! UPDATE_VCHECK_SNAPSHOTS=1 cargo test -p verus_spec_check_engine --test expansion_snapshots
//! ```
//!
//! Review the diff of `tests/snapshots/` before accepting.
//!
//! ## Determinism notes
//!
//! - The engine's `expand` entry point draws module ids from a
//!   process-global counter, so all cases run inside ONE `#[test]`
//!   in a fixed order, and `__verus_spec_check_<n>` ids are normalized to
//!   `__verus_spec_check_ID` in the stored snapshots anyway (belt and
//!   suspenders).
//! - Snapshots are stored pretty-printed (brace-indented token text)
//!   so mismatches produce reviewable diffs.

use proc_macro2::TokenStream;

fn parse_items(src: &str) -> Vec<verus_syn::Item> {
    use verus_syn::parse::Parser;
    let ts: TokenStream = src
        .parse()
        .unwrap_or_else(|e| panic!("tokenize failed: {e}"));
    let parser = |input: verus_syn::parse::ParseStream| {
        let mut items = Vec::new();
        while !input.is_empty() {
            items.push(input.parse::<verus_syn::Item>()?);
        }
        Ok(items)
    };
    parser
        .parse2(ts)
        .unwrap_or_else(|e| panic!("parse items failed: {e}"))
}

/// Shares the renderer with `cargo vcheck expand` so snapshots and dumps agree.
fn pretty(ts: &TokenStream) -> String {
    verus_spec_check_engine::pretty_tokens(ts)
}

/// Normalizes counter-derived `__verus_spec_check_<n>` ids.
fn normalize(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    const NEEDLE: &str = "__verus_spec_check_";
    while let Some(pos) = rest.find(NEEDLE) {
        let after = pos + NEEDLE.len();
        let tail = &rest[after..];
        let digits = tail.chars().take_while(|c| c.is_ascii_digit()).count();
        if digits > 0 {
            out.push_str(&rest[..after]);
            out.push_str("ID");
            rest = &tail[digits..];
        } else {
            out.push_str(&rest[..after]);
            rest = tail;
        }
    }
    out.push_str(rest);
    out
}

fn snapshot_dir() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("snapshots")
}

fn check_snapshot(name: &str, actual: &str) -> Result<(), String> {
    let path = snapshot_dir().join(format!("{name}.snap"));
    if std::env::var("UPDATE_VCHECK_SNAPSHOTS").is_ok() {
        std::fs::create_dir_all(snapshot_dir()).expect("create snapshot dir");
        std::fs::write(&path, actual).expect("write snapshot");
        return Ok(());
    }
    let expected = std::fs::read_to_string(&path).map_err(|_| {
        format!(
            "snapshot `{name}` missing at {}; run with UPDATE_VCHECK_SNAPSHOTS=1 to create it",
            path.display()
        )
    })?;
    if expected == actual {
        return Ok(());
    }
    let mut line_no = 1usize;
    let mut exp_lines = expected.lines();
    let mut act_lines = actual.lines();
    loop {
        match (exp_lines.next(), act_lines.next()) {
            (Some(e), Some(a)) if e == a => line_no += 1,
            (e, a) => {
                return Err(format!(
                    "snapshot `{name}` mismatch at line {line_no}:\n  expected: {}\n  actual:   {}\n\
                     (full golden file: {})",
                    e.unwrap_or("<eof>"),
                    a.unwrap_or("<eof>"),
                    path.display()
                ));
            }
        }
    }
}

struct Case {
    name: &'static str,
    src: &'static str,
    expand: bool,
}

const CASES: &[Case] = &[
    Case {
        name: "smoke_free_fn_vec",
        expand: true,
        src: r#"
            spec fn small_enough(s: Seq<i64>) -> bool {
                s.len() <= 16
            }

            spec fn appended(a: Seq<i64>, b: Seq<i64>, r: Seq<i64>) -> bool {
                r.len() == a.len() + b.len()
            }

            #[vcheck]
            fn append_vec(a: &[i64], b: &[i64]) -> (r: Vec<i64>)
                requires
                    small_enough(a.deep_view()),
                    small_enough(b.deep_view()),
                ensures
                    appended(a.deep_view(), b.deep_view(), r.deep_view()),
            {
                let mut r: Vec<i64> = Vec::new();
                r
            }
        "#,
    },
    // Inline forall in ensures, lifted to a synthetic spec fn.
    Case {
        name: "inline_forall_lift",
        expand: true,
        src: r#"
            #[vcheck]
            fn make_zeros(n: u8) -> (r: Vec<i64>)
                ensures
                    r.len() == n as usize,
                    forall |i: usize| 0 <= i < r.len() ==> r[i as int] == 0,
            {
                Vec::new()
            }
        "#,
    },
    Case {
        name: "user_struct_enum_closure",
        expand: true,
        src: r#"
            pub enum Permission {
                Read,
                Write,
                Admin,
                Revoked,
            }

            pub struct User {
                pub name_len: usize,
                pub perm: Permission,
                pub quota: u64,
            }

            impl Permission {
                pub open spec fn grants_write(&self) -> bool {
                    match self {
                        Permission::Write => true,
                        Permission::Admin => true,
                        _ => false,
                    }
                }

                pub open spec fn is_revoked(&self) -> bool {
                    match self {
                        Permission::Revoked => true,
                        _ => false,
                    }
                }
            }

            impl User {
                pub open spec fn is_valid_spec(&self) -> bool {
                    &&& self.name_len > 0
                    &&& !self.perm.is_revoked()
                    &&& (self.perm.grants_write() ==> self.quota > 0)
                }

                #[vcheck]
                #[verifier::external_body]
                pub fn is_valid(&self) -> (b: bool)
                    ensures b == self.is_valid_spec(),
                {
                    true
                }
            }
        "#,
    },
    Case {
        name: "generic_subst_mut_param",
        expand: true,
        src: r#"
            #[vcheck(T = u32)]
            fn overwrite<T: Copy>(x: &mut T, v: T)
                ensures *x == v,
            {
                *x = v;
            }
        "#,
    },
    Case {
        name: "mut_param_old",
        expand: true,
        src: r#"
            #[vcheck]
            fn bump(x: &mut u32)
                requires *old(x) < 1000,
                ensures *x == *old(x) + 1,
            {
                *x = *x + 1;
            }
        "#,
    },
    Case {
        name: "external_vcheck_provide",
        expand: true,
        src: r#"
            external_vcheck_provide! {
                fn is_sorted(s: Seq<i64>) -> bool {
                    let mut i = 0;
                    while i + 1 < s.len() {
                        if s[i] > s[i + 1] {
                            return false;
                        }
                        i += 1;
                    }
                    true
                }
            }

            #[vcheck]
            #[verifier::external_body]
            pub fn is_input_sorted(s: &[i64]) -> (b: bool)
                ensures b == is_sorted(s.deep_view()),
            {
                true
            }
        "#,
    },
    // Pins the unresolved external spec fn diagnostic text.
    Case {
        name: "diag_unresolved_spec_fn",
        expand: false,
        src: r#"
            #[vcheck]
            fn sort_it(v: &mut Vec<i64>)
                ensures is_sorted(v.deep_view()),
            {
            }
        "#,
    },
    // Contract-less #[vcheck] must be a hard error, not a silent no-harness expansion.
    Case {
        name: "diag_vcheck_no_contract",
        expand: true,
        src: r#"
            #[vcheck]
            fn forgot_contract(a: u8, b: u8) -> (r: u8)
            {
                if a >= b { a - b } else { b - a }
            }
        "#,
    },
    // Method shape is scoped to the method's own marker, so unmarked helpers stay exempt.
    Case {
        name: "diag_vcheck_no_contract_method",
        expand: true,
        src: r#"
            pub struct Counter { pub v: u8 }

            impl Counter {
                #[vcheck]
                pub fn get(&self) -> u8 {
                    self.v
                }
            }
        "#,
    },
    Case {
        name: "bolero_mode_fuzz",
        expand: true,
        src: r#"
            #[vcheck(mode = "fuzz")]
            fn safe_double(x: u16) -> (r: u32)
                ensures r == 2 * x as u32,
            {
                2 * x as u32
            }
        "#,
    },
    // Pins the `__vcheck_kani_report` test that makes `cargo test` drive `cargo kani --tests`.
    Case {
        name: "bolero_mode_kani",
        expand: true,
        src: r#"
            #[vcheck(mode = "kani")]
            fn safe_add(a: u16, b: u16) -> (r: u32)
                requires a <= 1000,
                ensures r == a as u32 + b as u32,
            {
                a as u32 + b as u32
            }
        "#,
    },
    // Pins the guided-loop half of the cfg-split fuzz harness.
    Case {
        name: "bolero_mode_fuzz_guided",
        expand: true,
        src: r#"
            #[vcheck(mode = "fuzz")]
            fn bounded_abs_diff(a: u8, b: u8) -> (r: u8)
                requires a <= 200,
                ensures
                    a >= b ==> r == a - b,
                    a < b ==> r == b - a,
            {
                if a >= b {
                    a - b
                } else {
                    b - a
                }
            }
        "#,
    },
    Case {
        name: "cov_mutate",
        expand: true,
        src: r#"
            #[vcheck]
            #[vcheck_cov_mutate]
            fn strong_double(x: u32) -> (r: u32)
                requires x <= u32::MAX / 2,
                ensures r == x * 2,
            {
                x + x
            }
        "#,
    },
    Case {
        name: "cov_fuzz",
        expand: true,
        src: r#"
            #[vcheck]
            #[vcheck_cov_fuzz]
            fn clamp_sum(a: u8, b: u8) -> (r: u16)
                requires a as u16 + b as u16 <= 400,
                ensures r == a as u16 + b as u16,
            {
                if a > 10 && b > 10 {
                    a as u16 + b as u16
                } else {
                    a as u16 + b as u16
                }
            }
        "#,
    },
    // cov_fuzz on assume_specification is classified external: no instrumented twin.
    Case {
        name: "cov_fuzz_assume_spec_external",
        expand: true,
        src: r#"
            #[vcheck]
            #[vcheck_cov_fuzz]
            pub assume_specification [ u32::checked_add ](x: u32, y: u32) -> (r: Option<u32>)
                ensures
                    r.is_some() ==> r.unwrap() == x + y,
                    r.is_none() ==> x + y > u32::MAX,
            ;
        "#,
    },
    Case {
        name: "assume_spec_wrapper",
        expand: true,
        src: r#"
            #[vcheck(T = u32)]
            pub assume_specification<T> [Vec::<T>::clear] (v: &mut Vec<T>)
                ensures v.deep_view().len() == 0;
        "#,
    },
    Case {
        name: "diag_generic_no_instantiation",
        expand: false,
        src: r#"
            #[vcheck]
            pub assume_specification<T> [Vec::<T>::clear] (v: &mut Vec<T>)
                ensures v.deep_view().len() == 0;
        "#,
    },
    Case {
        name: "inline_assert",
        expand: true,
        src: r#"
            fn checked_add(a: u16, b: u16) -> (r: u32)
                ensures r == a as u32 + b as u32,
            {
                let r = a as u32 + b as u32;
                #[vcheck]
                assert(r >= a as u32);
                r
            }
        "#,
    },
];

fn folded_engine_blocks(items: &[verus_syn::Item]) -> Vec<TokenStream> {
    use quote::ToTokens;
    let mut blocks = Vec::new();
    for item in items {
        if let verus_syn::Item::Macro(m) = item {
            let last = m.mac.path.segments.last().map(|s| s.ident.to_string());
            if matches!(
                last.as_deref(),
                Some("verus_spec_check_unverified" | "verus_spec_check_verified")
            ) {
                blocks.push(m.mac.tokens.clone());
            }
        } else {
            // Nested folded blocks are not expected; the pass emits at top level.
            let _ = item.to_token_stream();
        }
    }
    blocks
}

/// One #[test] in fixed order: the harness-module counter is process-global.
#[test]
fn expansion_snapshots() {
    let mut failures: Vec<String> = Vec::new();

    for case in CASES {
        let mut items = parse_items(case.src);
        verus_spec_check_engine::vcheck_provide_preprocess(&mut items);

        use quote::ToTokens;
        let mut folded = TokenStream::new();
        for item in &items {
            item.to_tokens(&mut folded);
        }
        let rendered = normalize(&pretty(&folded));
        if let Err(e) = check_snapshot(&format!("{}.preprocess", case.name), &rendered) {
            failures.push(e);
        }

        if case.expand {
            for (i, block) in folded_engine_blocks(&items).into_iter().enumerate() {
                let expanded = verus_spec_check_engine::expand_verus_spec_check(block, /*verified=*/ false);
                let rendered = normalize(&pretty(&expanded));
                let suffix = if i == 0 {
                    String::new()
                } else {
                    format!("_{i}")
                };
                if let Err(e) = check_snapshot(&format!("{}.expand{suffix}", case.name), &rendered)
                {
                    failures.push(e);
                }
            }
        }
    }

    if !failures.is_empty() {
        panic!(
            "{} snapshot(s) failed:\n\n{}",
            failures.len(),
            failures.join("\n\n")
        );
    }
}
