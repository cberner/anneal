// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Execute page offset calculations through the captured Tree Borrows MIR.
//! Compare returned indices with Miri and require a real abort on panic.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{LeanIntWidth, LeanQuery, LegOutcome},
    verdict::{Expectation, ExpectedMiriOutcome, IntKind, MirValue, ObservedOutcome},
};

use super::{
    prov_scalar_and_ptr_splice_probes::{
        LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg, render_lean_query_literal,
        scalar_val,
    },
    slice_raw_parts_tb_probes::BATCH_TB_LEAN_PREAMBLE,
};

const INDEX_SRC: &str = r#"
pub fn offsets(start: usize, end: usize, present: usize) -> usize {
    let pair = if present == 0 { None } else { Some((start, end)) };
    let len = pair.map(|(a, b)| b - a).unwrap_or_default();
    let value = if present == 0 { None } else { Some(start) };
    let mut result = value.unwrap_or(7) + len;
    for i in start..end {
        result += i;
    }
    result
}

pub fn conditional(i: usize) -> usize {
    let v = if i == 0 { None } else { Some(i) };
    v.map(|_| -> usize { panic!() }).unwrap_or(42)
}

pub fn make_pair(i: usize) -> usize {
    let v = if i == 0 { None } else { Some(i) };
    let (a, b) = v.map(|n| (n, n + 1)).unwrap_or((8, 3));
    10 * a + b
}

pub fn pair_default() -> usize {
    let p: Option<(usize, usize)> = None;
    let (a, b) = p.unwrap_or_default();
    a + b
}

pub fn eager(i: usize) -> usize {
    Some(7usize).unwrap_or(i - 1)
}

fn read_offset(page: &[u8], i: usize) -> Option<usize> {
    use std::convert::TryInto;
    let bytes = page.get(i..i + 4)?;
    Some(u32::from_le_bytes(bytes.try_into().unwrap()) as usize)
}

pub fn lookup(i: usize) -> usize {
    let page = [9u8, 1, 2, 0, 0];
    let offset = read_offset(&page, i);
    if offset.is_some() {
        offset.unwrap()
    } else {
        assert!(offset.is_none());
        7
    }
}
"#;

#[test]
fn tree_borrows_page_indices_match_miri_live() {
    let env = LiveV2Env::prepare();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().canonicalize().unwrap();
    let src = dir.join("indices.rs");
    fs::write(&src, INDEX_SRC).unwrap();
    let compiled = env.capture_and_compile_with_profile(
        &dir,
        "indices",
        &src,
        &["offsets", "conditional", "make_pair", "pair_default", "lookup", "eager"],
        3,
        &["--experimental-tree-borrows", "--overflow-checks"],
    );
    let mut lean = format!(
        "{BATCH_TB_LEAN_PREAMBLE}\n\
        private def aborted : Option (StepResult StateTb TerminalOut) → Bool\n\
        | some (.done (.aborted _)) => true\n\
        | _ => false\n"
    );
    let wrappers = dir.join("wrappers.rs");
    let mut rust = INDEX_SRC.to_owned();
    let mut cases = Vec::new();
    let mut expected = Vec::new();
    for (id, f, args, result) in [
        ("several", "offsets", &[2, 5, 1][..], Some(14)),
        ("one", "offsets", &[2, 3, 1], Some(5)),
        ("empty", "offsets", &[4, 4, 1], Some(4)),
        ("reversed", "offsets", &[5, 2, 0], Some(7)),
        ("absent", "offsets", &[1, 3, 0], Some(10)),
        ("underflow", "offsets", &[5, 2, 1], None),
        ("skip_call", "conditional", &[0], Some(42)),
        ("run_call", "conditional", &[1], None),
        ("pair_some", "make_pair", &[5], Some(56)),
        ("pair_none", "make_pair", &[0], Some(83)),
        ("zeros", "pair_default", &[], Some(0)),
        ("fallback_panics", "eager", &[0], None),
        ("fallback_unused", "eager", &[4], Some(7)),
        ("read", "lookup", &[1], Some(513)),
        ("past_end", "lookup", &[2], Some(7)),
    ] {
        let q = LeanQuery {
            args: args.iter().map(|n| scalar_val(LeanIntWidth::Isize, *n)).collect(),
            caller_mem: vec![],
        };
        let run = format!("(runCaseTb prog_{f} {})", render_lean_query_literal(&q));
        let name = format!("miri_{id}");
        let params = args.iter().map(u128::to_string).collect::<Vec<_>>().join(", ");
        rust.push_str(&format!("pub fn {name}() -> usize {{ {f}({params}) }}\n"));
        let check = if let Some(n) = result {
            let value = MirValue::Int { int_kind: IntKind::Usize, bits: n };
            expected.push((id, LegOutcome::Ok(canonical_mir_value(&value))));
            cases.push(mk_miri_case(id, &wrappers, &name, Expectation::Pass, Some(value)));
            format!("isScalarTb .isize {n} {run}")
        } else {
            // Miri runs with overflow checks off. Compare the explicit
            // callback panic with Miri and pin checked underflow in Lean.
            if f == "conditional" {
                let mut case =
                    mk_miri_case(id, &wrappers, &name, Expectation::UnsupportedControl, None);
                case.expected_miri = Some(ExpectedMiriOutcome::Panic);
                cases.push(case);
            }
            format!("aborted {run}")
        };
        lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&dir, &compiled.lean_path, "Indices.lean", &lean);
    fs::write(&wrappers, rust).unwrap();
    let observed = env.miri_session.run_cases(&cases).unwrap();
    assert!(matches!(observed["run_call"], ObservedOutcome::Panic { .. }), "{observed:?}");
    for (id, value) in expected {
        assert_eq!(observed_to_leg(&observed[id]), value, "{id}");
    }
}
