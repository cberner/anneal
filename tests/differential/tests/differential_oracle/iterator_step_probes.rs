// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri, Lean `decide +kernel`, and opt-in `anneal-mir-eval` probes for
//! the steps of iterators over `&mut [T]`, whose items are exclusive references
//! (`CoreCallOp::{SliceNext, Iterator}`).
//!
//! Each function writes through the items and returns what the arrays hold
//! afterwards, so an item that is missing, repeated, or out of order changes
//! the result. There is one function for each iterator that can hold a
//! `&mut [T]` and for each end of it, and `lent` passes an iterator by
//! reference next to another exclusive reference.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val,
};

/// Defines the probe functions twice from one source: as the text of the
/// captured Profile v2 crate and the live Miri crate, and as the module
/// `host`, whose results are the expected outcomes.
macro_rules! probe_defs {
    ($($item:item)*) => {
        const ITERATOR_STEP_DEFS: &str = stringify!($($item)*);

        mod host {
            $($item)*
        }
    };
}

probe_defs! {
    fn digits(buf: [u8; 3]) -> u64 {
        (buf[0] as u64) << 16 | (buf[1] as u64) << 8 | buf[2] as u64
    }

    pub fn each(n: usize) -> u64 {
        let mut buf = [1u8, 2, 3];
        for x in buf[0..n].iter_mut() {
            *x = *x << 4;
        }
        digits(buf)
    }

    pub fn ends(n: usize) -> u64 {
        let mut buf = [1u8, 2, 3];
        let mut iter = buf[0..n].iter_mut();
        if let Some(x) = iter.next_back() {
            *x = 7;
        }
        if let Some(x) = iter.next() {
            *x = 8;
        }
        if let Some(x) = iter.next_back() {
            *x = 9;
        }
        digits(buf)
    }

    pub fn nth(n: usize) -> u64 {
        let mut buf = [1u8, 2, 3];
        if let Some(x) = buf.iter_mut().nth(n) {
            *x = 7;
        }
        digits(buf)
    }

    pub fn counted(n: usize) -> u64 {
        let mut buf = [1u8, 2, 3];
        for (i, x) in buf[0..n].iter_mut().enumerate() {
            *x = *x << 4 | i as u8;
        }
        digits(buf)
    }

    pub fn paired(n: usize) -> u64 {
        let mut a = [1u8, 2, 3];
        let mut b = [4u8, 5, 6];
        for (x, y) in a[0..n].iter_mut().zip(b.iter_mut()) {
            *x = *x << 4 | *y;
            *y = 0;
        }
        digits(a) << 24 | digits(b)
    }

    pub fn tripled(n: usize) -> u64 {
        let mut a = [1u8, 2, 3];
        let mut b = [4u8, 5, 6];
        let c = [7u8, 8, 9];
        for ((x, y), z) in a[0..n].iter_mut().zip(b.iter_mut()).zip(c.iter()) {
            *x = *x << 4 | *z;
            *y = 0;
        }
        digits(a) << 24 | digits(b)
    }

    fn take(iter: &mut core::slice::IterMut<'_, u8>, from: &mut u8) {
        if let Some(x) = iter.next() {
            *x = *from;
            *from = 0;
        }
    }

    pub fn lent(n: usize) -> u64 {
        let mut buf = [1u8, 2, 3];
        let mut from = 7u8;
        take(&mut buf[0..n].iter_mut(), &mut from);
        digits(buf) << 8 | from as u64
    }
}

/// A probe function together with the host's build of it.
struct Func {
    name: &'static str,
    run: fn(usize) -> u64,
    /// The arguments to probe, `0..args`.
    args: usize,
}

const FUNCS: [Func; 7] = [
    Func { name: "each", run: host::each, args: 4 },
    Func { name: "ends", run: host::ends, args: 4 },
    Func { name: "nth", run: host::nth, args: 4 },
    Func { name: "counted", run: host::counted, args: 3 },
    Func { name: "paired", run: host::paired, args: 3 },
    Func { name: "tripled", run: host::tripled, args: 3 },
    Func { name: "lent", run: host::lent, args: 2 },
];

#[test]
fn mutable_iterator_steps_pass_live() {
    // The host results pin which elements the items were.
    for (run, arg, expected) in [
        (host::each as fn(usize) -> u64, 2, 0x10_2003),
        (host::ends, 1, 0x07_0203),
        (host::ends, 3, 0x08_0907),
        (host::nth, 1, 0x01_0703),
        (host::nth, 3, 0x01_0203),
        (host::counted, 2, 0x10_2103),
        (host::paired, 2, 0x14_2503_0000_06),
        (host::tripled, 2, 0x17_2803_0000_06),
        (host::lent, 0, 0x0102_0307),
        (host::lent, 1, 0x0702_0300),
    ] {
        assert_eq!(run(arg), expected);
    }

    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-iterator-step-")
        .tempdir()
        .expect("create iterator step differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("iterator_step_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");
    let src_path = cap_dir.join("iterator_step_v2.rs");
    fs::write(&src_path, ITERATOR_STEP_DEFS).expect("write iterator_step_v2.rs");
    let selected = FUNCS.map(|f| f.name);
    let compiled = env.capture_and_compile_v2(&cap_dir, "iterator_step_v2", &src_path, &selected);

    let probes: Vec<_> = FUNCS.iter().flat_map(|f| (0..f.args).map(move |arg| (f, arg))).collect();
    let id = |f: &Func, arg: usize| format!("{}_{arg}", f.name);
    let query = |arg: usize| LeanQuery {
        args: vec![scalar_val(LeanIntWidth::Isize, arg as u128)],
        caller_mem: vec![],
    };
    let value =
        |f: &Func, arg: usize| MirValue::Int { int_kind: IntKind::U64, bits: (f.run)(arg).into() };

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    let mut miri_src = ITERATOR_STEP_DEFS.to_owned();
    for &(f, arg) in &probes {
        let (id, name) = (id(f, arg), f.name);
        batch_lean.push_str(&format!(
            "theorem case_{id} : isScalar .i64 {} (runCase prog_{name} {}) = true := \
             by decide +kernel\n",
            (f.run)(arg),
            render_lean_query_literal(&query(arg)),
        ));
        miri_src.push_str(&format!(
            "\npub fn miri_{id}() -> u64 {{ {name}(core::hint::black_box({arg})) }}\n"
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "IteratorStepMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("iterator_step_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|&(f, arg)| {
            let id = id(f, arg);
            let entry = format!("miri_{id}");
            mk_miri_case(&id, &miri_src_path, &entry, Expectation::Pass, Some(value(f, arg)))
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for iterator step probes");

    for &(f, arg) in &probes {
        let id = id(f, arg);
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&value(f, arg)));
        let miri_leg = observed_to_leg(&miri_outcomes[id.as_str()]);
        let body_id = compiled.body_ids_by_fn[f.name];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &query(arg))
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        let expected = if env.mir_eval.is_some() {
            ThreeWayDisposition::Pass3Way
        } else {
            ThreeWayDisposition::MirrorLag
        };
        assert!(
            !v.blocks_merge && v.disposition == expected,
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?} verdict={v:?}"
        );
    }
}
