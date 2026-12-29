// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Programs that detect a feature such as AVX-512F twice.
//! `ci/guard_mutation/extract_ir.toml` names these tests.

use super::*;
use crate::ir::{X86Feature, asks_twice};

const RET: Terminator = Terminator::Ret;

fn detect(avx512f: bool, target: u32) -> Terminator {
    ask(if avx512f { X86Feature::Avx512f } else { X86Feature::Avx2 }, target)
}

fn ask(feature: X86Feature, target: u32) -> Terminator {
    Terminator::CoreCall {
        op: CoreCallOp::X86Detect { feature },
        args: vec![],
        dst: place(0, vec![]),
        target: Some(target),
        unwind: UnwindAction::Continue,
    }
}

fn branch(no: u32, yes: u32) -> Terminator {
    let operand = Operand::Copy { local: 0 };
    Terminator::SwitchInt { operand, targets: vec![(0, no)], otherwise: yes }
}

/// Every terminator that can call body `callee`, which unwinds to `cleanup`.
fn calls(callee: usize, target: u32, cleanup: u32) -> [Terminator; 5] {
    let (args, dst, target) = (vec![], 0, Some(target));
    let unwind = UnwindAction::Cleanup { block: cleanup };
    let (via, func) = (CallVia::RefPartialEq { negate: false }, Operand::Copy { local: 0 });
    [
        Terminator::Call { callee, args: args.clone(), dst, target, unwind },
        Terminator::CallNe { eq_callee: callee, args: args.clone(), dst, target, unwind },
        Terminator::CallVia { via, callee, args: args.clone(), dst, target, unwind },
        Terminator::VtableCall {
            trait_id: 0,
            slot_idx: 0,
            args: args.clone(),
            dst,
            target,
            unwind,
        },
        Terminator::CallIndirect { abi: AbiKind::Rust, func, args, dst, target, unwind },
    ]
}

/// The index of the body that is found in a program. Each body is given by the
/// terminators of its blocks.
fn found(program: &[&[Terminator]]) -> Option<usize> {
    let block = |terminator| Block { statements: vec![], terminator, cleanup: false };
    let bodies: Vec<Body> = program
        .iter()
        .enumerate()
        .map(|(i, terminators)| {
            let locals = vec![Ty::Bool];
            let mut body =
                Body::try_new(0, false, locals, vec![block(RET)], i.to_string()).unwrap();
            body.blocks = terminators.iter().cloned().map(block).collect();
            body
        })
        .collect();
    asks_twice(&bodies).map(|(body, _)| body.identity().parse().unwrap())
}

/// The features whose detectors read whether the operating system saves the
/// registers of AVX-512, AMX or APX. One that is not listed here has the same
/// answer on every thread.
#[test]
fn every_feature_with_registers_that_macos_enables_later_counts() {
    let late = "amx-avx512 amx-bf16 amx-complex amx-fp8 amx-fp16 amx-int8 amx-movrs amx-tf32 \
                amx-tile apxf avx10.1 avx10.2 avx512bf16 avx512bitalg avx512bw avx512cd avx512dq \
                avx512f avx512fp16 avx512ifma avx512vbmi avx512vbmi2 avx512vl avx512vnni \
                avx512vp2intersect avx512vpopcntdq avx512er avx512pf";
    let found_twice = |&feature: &X86Feature| {
        found(&[&[ask(feature, 1), ask(feature, 2), RET]]).is_some()
    };
    let twice: Vec<_> = X86Feature::ALL.iter().copied().filter(found_twice).collect();
    let names: Vec<_> = twice.iter().map(|feature| feature.as_str()).collect();
    assert_eq!(names, late.split_whitespace().collect::<Vec<_>>());
    // A claim holds for every combination of answers to different questions.
    let all: Vec<_> = twice.iter().zip(1..).map(|(&feature, next)| ask(feature, next)).collect();
    assert_eq!(found(&[&[&all[..], &[RET]].concat()]), None);
}

#[test]
fn iterator_callbacks_can_detect_avx512f_twice_in_one_block() {
    use CallVia::*;
    let callback = |via| Terminator::CallVia {
        via,
        callee: 1,
        args: vec![],
        dst: 0,
        target: Some(1),
        unwind: UnwindAction::Unreachable,
    };
    for via in [
        WindowsAll,
        MappedSum,
        PrefixCount,
        CollectMap,
        ExtendMap,
        PathCollect { mapper: 7, identity: "f".into() },
    ] {
        let caller = [callback(via), RET];
        assert_eq!(found(&[&caller, &[detect(false, 1), RET]]), None);
        assert_eq!(found(&[&caller, &[detect(true, 1), RET]]), Some(0));
    }
    for via in [
        BoolThen,
        BoundMap,
        ResultAndThen,
        ResultInspectErr,
        OptionInsertWith,
        MapNext,
        OptionNoneOr,
        ChainNext { inserted: 2 },
    ] {
        let caller = [callback(via), RET];
        let ask = [detect(true, 1), RET];
        assert_eq!(found(&[&caller, &ask, &ask]), None);
    }
}

#[test]
fn two_avx512f_queries_on_one_path_are_found() {
    assert_eq!(found(&[&[detect(true, 1), RET]]), None);
    assert_eq!(found(&[&[detect(true, 1), detect(true, 2), RET]]), Some(0));
    // Only one of two arms executes.
    assert_eq!(found(&[&[branch(1, 2), detect(true, 3), detect(true, 3), RET]]), None);
    // The second query can follow later, or be the first one again.
    let later =
        [detect(true, 1), branch(3, 2), Terminator::Goto { block: 4 }, RET, detect(true, 3)];
    assert_eq!(found(&[&later]), Some(0));
    assert_eq!(found(&[&[branch(1, 2), detect(true, 0), RET]]), Some(0));
    // The answers about AVX2 are the same everywhere.
    assert_eq!(found(&[&[detect(false, 1), detect(false, 0)]]), None);
    assert_eq!(found(&[&[detect(false, 1), detect(true, 2), detect(false, 3), RET]]), None);
}

#[test]
fn a_call_makes_the_avx512f_queries_of_its_callee() {
    let asks: &[Terminator] = &[detect(true, 1), RET];
    let other: &[Terminator] = &[detect(false, 1), RET];
    for kind in 0..5 {
        let call = |callee, target, cleanup| calls(callee, target, cleanup)[kind].clone();
        let twice = [call(1, 1, 2), call(1, 2, 2), RET];
        assert_eq!(found(&[&twice, asks]), Some(0), "{kind}");
        assert_eq!(found(&[&twice, other]), None, "{kind}");
        // The callee makes the query through another body.
        let forward = [call(2, 1, 1), RET];
        assert_eq!(found(&[&twice, &forward, asks]), Some(0), "{kind}");
        assert_eq!(found(&[&twice, &forward, other]), None, "{kind}");
        // The callee can unwind after its query.
        let unwind = [call(1, 1, 2), RET, detect(true, 1)];
        assert_eq!(found(&[&unwind, asks]), Some(0), "{kind}");
        // Recursion is found only if the caller can also ask.
        assert_eq!(found(&[&[branch(1, 2), call(0, 3, 3), detect(true, 3), RET]]), None, "{kind}");
        assert_eq!(
            found(&[&[branch(1, 2), call(0, 2, 3), detect(true, 3), RET]]),
            Some(0),
            "{kind}"
        );
    }
}
