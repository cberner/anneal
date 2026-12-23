// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! x86 CPU features and the calls that they permit. The dispatch cases have the
//! names of those in `theory/Anneal/MirSymExec/V2/Canaries/X86.lean`, which
//! asks the same questions of the check that decides.

use X86Feature::{
    Avx, Avx2, Avx10_2, Avx512bw, Avx512f, Bmi1, F16c, Gfni, Kl, Sse2, Sse3, Ssse3, Vaes,
    Vpclmulqdq, Widekl, Xop,
};
use rustc_target::{
    spec::{Target, TargetTuple},
    target_features::Stability,
};

use super::*;
use crate::ir::x86::*;

fn set(features: &[X86Feature]) -> X86Requirement {
    features.iter().copied().collect()
}

/// The table has the features that a function can enable, in the order of the
/// compiler and with what it says that they imply
/// (`compiler/rustc_target/src/target_features.rs:406-537`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). After them it has the ones that
/// only `std_detect` knows.
#[test]
fn table_is_the_compilers() {
    let target = Target::expect_builtin(&TargetTuple::from_tuple("x86_64-unknown-linux-gnu"));
    let compiler: Vec<_> = target
        .rust_target_features()
        .iter()
        .filter(|(_, stability, _)| !matches!(stability, Stability::Forbidden { .. }))
        .map(|(name, _, implied)| (*name, implied.to_vec()))
        .collect();
    let ours: Vec<_> = X86Feature::ALL
        .iter()
        .map(|f| (f.as_str(), f.implied().iter().map(|g| g.as_str()).collect::<Vec<_>>()))
        .collect();
    let (known, detected) = ours.split_at(compiler.len());
    assert_eq!(known, compiler);
    let detected_only = ["avx512er", "avx512pf", "mmx", "tsc"].map(|name| (name, vec![]));
    assert_eq!(detected, detected_only);

    for &feature in X86Feature::ALL {
        assert_eq!(X86Feature::from_name(feature.as_str()), Some(feature));
        assert_eq!(X86Feature::from_detector(&feature.lean_ctor()), Some(feature));
        assert!(feature.unchecked().iter().all(|f| feature.implied().contains(f)), "{feature:?}");
        assert!(feature.reports(feature), "{feature:?}");
    }
    for name in ["retpoline-external-thunk", "soft-float", "sse4_1", "AVX2", "neon", ""] {
        assert_eq!(X86Feature::from_name(name), None, "{name}");
    }
    assert_eq!(X86Feature::from_detector("sse4.1"), None);
}

/// A file of the trusted Lean sources. Cargo names the directory at run time.
/// The mutation checks build the crate without them, and run none of the tests
/// that need one.
fn trusted(file: &str) -> String {
    let dir = std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap());
    std::fs::read_to_string(dir.join("../lean/Trusted").join(file)).unwrap()
}

fn after(text: &str, start: &str) -> String {
    text.split_once(start).unwrap_or_else(|| panic!("no {start:?}")).1.to_owned()
}

/// Lean and this crate have the same table.
#[test]
fn table_is_the_one_in_lean() {
    let table = trusted("MirAst/X86.lean");
    let rules = trusted("MirSemantics/X86Dispatch.lean");
    let ctors = after(&table, "inductive X86Feature where\n");
    let ctors: Vec<_> = ctors.split_once("\n\n").unwrap().0.split(['|', ' ', '\n']).collect();
    let ctors: Vec<_> = ctors.into_iter().filter(|word| !word.is_empty()).collect();
    assert_eq!(ctors, X86Feature::ALL.iter().map(|f| f.lean_ctor()).collect::<Vec<_>>());

    // The arms of a Lean function from a feature to a list of features.
    let arms = |text: &str, name: &str| -> Vec<(Vec<String>, Vec<String>)> {
        let start = format!("def {name} : X86Feature → List X86Feature\n");
        let def = after(text, &start);
        let def = def.split("\n\n").next().unwrap();
        let def = def.split_whitespace().collect::<Vec<_>>().join(" ");
        let words = |list: &str| -> Vec<String> {
            let word = |w: &str| w.trim().trim_start_matches('.').to_owned();
            list.split(['|', ',']).map(word).filter(|w| !w.is_empty()).collect()
        };
        def.split(']')
            .filter_map(|arm| arm.split_once("=> ["))
            .map(|(names, list)| (words(names.trim_end()), words(list)))
            .collect()
    };
    let list = |features: &[X86Feature]| -> Vec<String> {
        features.iter().map(|f| f.lean_ctor()).collect()
    };
    let implied = arms(&table, "X86Feature.implied");
    let unchecked = arms(&rules, "x86Unchecked");
    for feature in X86Feature::ALL {
        let of = |arms: &[(Vec<String>, Vec<String>)]| -> Vec<Vec<String>> {
            let has = |names: &[String]| names.contains(&feature.lean_ctor());
            arms.iter().filter(|(names, _)| has(names)).map(|(_, list)| list.clone()).collect()
        };
        assert_eq!(of(&implied), [list(feature.implied())], "{feature:?}");
        let expected = list(feature.unchecked());
        let expected: Vec<_> = (!expected.is_empty()).then_some(expected).into_iter().collect();
        assert_eq!(of(&unchecked), expected, "{feature:?}");
    }
}

/// Lean decides with its own table what every CPU of a target has. Capture
/// checks the session against `CaptureTarget::x86_baseline`.
#[test]
fn the_baselines_agree_with_the_lean_ones() {
    let rules = trusted("MirSemantics/X86Dispatch.lean");
    let table = after(&rules, "def x86Baseline : CaptureTarget → X86Requirement\n");
    let table = table.split("\n\n").next().unwrap().replace('\n', " ");
    let mut rows = std::collections::BTreeMap::new();
    for row in table.split(']').filter(|row| !row.trim().is_empty()) {
        let (targets, features) = row.split_once("=> [").unwrap();
        let word = |w: &str| w.trim().trim_start_matches('.').to_owned();
        let features = features.split(',').map(word).filter(|f| !f.is_empty());
        let features: Vec<_> = features.map(|f| X86Feature::from_detector(&f).unwrap()).collect();
        for target in targets.split('|').map(word).filter(|t| !t.is_empty()) {
            assert!(rows.insert(target.clone(), features.clone()).is_none(), "{target}");
        }
    }
    assert_eq!(rows.len(), CaptureTarget::ALL.len());
    for target in CaptureTarget::ALL {
        let row = &rows[target.lean_ctor()];
        assert_eq!(target.x86_baseline().is_none(), row.is_empty(), "{target:?}");
        let names = x86_closure(row.iter().copied()).into_iter().map(X86Feature::as_str);
        let names: std::collections::BTreeSet<_> = names.collect();
        let baseline = target.x86_baseline().unwrap_or_default();
        assert_eq!(names, baseline.iter().copied().collect(), "{target:?}");
        assert_eq!(target.x86_features().len(), baseline.len(), "{target:?}");
    }
}

#[test]
fn missing_names_what_the_source_says() {
    let target = CaptureTarget::X86_64UnknownLinuxGnu.x86_features();
    let has = |features: &[X86Feature]| x86_closure(target.iter().chain(features).copied());
    for (available, required, missing) in [
        (&[][..], &[][..], None),
        (&[], &[Sse2], None),
        (&[], &[Avx2], Some(Avx2)),
        (&[Avx], &[Avx2], Some(Avx2)),
        (&[Avx512bw], &[Avx2, Avx512f], None),
        (&[Avx512f], &[Avx512f, Avx512bw], Some(Avx512bw)),
        (&[Avx2], &[Avx2, Bmi1], Some(Bmi1)),
    ] {
        assert_eq!(x86_missing(&has(available), &set(required)), missing, "{required:?}");
    }
}

fn block(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}

fn ask_into(feature: X86Feature, local: u32, next: u32, unwind: UnwindAction) -> Block {
    let op = CoreCallOp::X86Detect { feature };
    let dst = Place { local, projection: vec![] };
    block(vec![], Terminator::CoreCall { op, args: vec![], dst, target: Some(next), unwind })
}

/// Ask the detector for `feature` and continue in block `next` with the answer
/// in local 2.
fn ask(feature: X86Feature, next: u32) -> Block {
    ask_into(feature, 2, next, UnwindAction::Continue)
}

/// Continue in block `yes` if `local` holds `true`, else in block `no`.
fn test(statements: Vec<Statement>, local: u32, no: u32, yes: u32) -> Block {
    let operand = Operand::Move { local };
    block(statements, Terminator::SwitchInt { operand, targets: vec![(0, no)], otherwise: yes })
}

/// Switch on the argument, which nothing is known about.
fn unknown(zero: u32, other: u32) -> Block {
    let operand = Operand::Copy { local: 1 };
    block(vec![], Terminator::SwitchInt { operand, targets: vec![(0, zero)], otherwise: other })
}

/// Call body 1, the only one that can need a feature.
fn enter(next: u32) -> Block {
    let args = vec![Operand::Copy { local: 1 }];
    let unwind = UnwindAction::Continue;
    block(vec![], Terminator::Call { callee: 1, args, dst: 0, target: Some(next), unwind })
}

fn skip(statements: Vec<Statement>, block: u32) -> Block {
    Block { statements, terminator: Terminator::Goto { block }, cleanup: false }
}

fn leave() -> Block {
    block(vec![], Terminator::Ret)
}

fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, value }
}

fn flag(value: bool) -> Rvalue {
    let lit = ConstLit::Scalar { bits: value.into() };
    Rvalue::Use { operand: Operand::Constant { ty: Ty::Bool, lit }, with_retag: true }
}

/// `return x;`
fn copy_arg() -> Statement {
    assign(0, Rvalue::Use { operand: Operand::Copy { local: 1 }, with_retag: true })
}

/// Whether `bodies` form a program that is built with `build`.
fn program(build: Option<X86Feature>, bodies: Vec<Body>) -> Result<(), String> {
    Program::try_new_with_options_mode_and_vtables(
        Scope::Crate { excluded_traits: std::collections::BTreeSet::new() },
        false,
        PanicStrategy::Unwind,
        false,
        CaptureTarget::X86_64UnknownLinuxGnu,
        build,
        AliasingMode::NoAliasingV2,
        bodies,
        vec![],
    )
    .map(drop)
}

/// Whether a body with these blocks may call a function that needs `needs`.
fn check(
    build: Option<X86Feature>,
    needs: &[X86Feature],
    mut blocks: Vec<Block>,
) -> Result<(), String> {
    let u8 = u8_ty();
    // Profile v2 refuses a body with both a reference and a raw pointer.
    let is_raw = blocks.iter().flat_map(|bb| &bb.statements).any(|statement| {
        matches!(statement, Statement::Assign { value: Rvalue::AddressOf { .. }, .. })
    });
    let (mutability, pointee) = (Mutability::Mut, Box::new(Ty::Bool));
    let pointer =
        if is_raw { Ty::RawPtr { mutability, pointee } } else { Ty::Ref { mutability, pointee } };
    let locals = vec![u8.clone(), u8.clone(), Ty::Bool, Ty::Bool, Ty::Bool, pointer];
    // Leave no local without a value, whichever way control takes.
    blocks[0].statements.insert(0, copy_arg());
    let caller = Body::try_new(1, false, locals, blocks, "rust-path-v1::caller".into())?;
    let mut leaf = Body::try_new(
        1,
        false,
        vec![u8.clone(), u8],
        vec![block(vec![copy_arg()], Terminator::Ret)],
        "rust-path-v1::fast".into(),
    )?;
    leaf.target_feature = set(needs);
    program(build, vec![caller, leaf])
}

fn accept(needs: &[X86Feature], blocks: Vec<Block>) {
    check(None, needs, blocks).unwrap_or_else(|e| panic!("{needs:?}: {e}"));
}

fn refuse(needs: &[X86Feature], blocks: Vec<Block>, missing: &str) {
    let err = check(None, needs, blocks).expect_err(missing);
    assert_eq!(
        err,
        format!(
            "rust-path-v1::caller does not establish target-feature {missing} for \
             rust-path-v1::fast"
        )
    );
}

/// `if is_x86_feature_detected!(feature) { fast(x) } else { x }`
fn guard(feature: X86Feature) -> Vec<Block> {
    vec![ask(feature, 1), test(vec![], 2, 3, 2), enter(4), skip(vec![], 4), leave()]
}

/// Only the detectors for features that the callee needs count, although
/// `avx512f` implies `avx2`.
#[test]
fn wrong_feature() {
    accept(&[Avx2], guard(Avx2));
    refuse(&[Avx2], guard(Avx512f), "avx2");
    refuse(&[Avx512f], guard(Avx512bw), "avx512f");
    refuse(&[Ssse3], guard(Avx2), "ssse3");
}

#[test]
fn a_report_covers_what_the_feature_implies() {
    accept(&[Avx512bw], guard(Avx512bw));
    accept(&[Avx2, Avx512f, Avx512bw], guard(Avx512bw));
    refuse(&[Avx512bw], guard(Avx512f), "avx512bw");
    refuse(&[Avx2], guard(Ssse3), "avx2");
    refuse(&[Gfni], guard(Avx512bw), "gfni");
    refuse(&[Avx2, Bmi1], guard(Avx2), "bmi1");
    // Every x86_64 CPU has SSE2, so that needs no report.
    accept(&[Sse2], vec![enter(1), leave()]);
    refuse(&[Sse3], vec![enter(1), leave()], "sse3");
}

#[test]
fn unchecked_implications_need_their_own_report() {
    for (feature, unchecked) in [
        (F16c, "avx"),
        (Vpclmulqdq, "avx"),
        (Vaes, "avx"),
        (Xop, "avx"),
        (Avx10_2, "avxvnniint16"),
        (Widekl, "kl"),
    ] {
        refuse(&[feature], guard(feature), unchecked);
    }
    refuse(&[Kl], guard(Widekl), "kl");
    accept(
        &[F16c],
        vec![
            ask(Avx, 1),
            test(vec![], 2, 5, 2),
            ask(F16c, 3),
            test(vec![], 2, 5, 4),
            enter(5),
            leave(),
        ],
    );
}

/// `if detector() { x != x }`, where the comparison calls a function that needs
/// AVX2. Such a call must be covered without the detector.
#[test]
fn only_direct_calls_rely_on_detectors() {
    let reference = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair_ty()) };
    let mut blocks = guard(Avx2);
    blocks[2].terminator = Terminator::CallNe {
        eq_callee: 1,
        args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 1 }],
        dst: 0,
        target: Some(4),
        unwind: UnwindAction::Continue,
    };
    blocks[3].statements.push(assign(0, flag(false)));
    let locals = vec![Ty::Bool, reference.clone(), Ty::Bool];
    let caller = Body::try_new(1, false, locals, blocks, "rust-path-v1::caller".into()).unwrap();
    let mut eq = Body::try_new(
        2,
        false,
        vec![Ty::Bool, reference.clone(), reference],
        vec![block(vec![assign(0, flag(true))], Terminator::Ret)],
        "rust-path-v1::fast".into(),
    )
    .unwrap();
    eq.target_feature = set(&[Avx2]);
    let err = program(None, vec![caller.clone(), eq.clone()]).unwrap_err();
    assert!(err.contains("does not establish target-feature avx2"), "{err}");
    program(Some(Avx2), vec![caller, eq]).unwrap();
}

/// `if a() && b()`, or `if a() || b()` if a missing report leads to the call.
#[test]
fn conjunction() {
    let both = |missing| {
        vec![
            ask(Avx2, 1),
            test(vec![], 2, missing, 2),
            ask(Bmi1, 3),
            test(vec![], 2, 5, 4),
            enter(5),
            leave(),
        ]
    };
    accept(&[Avx2, Bmi1], both(5));
    refuse(&[Avx2, Bmi1], both(4), "avx2");
    refuse(&[Bmi1], both(4), "bmi1");
}

/// `let both = a() && b(); if both { .. }`
#[test]
fn let_bound() {
    let remembered = |other| {
        vec![
            ask(Avx2, 1),
            test(vec![], 2, 4, 2),
            ask_into(Bmi1, 3, 3, UnwindAction::Continue),
            test(vec![], 3, 4, 5),
            skip(vec![assign(4, flag(other))], 6),
            skip(vec![assign(4, flag(true))], 6),
            test(vec![], 4, 8, 7),
            enter(8),
            leave(),
        ]
    };
    accept(&[Avx2, Bmi1], remembered(false));
    refuse(&[Avx2, Bmi1], remembered(true), "avx2");
}

#[test]
fn in_loop() {
    let looped =
        |missing| vec![ask(Avx2, 1), test(vec![], 2, missing, 2), enter(3), unknown(4, 2), leave()];
    accept(&[Avx2], looped(4));
    refuse(&[Avx2], looped(3), "avx2");
}

/// A way without the detector leads to a block that does not exist. The search
/// does not skip that, so it does not vouch for the call. No body has such a
/// block that passed the checks of `Body::try_new`.
#[test]
fn missing_block() {
    let mut blocks = guard(Avx2);
    blocks[0].statements.push(copy_arg());
    let locals = vec![u8_ty(), u8_ty(), Ty::Bool];
    let mut body = Body::try_new(1, false, locals, blocks, "rust-path-v1::f".into()).unwrap();
    let missing = |body: &Body| {
        let target = CaptureTarget::X86_64UnknownLinuxGnu;
        CpuFacts::new(body, target, None).missing(&set(&[Avx2]), Some(2))
    };
    assert_eq!(missing(&body), None);
    body.blocks.pop();
    assert_eq!(missing(&body), Some(Avx2));
}

#[test]
fn bypass() {
    // The function starts with the call.
    refuse(&[Avx2], vec![enter(1), leave()], "avx2");
    // The detector unwinds to it. A cleanup block cannot return, so it resumes.
    let mut unwinding = guard(Avx2);
    unwinding[0] = ask_into(Avx2, 2, 1, UnwindAction::Cleanup { block: 5 });
    let mut call = enter(6);
    call.cleanup = true;
    if let Terminator::Call { unwind, .. } = &mut call.terminator {
        *unwind = UnwindAction::Terminate { reason: UnwindTerminateReason::InCleanup };
    }
    let mut resume = block(vec![], Terminator::UnwindResume);
    resume.cleanup = true;
    unwinding.extend([call, resume]);
    refuse(&[Avx2], unwinding.clone(), "avx2");
    // An assertion before the detector does.
    unwinding[0] = block(
        vec![assign(2, flag(true))],
        Terminator::Assert {
            cond: Operand::Copy { local: 2 },
            expected: true,
            msg: AssertKind::BoundsCheck,
            target: 7,
            unwind: UnwindAction::Cleanup { block: 5 },
        },
    );
    unwinding.push(ask(Avx2, 1));
    refuse(&[Avx2], unwinding, "avx2");
    // One arm of a switch leads to it.
    let mut arms = unknown(3, 1);
    if let Terminator::SwitchInt { targets, .. } = &mut arms.terminator {
        targets.push((1, 4));
    }
    refuse(&[Avx2], vec![arms, ask(Avx2, 2), test(vec![], 2, 4, 3), enter(4), leave()], "avx2");
    // One way to the switch goes around the detector.
    refuse(
        &[Avx2],
        vec![ask(Bmi1, 1), unknown(2, 3), ask(Avx2, 3), test(vec![], 2, 5, 4), enter(5), leave()],
        "avx2",
    );
    // Nothing enters the last block.
    accept(&[Avx2], [guard(Avx2), vec![skip(vec![], 2)]].concat());
}

#[test]
fn changed_flag() {
    let with = |statements| vec![ask(Avx2, 1), test(statements, 2, 3, 2), enter(3), leave()];
    accept(&[Avx2], with(vec![assign(3, flag(true))]));
    refuse(&[Avx2], with(vec![assign(2, flag(true))]), "avx2");
    let place = |local, projection| Place { local, projection };
    let mutability = Mutability::Mut;
    for borrow in [
        Rvalue::Ref { mutability, place: place(2, vec![]) },
        Rvalue::AddressOf { mutability, place: place(2, vec![]) },
    ] {
        let target = place(5, vec![PlaceElem::Deref]);
        let write = Statement::AssignPlace { place: target, value: flag(true) };
        refuse(&[Avx2], with(vec![assign(5, borrow.clone()), write]), "avx2");
        // Another function, here the same one, can write through a pointer.
        let mut lent = enter(2);
        lent.statements.push(assign(5, borrow.clone()));
        let mut blocks = vec![ask(Avx2, 1), lent, test(vec![], 2, 4, 3), enter(4), leave()];
        if let Terminator::Call { callee, .. } = &mut blocks[1].terminator {
            *callee = 0;
        }
        refuse(&[Avx2], blocks, "avx2");
        // A borrow alone changes nothing.
        accept(&[Avx2], with(vec![assign(5, borrow)]));
    }
    refuse(
        &[Avx2],
        vec![ask(Avx2, 1), ask(Bmi1, 2), test(vec![], 2, 4, 3), enter(4), leave()],
        "avx2",
    );
}

/// Two paths join before the switch.
#[test]
fn merge() {
    let merged = |first, second| {
        vec![
            unknown(1, 2),
            skip(vec![assign(2, flag(first))], 3),
            skip(vec![assign(2, flag(second))], 3),
            test(vec![], 2, 5, 4),
            enter(5),
            leave(),
        ]
    };
    accept(&[Avx2], merged(false, false));
    refuse(&[Avx2], merged(false, true), "avx2");
    refuse(&[Avx2], merged(true, false), "avx2");
}

/// `if { cfg!(..) || detector() } { .. }` in a build without the feature.
#[test]
fn join() {
    let joined = |known, back| {
        vec![
            test(vec![assign(3, flag(known))], 3, 2, 1),
            skip(vec![assign(2, flag(true))], 3),
            ask(Avx2, 3),
            test(vec![Statement::StorageDead { local: 3 }], 2, back, 4),
            enter(5),
            leave(),
        ]
    };
    accept(&[Avx2], joined(false, 5));
    refuse(&[Avx2], joined(true, 5), "avx2");
    refuse(&[Avx2], joined(false, 1), "avx2");
    // Only a build with the feature has the constant `true`.
    check(Some(Avx2), &[Avx2], joined(true, 5)).unwrap();
}
