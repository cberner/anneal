// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri, Lean `decide +kernel`, and opt-in `anneal-mir-eval` probes for
//! calls that capture replaces by the body of the library function.
//!
//! Miri protects the places that a call passes to its callee, so a write to one
//! during the call has undefined behavior. The body that replaces the call has
//! no such protection. In these programs, a closure that the library function
//! calls writes to a local whose value the call was given, or whose value its
//! result replaces. `rustc` passes a temporary in its place, so the write is
//! defined, and capture finds no pointer to a place that the call passes.
//!
//! The last test is about a call with a contract, `sort_unstable_by_key`. The
//! library may move an element without the bytes of its padding or with them,
//! and it leaves a slice of one element as it is.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanMutability, LeanQuery, LegOutcome, ThreeWayDisposition,
        classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, slice_arg,
};

const SOURCE: &str = r#"
    pub struct Moved(u32);

    pub fn write_to_argument() -> u32 {
        let mut given = Some(Moved(1));
        let p = &raw mut given;
        given.map_or(0, move |x| { unsafe { *p = Some(Moved(2)); } x.0 })
    }

    pub fn write_to_destination() -> u32 {
        let mut result = 7;
        let p = &raw mut result;
        result = Some(1).map_or(0, move |x| { unsafe { *p = 9; } x });
        result
    }
"#;

/// The programs of the capture crate, one for each library function whose body
/// it runs.
const METHODS: &str =
    include_str!("../../../../trusted/rustc-capture/src/extract/expand/tests/methods.rs");

/// Those for each iterator of the library.
const ITERATORS: &str =
    include_str!("../../../../trusted/rustc-capture/src/extract/expand/tests/iterators.rs");

/// Check that each of the functions `funcs` of `source`, which have no
/// parameters, returns `expected` in Miri, in Lean, where `lean_test` checks
/// the outcome, and in the evaluator, if the test may run it. If there is no
/// `expected`, check that each has undefined behavior there. If there is one
/// and `lean_test` is `isUb`, the model is stricter than Miri.
fn check_programs(
    source: &str,
    features: &[&str],
    funcs: &[&str],
    expected: Option<&MirValue>,
    lean_test: &str,
) {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-library-call-")
        .tempdir()
        .expect("create library call differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("library_call_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");
    let src_path = cap_dir.join("library_call_v2.rs");
    fs::write(&src_path, source).expect("write library_call_v2.rs");
    let allow: Vec<_> = features.iter().flat_map(|f| ["--allow-unstable-feature", f]).collect();
    let compiled = env.capture_and_compile_with_profile(
        &cap_dir,
        "library_call_v2",
        &src_path,
        funcs,
        2,
        &allow,
    );

    let query = LeanQuery { args: vec![], caller_mem: vec![] };
    let mut lean = format!("{BATCH_LEAN_PREAMBLE}{LEAN_TESTS}\n");
    lean = lean.replace("STEPS", &STEPS.to_string());
    for func in funcs {
        lean.push_str(&format!(
            "theorem case_{func} : {lean_test} (run prog_{func}) = true := by decide +kernel\n"
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "LibraryCallMatrix.lean", &lean);

    let is_ub = lean_test == "isUb";
    let is_stricter = is_ub && expected.is_some();
    let expectation = if expected.is_some() { Expectation::Pass } else { Expectation::Ub };
    let miri_cases: Vec<_> = funcs
        .iter()
        .map(|f| mk_miri_case(f, &src_path, f, expectation, expected.cloned()))
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for library call probes");
    for &func in funcs {
        let miri_leg = observed_to_leg(&miri_outcomes[func]);
        let lean_leg = match expected {
            Some(value) if !is_ub => LegOutcome::Ok(canonical_mir_value(value)),
            _ => LegOutcome::Ub("lean_kernel_ub".into()),
        };
        let body_id = compiled.body_ids_by_fn[func];
        let mirror_leg = env
            .run_mir_eval_steps(&cap_dir, &compiled.capture_json, body_id, &query, STEPS)
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, is_stricter);
        let expected = match env.mir_eval {
            _ if is_stricter => ThreeWayDisposition::ConservativeUb,
            Some(_) => ThreeWayDisposition::Pass3Way,
            None => ThreeWayDisposition::MirrorLag,
        };
        assert!(
            !v.blocks_merge && v.disposition == expected,
            "{func}: miri={miri_leg:?} mirror={mirror_leg:?} verdict={v:?}"
        );
    }
}

/// Enough for every program. [`BATCH_LEAN_PREAMBLE`] stops after fewer.
const STEPS: usize = 4096;

/// What the Lean check needs besides [`BATCH_LEAN_PREAMBLE`].
const LEAN_TESTS: &str = "
private noncomputable def run (p : Program) : Option (StepResult State TerminalOut) :=
  match initStateV2 p { args := [] } with
  | .error k => some (.fault k)
  | .ok s0 => execProgV2 STEPS p s0

private noncomputable def isTrue : Option (StepResult State TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .bool b => b
    | _ => false
  | _ => false
";

#[test]
fn writes_to_places_that_a_library_call_was_given_match_miri_live() {
    let one = MirValue::Int { int_kind: IntKind::U32, bits: 1 };
    let funcs = ["write_to_argument", "write_to_destination"];
    check_programs(SOURCE, &[], &funcs, Some(&one), "isScalar .i32 1");
}

/// Check that each public function of `source` returns `true`. Return the
/// number of unstable features that it needs and that of its public functions.
fn check_all(source: &str) -> (usize, usize) {
    let features: Vec<_> = source
        .lines()
        .filter_map(|line| line.strip_prefix("#![feature(")?.strip_suffix(")]"))
        .flat_map(|features| features.split(", "))
        .collect();
    let names = source.lines().filter_map(|line| line.strip_prefix("pub fn ")?.split('(').next());
    let funcs: Vec<_> = names.collect();
    check_programs(source, &features, &funcs, Some(&MirValue::Bool { value: true }), "isTrue");
    (features.len(), funcs.len())
}

/// Each program calls one function on every variant of its arguments, and says
/// whether the results are those of the documentation.
#[test]
fn library_functions_have_their_documented_results_live() {
    assert_eq!(check_all(METHODS), (6, 76));
}

/// Each program takes items from one iterator in several ways, and says whether
/// they are those of the documentation.
#[test]
fn library_iterators_have_their_documented_items_live() {
    assert_eq!(check_all(ITERATORS), (0, 59));
}

/// An iterator over a slice makes a reference to the next element, so a step
/// has undefined behavior if the elements are gone.
const FREED: &str = r#"
    pub fn next_after_the_elements_are_freed() -> bool {
        let mut v = Vec::new();
        v.push(1u8);
        let elements = unsafe { std::mem::transmute::<&[u8], &'static [u8]>(&v) };
        let mut iter = elements.iter();
        drop(v);
        match iter.next() {
            Some(_) => true,
            None => false,
        }
    }

    pub fn next_after_the_last_element_is_freed() -> bool {
        let mut v = Vec::new();
        v.push(1u8);
        let elements = unsafe { std::mem::transmute::<&[u8], &'static [u8]>(&v) };
        let mut iter = elements.iter();
        let _ = iter.next();
        drop(v);
        match iter.next() {
            Some(_) => false,
            None => true,
        }
    }
"#;

#[test]
fn a_step_of_an_iterator_over_freed_elements_is_undefined_live() {
    check_programs(FREED, &[], &["next_after_the_elements_are_freed"], None, "isUb");
}

/// An iterator that is used up has a reference to zero bytes in the freed
/// memory. Miri accepts a step of it. The model calls the step undefined
/// behavior, as it does each such reference. FIXME(#194): it is none.
#[test]
fn a_step_of_a_used_up_iterator_over_freed_elements_is_undefined_in_the_model_live() {
    let funcs = ["next_after_the_last_element_is_freed"];
    check_programs(FREED, &[], &funcs, Some(&MirValue::Bool { value: true }), "isUb");
}

/// A caller writes the padding of each element, sorts, and reads the padding of
/// element `at`.
const SORT: &str = r#"
    #[repr(C)]
    pub struct Entry { pub key: u8, pub value: u16 }

    #[repr(C)]
    pub struct Row { pub key: u8, pub word: Word }

    /// The last byte is padding, because no field has data in it.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union Word { pub narrow: Narrow, pub byte: u8 }

    #[derive(Clone, Copy)]
    #[repr(C, align(2))]
    pub struct Narrow(pub u8);

    pub fn sort(v: &mut [Entry]) { v.sort_unstable_by_key(|x| x.key) }
    pub fn sort_rows(v: &mut [Row]) { v.sort_unstable_by_key(|x| x.key) }

    fn padding_after<T, const N: usize>(
        sort: fn(&mut [T]), mut v: [T; N], offset: usize, at: usize,
    ) -> u8 {
        let bytes = (&raw mut v).cast::<u8>();
        for i in 0..N {
            unsafe { bytes.add(4 * i + offset).write(7) };
        }
        sort(&mut v);
        unsafe { bytes.add(4 * at + offset).read() }
    }

    const TWO: [Entry; 2] = [Entry { key: 2, value: 3 }, Entry { key: 1, value: 5 }];
    pub fn one() -> u8 { padding_after(sort, [Entry { key: 2, value: 3 }], 1, 0) }
    pub fn first() -> u8 { padding_after(sort, TWO, 1, 0) }
    pub fn second() -> u8 { padding_after(sort, TWO, 1, 1) }

    const ROWS: [Row; 2] = [row(2, 3), row(1, 5)];
    const fn row(key: u8, byte: u8) -> Row { Row { key, word: Word { byte } } }
    pub fn one_row() -> u8 { padding_after(sort_rows, [row(2, 3)], 3, 0) }
    pub fn first_row() -> u8 { padding_after(sort_rows, ROWS, 3, 0) }
    pub fn second_row() -> u8 { padding_after(sort_rows, ROWS, 3, 1) }
    pub fn sorted_rows() -> u8 {
        let mut v = ROWS;
        sort_rows(&mut v);
        unsafe { 16 * v[0].word.byte + v[1].word.byte }
    }
"#;

/// The bytes of some elements. `None` is one without a value.
type Bytes<'a> = &'a [Option<u8>];

/// The function that sorts elements, their bytes before the call, and those
/// after it, if the model has a result.
const SORTS: [(&str, Bytes, Option<Bytes>); 5] = {
    const ONE: Bytes = &[Some(2), Some(7), Some(3), Some(0)];
    const TWO: Bytes = &[Some(2), Some(7), Some(3), Some(0), Some(1), Some(7), Some(5), Some(0)];
    /// Two rows whose last byte is `last`.
    const fn rows((k1, b1): (u8, u8), (k2, b2): (u8, u8), last: Option<u8>) -> [Option<u8>; 8] {
        [Some(k1), None, Some(b1), last, Some(k2), None, Some(b2), last]
    }
    const ROW: Bytes = &[Some(2), None, Some(3), Some(7)];
    const ROWS: Bytes = &rows((2, 3), (1, 5), Some(7));
    const UNWRITTEN: Bytes = &rows((2, 3), (1, 5), None);
    const SORTED: Bytes = &rows((1, 5), (2, 3), None);
    [
        ("sort", ONE, Some(ONE)),
        ("sort", TWO, None),
        ("sort_rows", ROW, Some(ROW)),
        ("sort_rows", ROWS, None),
        ("sort_rows", UNWRITTEN, Some(SORTED)),
    ]
};

/// The library moves some elements by a typed copy, which loses their padding,
/// and others byte by byte. So the model has no result if the padding of one
/// has a value, also in a union. A slice of one element stays as it is.
#[test]
fn a_sort_has_no_result_for_padding_with_a_value_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-library-sort-")
        .tempdir()
        .expect("create library sort differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("library_sort_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");
    let src_path = cap_dir.join("library_sort_v2.rs");
    fs::write(&src_path, SORT).expect("write library_sort_v2.rs");
    let selected = ["sort", "sort_rows"];
    let compiled = env.capture_and_compile_v2(&cap_dir, "library_sort_v2", &src_path, &selected);

    let query = |bytes: Bytes| {
        let byte = |byte: &Option<u8>| match *byte {
            Some(byte) => LeanAllocByte::Init { byte, prov: None },
            None => LeanAllocByte::Uninit,
        };
        LeanQuery {
            args: vec![slice_arg(Some(1), 0, bytes.len() as u64 / 4)],
            caller_mem: vec![LeanAllocation {
                alloc_id: 1,
                align_log2: 1,
                mutability: LeanMutability::Mut,
                bytes: bytes.iter().map(byte).collect(),
                live: true,
            }],
        }
    };
    let mut lean = format!(
        "{BATCH_LEAN_PREAMBLE}\n\
         private def isUnsupported : Option (StepResult State TerminalOut) → Bool\n\
         \x20 | some (.fault .unsupported) => true\n\
         \x20 | _ => false\n\
         /-- Whether the call returns and leaves `bytes` in the memory of its caller. -/\n\
         private noncomputable def leaves (bytes : List (Option UInt8)) :\n\
         \x20   Option (StepResult State TerminalOut) → Bool\n\
         \x20 | some (.done (.returned out)) =>\n\
         \x20   match out.callerMem.allocations with\n\
         \x20   | [a] => sameAllocBytesV2 a.bytes (bytes.map fun\n\
         \x20     | some b => .init b none\n\
         \x20     | none => .uninit)\n\
         \x20   | _ => false\n\
         \x20 | _ => false\n"
    );
    for (i, (func, before, after)) in SORTS.iter().enumerate() {
        let check = match after {
            Some(after) => {
                let byte = |b: &Option<u8>| b.map_or("none".to_owned(), |b| format!("some {b}"));
                format!("leaves [{}]", after.iter().map(byte).collect::<Vec<_>>().join(", "))
            }
            None => "isUnsupported".to_owned(),
        };
        let query = render_lean_query_literal(&query(before));
        lean.push_str(&format!(
            "theorem case_{i} : {check} (runCase prog_{func} {query}) = true := by decide +kernel\n"
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "LibrarySortMatrix.lean", &lean);
    for (func, before, after) in SORTS {
        let body_id = compiled.body_ids_by_fn[func];
        let leg = env.run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &query(before));
        match (leg, after) {
            (None, _) => assert!(env.mir_eval.is_none()),
            (Some(LegOutcome::Unsupported(_)), None) | (Some(LegOutcome::Ok(_)), Some(_)) => {}
            (Some(leg), _) => panic!("{func} {before:?}: {leg:?}"),
        }
    }

    // The sort moves the element that ends up second byte by byte, and the
    // other one by a typed copy. So the padding of the first is gone, and to
    // read it is undefined.
    let value = |bits: u8| MirValue::Int { int_kind: IntKind::U8, bits: bits.into() };
    let cases = [
        ("one", Some(7)),
        ("first", None),
        ("second", Some(7)),
        ("one_row", Some(7)),
        ("first_row", None),
        ("second_row", Some(7)),
        ("sorted_rows", Some(0x53)),
    ];
    let miri_cases = cases.map(|(func, result)| {
        let expected = if result.is_some() { Expectation::Pass } else { Expectation::Ub };
        mk_miri_case(func, &src_path, func, expected, result.map(value))
    });
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for library sort probes");
    for (func, result) in cases {
        let expected = result.map(|bits| canonical_mir_value(&value(bits)));
        match observed_to_leg(&miri_outcomes[func]) {
            LegOutcome::Ok(got) => assert_eq!(Some(got), expected, "{func}"),
            LegOutcome::Ub(_) if expected.is_none() => {}
            leg => panic!("{func}: {leg:?}"),
        }
    }
}
