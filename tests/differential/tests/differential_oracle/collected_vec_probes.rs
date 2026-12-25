// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri and Lean `decide +kernel` probes for the `Vec`s that capture fills
//! with loops of its own, because the library's `from_iter` and `extend` use
//! raw pointers.
//!
//! The capacity of such a `Vec` shows how the library makes room. So a test
//! fails here if a new version of the library grows a `Vec` in other steps, or
//! tells iterators apart in another way.
//!
//! The padding of an element shows how the library moves it. The last test is
//! about the operations that move the elements of a `Vec`.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{LeanIntWidth, LeanQuery, LegOutcome},
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val,
};

const SOURCE: &str = r#"
    const WORDS: [u32; 4] = [1, 2, 3, 4];

    /// The library asks this iterator how many items it has.
    pub fn exact(n: usize) -> Vec<u32> {
        WORDS[0..n].iter().copied().collect()
    }

    /// Nothing says how many items these have, so it makes room for 8 bytes, 4
    /// small items, or 1 large item with the first one.
    pub fn unknown_bytes(n: usize) -> Vec<u8> {
        (1..n as u8).filter(|x| *x != 9).collect()
    }
    pub fn unknown(n: usize) -> Vec<u32> {
        (1..n as u32).filter(|x| *x != 9).collect()
    }
    pub fn unknown_large(n: usize) -> Vec<Large> {
        (1..n as u32).filter_map(|x| Some(Large(x))).collect()
    }
    #[repr(align(2048))]
    pub struct Large(pub u32);

    /// A `Vec` with room for `n` items gets one, and then four at once, or two one
    /// after another.
    pub fn extended(n: usize) -> Vec<u32> {
        let mut v = Vec::with_capacity(n);
        v.push(0);
        v.extend(WORDS.iter().copied());
        v
    }
    pub fn extended_unknown(n: usize) -> Vec<Large> {
        let mut v = Vec::with_capacity(n);
        v.push(Large(0));
        v.extend((1..3).filter_map(|x| Some(Large(x))));
        v
    }

    /// The library copies the bytes of these items.
    pub fn extended_by_refs(n: usize) -> Vec<u32> {
        let mut v = Vec::new();
        v.extend(&WORDS[0..n]);
        v
    }
    pub fn extended_by_vec(n: usize) -> Vec<u32> {
        let mut w = Vec::with_capacity(20);
        for x in WORDS[0..n].iter() {
            w.push(*x);
        }
        let mut v = Vec::new();
        v.extend(w);
        v
    }
"#;

/// Each function, the size of an item, and for some arguments the capacity and
/// the items of the `Vec` that it returns.
const CASES: &[(&str, usize, &[(usize, usize, &[u32])])] = &[
    ("exact", 4, &[(0, 0, &[]), (3, 3, &[1, 2, 3])]),
    ("unknown_bytes", 1, &[(1, 0, &[]), (2, 8, &[1])]),
    ("unknown", 4, &[(2, 4, &[1])]),
    ("unknown_large", 2048, &[(2, 1, &[1])]),
    (
        "extended",
        4,
        &[(0, 8, &[0, 1, 2, 3, 4]), (1, 5, &[0, 1, 2, 3, 4]), (3, 6, &[0, 1, 2, 3, 4])],
    ),
    ("extended_unknown", 2048, &[(1, 4, &[0, 1, 2])]),
    ("extended_by_refs", 4, &[(0, 0, &[]), (2, 4, &[1, 2])]),
    ("extended_by_vec", 4, &[(0, 0, &[]), (2, 4, &[1, 2])]),
];

#[test]
fn collected_and_extended_vecs_have_the_capacity_of_the_library_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-collected-vec-")
        .tempdir()
        .expect("create collected Vec differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("collected_vec_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");
    let src_path = cap_dir.join("collected_vec_v2.rs");
    fs::write(&src_path, SOURCE).expect("write collected_vec_v2.rs");
    let selected: Vec<_> = CASES.iter().map(|case| case.0).collect();
    let compiled = env.capture_and_compile_v2(&cap_dir, "collected_vec_v2", &src_path, &selected);

    let preamble = BATCH_LEAN_PREAMBLE.replace("execProgV2 256 p s0", "execProgV2 4096 p s0");
    let mut lean = format!(
        "{preamble}\n\
         /-- Whether the call returns a `Vec` with this capacity and these items of\n\
         `size` bytes, all of which but the first are 0 or no part of the item. -/\n\
         private noncomputable def isVec (cap size : Nat) (items : List UInt8) :\n\
         \x20   Option (StepResult State TerminalOut) → Bool\n\
         \x20 | some (.done (.returned out)) =>\n\
         \x20   match out.ret with\n\
         \x20   | .vec p c n =>\n\
         \x20     Nat.beq c.toNat cap && Nat.beq n.toNat items.length &&\n\
         \x20       match p.allocId with\n\
         \x20       | none => items.isEmpty\n\
         \x20       | some aid =>\n\
         \x20         match findAllocation aid out.callerMem.allocations with\n\
         \x20         | none => false\n\
         \x20         | some a =>\n\
         \x20           (items.zipIdx.all fun (x, i) =>\n\
         \x20             match a.bytes.drop (i * size) with\n\
         \x20             | .init b _ :: _ => b == x\n\
         \x20             | _ => false)\n\
         \x20   | _ => false\n\
         \x20 | _ => false\n"
    );
    // Miri has the capacity and the items as digits.
    let mut miri_src = SOURCE.to_owned();
    let mut miri_cases = Vec::new();
    for (func, size, results) in CASES {
        for (arg, cap, items) in *results {
            let id = format!("{func}_{arg}");
            let query = LeanQuery {
                args: vec![scalar_val(LeanIntWidth::Isize, *arg as u128)],
                caller_mem: vec![],
            };
            lean.push_str(&format!(
                "theorem case_{id} : isVec {cap} {size} {items:?} (runCase prog_{func} {}) = \
                 true := by decide +kernel\n",
                render_lean_query_literal(&query),
            ));
            let item = if *size == 2048 { "x.0 as u64" } else { "*x as u64" };
            miri_src.push_str(&format!(
                "pub fn miri_{id}() -> u64 {{\n\
                 \x20   let v = {func}(core::hint::black_box({arg}));\n\
                 \x20   v.iter().fold(v.capacity() as u64, |sum, x| sum << 4 | {item})\n\
                 }}\n"
            ));
            let bits = items.iter().fold(*cap as u128, |sum, x| sum << 4 | u128::from(*x));
            miri_cases.push((id, MirValue::Int { int_kind: IntKind::U64, bits }));
        }
    }
    env.check_large_lean_file(&cap_dir, &compiled.lean_path, "CollectedVecMatrix.lean", &lean);

    let miri_src_path = work_dir.join("collected_vec_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    let cases: Vec<_> = miri_cases
        .iter()
        .map(|(id, value)| {
            let entry = format!("miri_{id}");
            mk_miri_case(id, &miri_src_path, &entry, Expectation::Pass, Some(value.clone()))
        })
        .collect();
    let outcomes = env
        .miri_session
        .run_cases(&cases)
        .expect("execute live Miri batch for collected Vec probes");
    for (id, value) in &miri_cases {
        let leg = observed_to_leg(&outcomes[id.as_str()]);
        assert!(
            matches!(&leg, LegOutcome::Ok(v) if *v == canonical_mir_value(value)),
            "{id}: {leg:?}"
        );
    }
}

/// A caller writes the padding of each element of `v` and reads that of the
/// first element of the result. The padding of a `Word` is the byte that no
/// field of the union covers.
const PADDING: &str = r#"
    #[repr(C)]
    #[derive(Clone, Copy)]
    pub struct Entry { pub key: u8, pub value: u16 }

    #[repr(C)]
    #[derive(Clone, Copy)]
    pub union Word { pub entry: Entry, pub key: u8 }

    pub fn drained(v: &mut Vec<Entry>) { v.drain(..1); }
    pub fn collected(v: &mut Vec<Entry>) -> Vec<Entry> { v.iter().copied().collect() }
    pub fn extended(v: &mut Vec<Entry>) -> Vec<Entry> {
        let mut w = Vec::new();
        w.extend(v.iter().copied());
        w
    }

    pub fn drained_words(v: &mut Vec<Word>) { v.drain(..1); }
    pub fn collected_words(v: &mut Vec<Word>) -> Vec<Word> { v.iter().copied().collect() }
    pub fn moved_words(v: &mut Vec<Word>) -> Vec<Word> {
        let mut w = Vec::new();
        for word in v.drain(..) {
            w.push(word);
        }
        w
    }

    fn written<T>(first: T, second: T) -> Vec<T> {
        let mut v = Vec::with_capacity(2);
        v.push(first);
        v.push(second);
        let bytes = v.as_mut_ptr().cast::<u8>();
        for i in 0..2 {
            unsafe { bytes.add(4 * i + 1).write(7) };
        }
        v
    }
    fn entries() -> Vec<Entry> { written(Entry { key: 1, value: 2 }, Entry { key: 3, value: 4 }) }
    fn words() -> Vec<Word> {
        let word = |key, value| Word { entry: Entry { key, value } };
        written(word(1, 2), word(3, 4))
    }
    fn padding<T>(v: &Vec<T>) -> u8 { unsafe { v.as_ptr().cast::<u8>().add(1).read() } }

    /// `rustc` tells `Some` by the pointer of the buffer, which there is none of.
    pub fn unallocated() -> bool { Some(Vec::<u8>::new().into_iter()).is_some() }

    pub fn miri_drained() -> u8 { let mut v = entries(); drained(&mut v); padding(&v) }
    pub fn miri_collected() -> u8 { padding(&collected(&mut entries())) }
    pub fn miri_extended() -> u8 { padding(&extended(&mut entries())) }
    pub fn miri_drained_words() -> u8 { let mut v = words(); drained_words(&mut v); padding(&v) }
    pub fn miri_collected_words() -> u8 { padding(&collected_words(&mut words())) }
    pub fn miri_moved_words() -> u8 { padding(&moved_words(&mut words())) }
"#;

/// The drop of a `Drain` moves the last elements byte by byte. `collect` and
/// `extend` copy each item, and the `next` of an iterator that owns its items
/// moves one out. Neither keeps the padding, also not that of a union. The
/// model has no encoding for an `Option` of an iterator over a `Vec` without a
/// buffer.
#[test]
fn only_a_drain_keeps_the_padding_of_an_element_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-element-padding-")
        .tempdir()
        .expect("create element padding differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("element_padding_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");
    let src_path = cap_dir.join("element_padding_v2.rs");
    fs::write(&src_path, PADDING).expect("write element_padding_v2.rs");
    let funcs = [
        ("drained", true),
        ("collected", false),
        ("extended", false),
        ("drained_words", true),
        ("collected_words", false),
        ("moved_words", false),
    ];
    let mut selected = funcs.map(|(func, _)| func).to_vec();
    selected.push("unallocated");
    let compiled = env.capture_and_compile_v2(&cap_dir, "element_padding_v2", &src_path, &selected);

    let preamble = BATCH_LEAN_PREAMBLE.replace("execProgV2 256 p s0", "execProgV2 4096 p s0");
    let mut lean = format!(
        "{preamble}\n\
         private def byte (b : UInt8) : AllocByte := .init b none\n\
         /-- The caller has a `Vec` of two elements in allocation 1, whose buffer is\n\
         allocation 2. -/\n\
         private noncomputable def query : Query :=\n\
         \x20 {{ args := [.ptr ⟨some 1, 0, .isize⟩]\n\
         \x20   callerMem := ⟨[\n\
         \x20     {{ allocId := 1, alignLog2 := 3, mutability := .mut, live := true\n\
         \x20       bytes := encodeVecHandleV2 profileV2TargetEndian ⟨some 2, 0, .isize⟩ 2 2 }},\n\
         \x20     {{ allocId := 2, alignLog2 := 1, mutability := .mut, live := true\n\
         \x20       bytes := [1, 7, 2, 0, 3, 7, 4, 0].map byte }}]⟩ }}\n\
         /-- Whether the first bytes of the buffer of the returned `Vec`, or of that of\n\
         the caller, are `bytes`. -/\n\
         private noncomputable def isFirst (bytes : List AllocByte) :\n\
         \x20   Option (StepResult State TerminalOut) → Bool\n\
         \x20 | some (.done (.returned out)) =>\n\
         \x20   let aid := match out.ret with\n\
         \x20     | .vec p _ _ => p.allocId.getD 0\n\
         \x20     | _ => 2\n\
         \x20   match findAllocation aid out.callerMem.allocations with\n\
         \x20   | none => false\n\
         \x20   | some a => sameAllocBytesV2 (a.bytes.take bytes.length) bytes\n\
         \x20 | _ => false\n"
    );
    for (func, kept) in funcs {
        let bytes = if kept {
            "[byte 3, byte 7, byte 4, byte 0]"
        } else {
            "[byte 1, .uninit, byte 2, byte 0]"
        };
        lean.push_str(&format!(
            "theorem case_{func} : isFirst {bytes} (runCase prog_{func} query) = true := by\n\
             \x20 decide +kernel\n"
        ));
    }
    lean.push_str(
        "theorem case_unallocated :\n\
         \x20   (match runCase prog_unallocated ⟨[], ⟨[]⟩⟩ with\n\
         \x20     | some (.fault .unsupported) => true\n\
         \x20     | _ => false) = true := by decide +kernel\n",
    );
    env.check_lean_file(&cap_dir, &compiled.lean_path, "ElementPaddingMatrix.lean", &lean);

    let seven = MirValue::Int { int_kind: IntKind::U8, bits: 7 };
    let miri_cases = funcs.map(|(func, kept)| {
        let expected = if kept { Expectation::Pass } else { Expectation::Ub };
        let entry = format!("miri_{func}");
        mk_miri_case(func, &src_path, &entry, expected, kept.then(|| seven.clone()))
    });
    let is_some = MirValue::Bool { value: true };
    let unallocated = "unallocated";
    let mut miri_cases = miri_cases.to_vec();
    miri_cases.push(mk_miri_case(
        unallocated,
        &src_path,
        unallocated,
        Expectation::Pass,
        Some(is_some.clone()),
    ));
    let outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for element padding probes");
    let leg = observed_to_leg(&outcomes[unallocated]);
    assert!(matches!(&leg, LegOutcome::Ok(v) if *v == canonical_mir_value(&is_some)), "{leg:?}");
    for (func, kept) in funcs {
        match observed_to_leg(&outcomes[func]) {
            LegOutcome::Ok(value) => assert_eq!((value, kept), (canonical_mir_value(&seven), true)),
            leg => assert!(matches!(leg, LegOutcome::Ub(_)) && !kept, "{func}: {leg:?}"),
        }
    }
}
