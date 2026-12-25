// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri and Lean kernel probes for `get_unchecked`, `get_unchecked_mut`,
//! `split_at`, and `split_at_mut` under Tree Borrows, on slices whose elements
//! are arrays, padded structs, payload enums, ranges, and `Cell`s, and for
//! indexing a slice whose elements own a `Box`.
//!
//! Every program runs in both modes of Tree Borrows. Miri's default is the
//! model's `implicitWrites := false`. The model's default is Miri's
//! `-Zmiri-tree-borrows-implicit-writes`, in which calling a function counts as
//! a write through each `&mut` argument, so more programs are undefined.

#![forbid(unsafe_code)]

use std::{fmt::Write as _, fs, path::Path, process::Command};

use anneal_differential_tests::lean_v2_kernel::{
    LeanAllocByte, LeanAllocation, LeanMutability, LeanQuery,
};

use super::prov_scalar_and_ptr_splice_probes::{
    LiveV2Env, le_bytes_with_prov, render_lean_query_literal, slice_arg,
};

const RUST_DEFS: &str = r#"#![allow(unused)]
use core::{cell::Cell, ops::Range};

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Pad { pub a: u32, pub b: u8 }

#[derive(Clone, Copy)]
pub enum En { A(u8), B }

#[repr(C)]
pub struct Own { pub a: Box<u8>, pub b: u8 }

pub static TABLE: [[u8; 4]; 3] = [[0, 1, 2, 3], [10, 11, 12, 13], [20, 21, 22, 23]];
"#;

const LEAN_DEFS: &str = "\
import Trusted.MirSemantics.Step
import Trusted.MirSemantics.Boundary
import Entries

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def execTb :
    Nat → Program → StateTb → Option (StepResult StateTb TerminalOut)
  | 0, _, _ => none
  | n + 1, p, s =>
    match evalStepTbWith p { bodyMeta := [] } 0 s with
    | .step s' => execTb n p s'
    | other => some other

/-- `some (some v)` if `p` returns the `u8` `v`, `some none` if it has undefined
behavior, and `none` if it does anything else. -/
private noncomputable def runTb (p : Program) (q : Query) : Option (Option Nat) :=
  match initStateTbWith p { bodyMeta := [] } q with
  | .error _ => none
  | .ok s =>
    match execTb 256 p s with
    | some (.fault .undefined) => some none
    | some (.done (.returned out)) =>
      match out.ret with
      | .scalar ⟨.i8, false, bits⟩ => some (some bits.toNat)
      | _ => none
    | _ => none

private noncomputable def noImplicitWrites (p : Program) : Program :=
  { p with bodies := p.bodies.map fun b =>
      { b with tbMeta := { b.tbMeta with implicitWrites := false } } }

";

/// The slice that a program takes.
#[derive(Clone, Copy)]
enum Arg {
    Pairs,
    PairsRef,
    Pads,
    Enums,
    Ranges,
    Cells,
    Grid,
    Boxes,
}

impl Arg {
    /// The kind of reference, the element type, and the caller's array.
    fn rust(self) -> (&'static str, &'static str, &'static str) {
        match self {
            Self::Pairs => ("&mut ", "[u8; 2]", "[[10, 11], [20, 21], [30, 31]]"),
            Self::PairsRef => ("&", "[u8; 2]", "[[10, 11], [20, 21], [30, 31]]"),
            Self::Pads => ("&mut ", "Pad", "[Pad { a: 5, b: 6 }, Pad { a: 7, b: 8 }]"),
            Self::Enums => ("&mut ", "En", "[En::A(9), En::B]"),
            Self::Ranges => ("&mut ", "Range<usize>", "[0..3, 5..9]"),
            Self::Cells => ("&", "Cell<u8>", "[Cell::new(1), Cell::new(2)]"),
            Self::Grid => ("&mut ", "[[u8; 2]; 2]", "[[[1, 2], [3, 4]], [[5, 6], [7, 8]]]"),
            Self::Boxes => {
                ("&mut ", "Own", "[Own { a: 1.into(), b: 2 }, Own { a: 3.into(), b: 4 }]")
            }
        }
    }

    /// The same slice in the model's memory.
    fn lean(self) -> LeanQuery {
        // The bytes of the slice, and then those of its two `Box`es. `_` is an
        // uninitialized byte, which is padding or the unused payload of
        // `En::B`, and `&3` is a pointer to allocation `3`.
        let (len, align_log2, memory): (u64, u32, &[&str]) = match self {
            Self::Pairs | Self::PairsRef => (3, 0, &["10 11 20 21 30 31"]),
            Self::Pads => (2, 2, &["5 0 0 0 6 _ _ _ 7 0 0 0 8 _ _ _"]),
            Self::Enums => (2, 0, &["0 9 1 _"]),
            Self::Ranges => (
                2,
                3,
                &["0 0 0 0 0 0 0 0 3 0 0 0 0 0 0 0 5 0 0 0 0 0 0 0 9 0 0 0 0 0 0 0"],
            ),
            Self::Cells => (2, 0, &["1 2"]),
            Self::Grid => (2, 0, &["1 2 3 4 5 6 7 8"]),
            Self::Boxes => (2, 3, &["&3 2 _ _ _ _ _ _ _ &4 4 _ _ _ _ _ _ _", "1", "3"]),
        };
        let bytes = |text: &str| match (text, text.strip_prefix('&')) {
            ("_", _) => vec![LeanAllocByte::Uninit],
            (_, Some(alloc)) => le_bytes_with_prov(&[0; 8], alloc.parse().ok()),
            _ => le_bytes_with_prov(&[text.parse().expect("parse byte")], None),
        };
        let allocation = |(alloc_id, text): (u64, &&str)| LeanAllocation {
            alloc_id,
            align_log2: if alloc_id == 2 { align_log2 } else { 0 },
            mutability: LeanMutability::Mut,
            bytes: text.split(' ').flat_map(bytes).collect(),
            live: true,
        };
        LeanQuery {
            args: vec![slice_arg(Some(2), 0, len)],
            caller_mem: (2..).zip(memory).map(allocation).collect(),
        }
    }
}

/// What a program does.
#[derive(Clone, Copy)]
enum Outcome {
    /// Returns the value in both modes.
    Returns(u8),
    /// Has undefined behavior in both modes.
    Ub,
    /// Returns the value in Miri's default mode only.
    UbWithImplicitWrites(u8),
}

impl Outcome {
    /// The returned value, or `None` for undefined behavior.
    fn in_mode(self, implicit_writes: bool) -> Option<u8> {
        match self {
            Self::Returns(value) => Some(value),
            Self::UbWithImplicitWrites(value) if !implicit_writes => Some(value),
            _ => None,
        }
    }
}

use Outcome::{Returns, Ub, UbWithImplicitWrites};

/// Each program's name, argument `s`, outcome, and body.
const PROGRAMS: &[(&str, Arg, Outcome, &str)] = &[
    ("get", Arg::PairsRef, Returns(41), "s.get_unchecked(2)[1] + s.get_unchecked(0)[0]"),
    ("get_out_of_bounds", Arg::PairsRef, Ub, "s.get_unchecked(3); 0"),
    (
        "get_table_entry",
        Arg::PairsRef,
        Returns(22),
        "let row: &[u8] = TABLE.get_unchecked(1); *row.get_unchecked(2) + s[0][0]",
    ),
    (
        "get_mut",
        Arg::Pairs,
        Returns(58),
        "let e = s.get_unchecked_mut(1); e[0] = 7; let x = e[1]; x + s[1][0] + s[2][0]",
    ),
    ("get_mut_out_of_bounds", Arg::Pairs, Ub, "s.get_unchecked_mut(3); 0"),
    (
        "get_nested",
        Arg::Grid,
        Returns(67),
        "let e: &mut [[u8; 2]] = s.get_unchecked_mut(1); let r = e.get_unchecked_mut(0);
         r[1] = 60; r[1] + s[1][1][0]",
    ),
    (
        "get_padded",
        Arg::Pads,
        Returns(55),
        "let e = s.get_unchecked_mut(1); e.a = 300; *e = Pad { a: e.a + 1, b: 4 };
         e.a as u8 + e.b + s[0].b",
    ),
    (
        "get_enum",
        Arg::Enums,
        Returns(4),
        "let e = s.get_unchecked_mut(1); *e = En::A(4);
         let x = match e { En::A(v) => *v, En::B => 100 };
         *s.get_unchecked_mut(0) = En::B; match s[0] { En::A(_) => 100, En::B => x }",
    ),
    (
        "get_range",
        Arg::Ranges,
        Returns(23),
        "let r = s.get_unchecked_mut(1); r.start = 6; let x = r.start;
         (x + s.get_unchecked(1).end + s[0].end + 5) as u8",
    ),
    (
        "get_cell",
        Arg::Cells,
        Returns(8),
        "let a = s.get_unchecked(0); let b = s.get_unchecked(0);
         a.set(5); b.set(b.get() + 1); a.get() + s[1].get()",
    ),
    // Raw pointers from the returned references.
    (
        "get_raw",
        Arg::Pairs,
        Returns(11),
        "let p = s.get_unchecked_mut(1) as *mut [u8; 2];
         (*p)[0] = 5; (*p)[1] = 6; (*p)[0] + s[1][1]",
    ),
    (
        "get_raw_then_same_element",
        Arg::Pairs,
        Ub,
        "let p = s.get_unchecked_mut(0) as *mut [u8; 2]; s[0][0] = 1; (*p)[0] = 2; 0",
    ),
    (
        "get_raw_then_other_element",
        Arg::Pairs,
        Returns(1),
        "let p = s.get_unchecked_mut(0) as *mut [u8; 2]; s[1][0] = 1; (*p)[0] = 2; s[1][0]",
    ),
    (
        "get_raw_twice",
        Arg::Pairs,
        UbWithImplicitWrites(6),
        "let p = s.get_unchecked_mut(0) as *mut [u8; 2];
         let q = s.get_unchecked_mut(1) as *mut [u8; 2];
         (*p)[0] = 1; (*q)[0] = 2; (*p)[1] = 3; (*p)[0] + (*q)[0] + (*p)[1]",
    ),
    (
        "get_raw_twice_same_element",
        Arg::Pairs,
        Ub,
        "let p = s.get_unchecked_mut(0) as *mut [u8; 2];
         let q = s.get_unchecked_mut(0) as *mut [u8; 2]; (*q)[0] = 1; (*p)[0] = 2; 0",
    ),
    (
        "get_raw_next_element",
        Arg::Pairs,
        Returns(9),
        "let p = s.get_unchecked_mut(0) as *mut [u8; 2]; (*p.add(1))[0] = 9; s[1][0]",
    ),
    (
        "get_raw_next_element_borrowed",
        Arg::Pairs,
        Ub,
        "let q = s.get_unchecked_mut(1) as *mut [u8; 2];
         let p = s.get_unchecked_mut(0) as *mut [u8; 2]; (*p.add(1))[0] = 9; (*q)[0]",
    ),
    (
        "get_raw_padded",
        Arg::Pads,
        Returns(3),
        "let p = s.get_unchecked_mut(0) as *mut Pad; s[1].b = 1; (*p).b = 2; (*p).b + s[1].b",
    ),
    (
        "get_raw_nested_then_outer",
        Arg::Grid,
        Ub,
        "let e: &mut [[u8; 2]] = s.get_unchecked_mut(1);
         let p = e.get_unchecked_mut(0) as *mut [u8; 2]; s[1][0] = [0, 0]; (*p)[1] = 1; 0",
    ),
    (
        "get_shared_then_other_element",
        Arg::Pairs,
        Returns(10),
        "let p = s.get_unchecked(0) as *const [u8; 2]; s[1][0] = 1; (*p)[0]",
    ),
    (
        "get_shared_then_same_element",
        Arg::Pairs,
        Ub,
        "let p = s.get_unchecked(0) as *const [u8; 2]; s[0][0] = 1; (*p)[0]",
    ),
    (
        "get_shared_write",
        Arg::Pairs,
        Ub,
        "let p = s.get_unchecked(0) as *const [u8; 2] as *mut [u8; 2]; (*p)[0] = 1; 0",
    ),
    (
        "split",
        Arg::PairsRef,
        Returns(61),
        "let (l, r) = s.split_at(2); l[1][0] + r[0][1] + s[0][0]",
    ),
    (
        "split_mut",
        Arg::Pairs,
        Returns(19),
        "let (l, r) = s.split_at_mut(1); l[0][0] = 7; r[0][1] = 9; l[0][1] = 1; r[1][0] = 2;
         l[0][0] + r[0][1] + l[0][1] + r[1][0]",
    ),
    (
        "split_mut_at_start",
        Arg::Pairs,
        Returns(5),
        "let (l, r) = s.split_at_mut(0); r[0][0] = 5; r[0][0] + l.len() as u8",
    ),
    (
        "split_mut_at_end",
        Arg::Pairs,
        Returns(5),
        "let (l, r) = s.split_at_mut(3); l[2][1] = 5; l[2][1] + r.len() as u8",
    ),
    (
        "split_padded",
        Arg::Pads,
        Returns(10),
        "let (l, r) = s.split_at_mut(1); l[0] = Pad { a: 1, b: 2 }; r[0].b = 3; l[0] = r[0];
         l[0].a as u8 + l[0].b",
    ),
    (
        "split_enum",
        Arg::Enums,
        Returns(9),
        "let (l, r) = s.split_at_mut(1); r[0] = l[0]; l[0] = En::B; let e = r[0];
         match e { En::A(v) => v, En::B => 100 }",
    ),
    (
        "split_raw",
        Arg::Pairs,
        Returns(6),
        "let (l, r) = s.split_at_mut(1); let p = l.as_mut_ptr(); let q = r.as_mut_ptr();
         (*p)[0] = 1; (*q)[0] = 2; (*p)[1] = 3; (*p)[0] + (*q)[0] + (*p)[1]",
    ),
    (
        "split_raw_reads_other_half",
        Arg::Pairs,
        Returns(21),
        "let (l, r) = s.split_at_mut(1); let p = l.as_mut_ptr(); let x = (*p.add(1))[0];
         r[0][0] = 1; x + r[0][0]",
    ),
    (
        "split_raw_writes_other_half",
        Arg::Pairs,
        Ub,
        "let (l, r) = s.split_at_mut(1); let p = l.as_mut_ptr(); (*p.add(1))[0] = 9;
         r[0][0] = 1; 0",
    ),
    (
        "split_raw_then_other_half",
        Arg::Pairs,
        Returns(3),
        "let p = s.split_at_mut(1).0.as_mut_ptr(); s[2][0] = 3; (*p)[0] = 4; s[2][0]",
    ),
    (
        "split_raw_then_same_half",
        Arg::Pairs,
        Ub,
        "let p = s.split_at_mut(1).0.as_mut_ptr(); s[0][0] = 3; (*p)[0] = 4; 0",
    ),
    (
        "split_raw_twice",
        Arg::Pairs,
        UbWithImplicitWrites(3),
        "let p = s.split_at_mut(1).0.as_mut_ptr(); let q = s.split_at_mut(1).1.as_mut_ptr();
         (*p)[0] = 1; (*q)[0] = 2; (*p)[0] + (*q)[0]",
    ),
    (
        "split_shared_write",
        Arg::Pairs,
        Ub,
        "let p = s.split_at(1).0.as_ptr() as *mut [u8; 2]; (*p)[0] = 4; 0",
    ),
    (
        "split_range",
        Arg::Ranges,
        Returns(17),
        "let (l, r) = s.split_at_mut(1); l[0].start = 1; r[0].end = 8;
         (l[0].start + l[0].end + r[0].start + r[0].end) as u8",
    ),
    (
        "split_range_raw_then_other_half",
        Arg::Ranges,
        Returns(7),
        "let p = &raw const *s.split_at(1).0; s[1].start = 4; ((*p)[0].end + s[1].start) as u8",
    ),
    (
        "split_range_raw_then_same_half",
        Arg::Ranges,
        Ub,
        "let p = &raw const *s.split_at(1).0; s[0].start = 4; (*p)[0].start as u8",
    ),
    // For the bounds check, rustc reads the length through a raw pointer.
    (
        "index",
        Arg::Boxes,
        Returns(10),
        "let mut i = 0; let mut sum = 0;
         while i < s.len() { sum += *s[i].a + s[i].b; i += 1; } sum",
    ),
    (
        "index_mut",
        Arg::Boxes,
        Returns(10),
        "let e = &mut s[0]; e.b = 9; let x = *e.a; s[1].b = x; s[1].b + s[0].b",
    ),
];

/// Runs the programs `ids` in one Miri process, which prints each name and
/// result. Returns `None` if Miri reports undefined behavior.
fn run_miri(env: &LiveV2Env, source: &Path, implicit_writes: bool, ids: &[&str]) -> Option<String> {
    let mut miri = Command::new(&env.miri_session.miri_bin);
    miri.args(["--edition=2024", "-Cdebug-assertions=no", "-Zmiri-tree-borrows"]);
    if implicit_writes {
        miri.arg("-Zmiri-tree-borrows-implicit-writes");
    }
    let out = miri
        .arg("--sysroot")
        .arg(&env.miri_session.miri_sysroot)
        .arg(source)
        .arg("--")
        .args(ids)
        .env("LD_LIBRARY_PATH", &env.miri_session.ld_library_path)
        .output()
        .expect("run Miri");
    let stderr = String::from_utf8_lossy(&out.stderr);
    if stderr.contains("Undefined Behavior") {
        return None;
    }
    assert!(out.status.success(), "Miri failed on {ids:?}:\n{stderr}");
    Some(String::from_utf8(out.stdout).expect("UTF-8 output"))
}

#[test]
fn slice_elem_tb_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-slice-elem-tb-")
        .tempdir()
        .expect("create slice_elem_tb differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");

    let mut defs = RUST_DEFS.to_owned();
    let mut main = "fn main() {\n    for id in std::env::args().skip(1) {\n".to_owned();
    main.push_str("        let result = match id.as_str() {\n");
    for (id, arg, _, body) in PROGRAMS {
        let (reference, elem, array) = arg.rust();
        write!(
            defs,
            "\npub unsafe fn {id}(s: {reference}[{elem}]) -> u8 {{ unsafe {{ {body} }} }}\n"
        )
        .expect("write to a string");
        writeln!(main, "            \"{id}\" => unsafe {{ {id}({reference}{array}) }},")
            .expect("write to a string");
    }
    main.push_str("            _ => unreachable!(),\n        };\n");
    main.push_str("        println!(\"{id} {result}\");\n    }\n}\n");

    let lib = work_dir.join("slice_elem_tb.rs");
    fs::write(&lib, &defs).expect("write captured source");
    let ids: Vec<&str> = PROGRAMS.iter().map(|program| program.0).collect();
    let compiled = env.capture_and_compile_v3_tb(&work_dir, "slice_elem_tb_v3", &lib, &ids);

    let mut lean = LEAN_DEFS.to_owned();
    for (id, arg, outcome, _) in PROGRAMS {
        let query = render_lean_query_literal(&arg.lean());
        for implicit_writes in [false, true] {
            let program = if implicit_writes {
                format!("prog_{id}")
            } else {
                format!("(noImplicitWrites prog_{id})")
            };
            let result = match outcome.in_mode(implicit_writes) {
                Some(value) => format!("some {value}"),
                None => "none".to_owned(),
            };
            writeln!(
                lean,
                "theorem {id}_{implicit_writes} :\n    \
                 runTb {program} {query} = some ({result}) := by decide +kernel"
            )
            .expect("write to a string");
        }
    }
    env.check_lean_file(&work_dir, &compiled.lean_path, "SliceElemTbMatrix.lean", &lean);

    let bin = work_dir.join("slice_elem_tb_miri.rs");
    fs::write(&bin, format!("{defs}\n{main}")).expect("write Miri source");
    for implicit_writes in [false, true] {
        let mut defined = Vec::new();
        let mut expected = String::new();
        for (id, _, outcome, _) in PROGRAMS {
            match outcome.in_mode(implicit_writes) {
                Some(value) => {
                    defined.push(*id);
                    writeln!(expected, "{id} {value}").expect("write to a string");
                }
                None => assert_eq!(run_miri(&env, &bin, implicit_writes, &[*id]), None, "{id}"),
            }
        }
        assert_eq!(run_miri(&env, &bin, implicit_writes, &defined), Some(expected));
    }
}
