// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! What a panic with a message does before it panics: it reads the values that
//! the message shows, and it ends the storage of locals.

use std::collections::BTreeSet;

use serde_json::Value;

use super::{common::*, targets::captured_with_core};

/// Functions whose messages show integers, `bool`s, and `char`s, and the reads
/// in each block that panics.
const SHOWN: &[(&str, &[&[&str]])] = &[
    ("inline(x: u32) -> ! { panic!(\"x={x}\") }", &[&["copy _1"]]),
    ("twice(x: u64) -> ! { panic!(\"{x:#x} {x:08b}\") }", &[&["copy _1", "copy _1"]]),
    ("others(c: char, b: bool) -> ! { panic!(\"{c:?} {b}\") }", &[&["copy _1", "copy _2"]]),
    ("constants() -> ! { panic!(\"{} {}\", 5u32, &6u8) }", &[&[]]),
    ("shared(x: &u32) -> ! { panic!(\"{x}\") }", &[&["copy (*_1)"]]),
    ("unique(x: &mut u32) -> ! { panic!(\"{x}\") }", &[&["copy (*_1)"]]),
    (
        "fields(p: &Pair, t: (u8, bool)) -> ! { panic!(\"{} {}\", p.1, t.1) }",
        &[&["copy (*_1).1", "copy _2.1"]],
    ),
    ("condition(x: i64, y: i64) { assert!(x < 9, \"x={x} y={y}\") }", &[&["copy _1", "copy _2"]]),
    // `_6` and `_7` are the references `left_val` and `right_val`.
    ("same(a: u32, b: u32) { assert_eq!(a, b) }", &[&["copy (*_6)", "copy (*_7)"]]),
    (
        "different(a: u32, b: u32) { assert_ne!(a, b, \"both are {a}\") }",
        &[&["copy _1", "copy (*_6)", "copy (*_7)"]],
    ),
    (
        "literal(a: u32, b: u32) { assert_eq!(a, b, \"not the same\") }",
        &[&["copy (*_6)", "copy (*_7)"]],
    ),
    (
        "two_panics(x: u8) -> ! { if x < 3 { todo!(\"{x}\") } unreachable!(\"{x}\") }",
        &[&["copy _1"], &["copy _1"]],
    ),
    ("unused_constant() -> ! { let _five = 5u32; panic!(\"literal\") }", &[&[]]),
    // A copied reference would not be allowed next to the raw pointer.
    ("pointer(p: *const u8, x: u32) { assert!(!p.is_null(), \"x={x}\") }", &[&["copy _2"]]),
    // `_16` is the reference to the first length, and `_33` is the copy of it.
    (
        "lengths(a: &[u8], b: &[u8]) { assert!(a[0] == b[0], \"{} vs {}\", a.len(), b.len()) }",
        &[&["move _16", "copy (*_33)", "copy _20"]],
    ),
];

/// Functions that do something else before they panic. The formatting code for
/// a `User` is the user's, even behind references and in constants.
const NOT_LOWERED: &[&str] = &[
    "user(x: User) -> ! { panic!(\"{x:?}\") }",
    "user_constant() -> ! { panic!(\"{:?}\", User) }",
    "user_reference() -> ! { panic!(\"{:?}\", &User) }",
    "user_references() -> ! { panic!(\"{:?}\", &&User) }",
    "user_and_scalar(x: u8) -> ! { panic!(\"{x} {:?}\", &User) }",
    "user_message(a: u8, b: u8) { assert_eq!(a, b, \"{:?}\", &User) }",
    "string(x: &str) -> ! { panic!(\"{x}\") }",
    "slice(x: &[u8]) -> ! { panic!(\"{x:?}\") }",
    "tuple(x: (u8, bool)) -> ! { panic!(\"{x:?}\") }",
    "address(x: &u32) -> ! { panic!(\"{x:p}\") }",
    "width(x: u32, w: usize) -> ! { panic!(\"{x:w$}\") }",
    "raw(x: *const u32) -> ! { unsafe { panic!(\"{}\", *x) } }",
    "unused_reference(x: &u32) -> ! { let _y = x; panic!(\"literal\") }",
];

/// Functions whose messages show memory that a constant points to, and whether
/// this memory always holds the same valid value.
const POINTEES: &[(&str, bool)] = &[
    ("fixed() -> ! { panic!(\"{}\", FIXED) }", true),
    ("mutable() -> ! { unsafe { panic!(\"{}\", MUTABLE) } }", false),
    ("exported() -> ! { panic!(\"{}\", EXPORTED) }", false),
    ("foreign() -> ! { panic!(\"{}\", FOREIGN) }", false),
    ("dangling() -> ! { unsafe { panic!(\"{}\", *DANGLING) } }", false),
    ("behind_static() -> ! { panic!(\"{}\", POINTER) }", false),
];

const STATICS: &str = "
#![allow(static_mut_refs)]
static FIXED: bool = true;
static mut MUTABLE: bool = true;
#[unsafe(no_mangle)]
static EXPORTED: bool = true;
unsafe extern \"C\" { safe static FOREIGN: bool; }
const DANGLING: *const bool = core::ptr::dangling();
static POINTER: &bool = &EXPORTED;
";

/// Statics, and an expression for a reference to each.
const STATIC_REFERENCES: &[(&str, &str)] = &[
    ("static mut S: bool = true;", "unsafe { &*&raw const S }"),
    ("#[unsafe(no_mangle)] static S: bool = true;", "&S"),
    ("unsafe extern \"C\" { safe static S: bool; }", "&S"),
    ("static S: bool = true;", "&S"),
];

/// Items with a function `f` whose message shows the constant `REFERENCE`.
const SHOWN_CONSTANTS: &[&str] = &[
    "const C: &bool = REFERENCE;
     pub fn f(c: bool) { if c { panic!(\"{}\", C) } }",
    "pub fn f(c: bool) { if c { panic!(\"{}\", const { REFERENCE }) } }",
    "pub trait Has { const C: &'static bool; }
     impl Has for u8 { const C: &'static bool = REFERENCE; }
     pub fn f(c: bool) { if c { panic!(\"{}\", u8::C) } }",
    "pub trait Has { const C: &'static bool; }
     impl Has for u8 { const C: &'static bool = REFERENCE; }
     fn generic<T: Has>(c: bool) { if c { panic!(\"{}\", T::C) } }
     pub fn f(c: bool) { generic::<u8>(c) }",
];

/// The same for an argument for a const parameter, which cannot be a reference.
const SHOWN_CONST_ARGUMENT: &str = "
    fn generic<const B: bool, const N: usize>(c: bool) { if c { panic!(\"{B} {N}\") } }
    pub fn f(c: bool) { generic::<true, 3>(c) }
";

const TYPES: &str = "
pub struct Pair(pub u8, pub u16);
pub struct User;
impl core::fmt::Debug for User {
    fn fmt(&self, _: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { loop {} }
}
";

fn place(place: &Value) -> String {
    let mut text = format!("_{}", place["local"]);
    for elem in place["projection"].as_array().unwrap() {
        text = match elem["kind"].as_str().unwrap() {
            "deref" => format!("(*{text})"),
            "field" => format!("{text}.{}", elem["index"]),
            other => panic!("{other}"),
        };
    }
    text
}

fn statement(stmt: &Value) -> String {
    match stmt["kind"].as_str().unwrap() {
        "assign" if stmt["value"]["kind"] == "use" => {
            let operand = &stmt["value"]["operand"];
            match operand["kind"].as_str().unwrap() {
                kind @ ("copy" | "move") => format!("{kind} _{}", operand["local"]),
                "copy_place" => format!("copy {}", place(&operand["place"])),
                other => panic!("{other}"),
            }
        }
        "storage_live" => format!("live _{}", stmt["local"]),
        "storage_dead" => format!("dead _{}", stmt["local"]),
        other => panic!("{other}"),
    }
}

/// The blocks that `body` can reach without unwinding and that panic or are
/// unsupported.
fn last_blocks(body: &Value) -> Vec<&Value> {
    let blocks = body["blocks"].as_array().unwrap();
    let mut seen = BTreeSet::new();
    let mut todo = vec![0];
    while let Some(id) = todo.pop() {
        if seen.insert(id) {
            let terminator = &blocks[id]["terminator"];
            let targets = terminator["targets"].as_array().into_iter().flatten();
            let targets = targets.map(|target| &target[1]);
            let next = [&terminator["otherwise"], &terminator["target"]];
            todo.extend(targets.chain(next).filter_map(Value::as_u64).map(|id| id as usize));
        }
    }
    let reached = seen.into_iter().map(|id| &blocks[id]);
    let is_last = |block: &&Value| {
        let terminator = &block["terminator"];
        terminator["kind"] == "unsupported" || terminator["op"]["kind"] == "panic_abort"
    };
    reached.filter(is_last).collect()
}

fn name(function: &str) -> &str {
    function.split('(').next().unwrap()
}

/// The source of a crate with these items and public functions.
fn source(items: &str, functions: &[&str]) -> String {
    let functions = functions.iter().map(|function| format!("pub fn {function}\n"));
    format!("{items}\n{}", functions.collect::<String>())
}

/// Capture a crate with these items and public functions. Return the name of
/// each function with its body.
fn capture(items: &str, functions: &[&str], args: &[&str]) -> Vec<(String, Value)> {
    let capture = Capture::new(source(items, functions).as_bytes());
    let out = capture.command().arg("--edition=2024").args(args).output().unwrap();
    assert!(out.status.success(), "{args:?}: {}\n{}", stdout(&out), stderr(&out));
    bodies(&capture, functions)
}

/// The name of each function with its body in `capture`.
fn bodies(capture: &Capture, functions: &[&str]) -> Vec<(String, Value)> {
    compile_captured_lean_if_trusted_sources_present(&capture.output.join("Captured.lean"));
    let manifest = capture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let functions = functions.iter().map(|function| {
        let identity = format!("rust-path-v1::{}", name(function));
        let body = bodies.iter().find(|body| body["identity"] == identity).unwrap();
        (name(function).to_owned(), body.clone())
    });
    functions.collect()
}

fn steps(block: &Value) -> Vec<String> {
    block["statements"].as_array().unwrap().iter().map(statement).collect()
}

/// Check that each of these functions reads what [`SHOWN`] says.
fn check_reads(case: &str, shown: &[&(&str, &[&[&str]])], bodies: &[(String, Value)]) {
    assert_eq!(shown.len(), bodies.len(), "{case}");
    for ((name, body), (_, expected)) in bodies.iter().zip(shown) {
        let blocks = last_blocks(body);
        for block in &blocks {
            assert_eq!(block["terminator"]["op"]["kind"], "panic_abort", "{case} {name}");
        }
        let reads = blocks.iter().map(|block| {
            let mut steps = steps(block);
            steps.retain(|step| !step.starts_with("dead"));
            steps
        });
        assert_eq!(reads.collect::<Vec<_>>(), *expected, "{case} {name}");
    }
}

#[test]
fn a_panic_reads_the_scalars_that_its_message_shows() {
    let shown: Vec<_> = SHOWN.iter().collect();
    let functions: Vec<_> = shown.iter().map(|(function, _)| *function).collect();
    for panic in ["--panic=abort", "--panic=unwind"] {
        check_reads(panic, &shown, &capture(TYPES, &functions, &["--scope=crate", panic]));
    }
}

/// Neither the width of a pointer nor the byte order changes what is read.
#[test]
fn a_panic_reads_the_same_scalars_on_other_targets() {
    // CI has no library for the last two targets. Capture refuses `todo!`,
    // `unreachable!`, and `{:?}` of a `char` with a `core` that the test
    // compiles, because it then needs the source or the statics of `core`.
    let shown: Vec<_> = SHOWN
        .iter()
        .filter(|(function, _)| !["todo!", "char"].iter().any(|word| function.contains(word)))
        .collect();
    let functions: Vec<_> = shown.iter().map(|(function, _)| *function).collect();
    let source = source(&format!("#![no_std]{TYPES}"), &functions);
    for target in ["armv7-unknown-linux-gnueabihf", "s390x-unknown-linux-gnu", "msp430-none-elf"] {
        for panic in ["--panic=abort", "--panic=unwind"] {
            let capture = captured_with_core(target, &source, &["--edition=2024", panic]);
            check_reads(&format!("{target} {panic}"), &shown, &bodies(&capture, &functions));
        }
    }
}

#[test]
fn a_panic_that_shows_something_else_stays_unsupported() {
    for panic in ["--panic=abort", "--panic=unwind"] {
        for (name, body) in capture(TYPES, NOT_LOWERED, &["--scope=crate", panic]) {
            let kinds: Vec<_> =
                last_blocks(&body).iter().map(|block| &block["terminator"]["kind"]).collect();
            assert_eq!(kinds, ["unsupported"], "{panic} {name}");
        }
    }
}

/// The message can show memory that the program or another crate changes, or
/// that does not exist, although its address is a constant.
#[test]
fn a_panic_that_shows_what_a_constant_points_to_needs_fixed_memory() {
    let functions: Vec<_> = POINTEES.iter().map(|(function, _)| *function).collect();
    let selected: Vec<_> = functions.iter().map(|f| format!("--select={}", name(f))).collect();
    for panic in ["--panic=abort", "--panic=unwind"] {
        let args: Vec<_> = selected.iter().map(String::as_str).chain([panic]).collect();
        for ((name, body), (_, is_fixed)) in capture(STATICS, &functions, &args).iter().zip(POINTEES)
        {
            let blocks = last_blocks(body);
            let kinds: Vec<_> = blocks.iter().map(|block| &block["terminator"]["kind"]).collect();
            let expected = if *is_fixed { "core_call" } else { "unsupported" };
            assert_eq!(kinds, [expected], "{panic} {name}");
        }
    }
}

/// Capture refuses a constant that points to a static, whatever the static is.
/// So a message cannot show memory that changes through one.
#[test]
fn a_panic_cannot_show_a_static_through_a_constant() {
    let run = |source: String| {
        let capture = Capture::new(source.as_bytes());
        let out = capture.command().args(["--edition=2024", "--select=f"]).output().unwrap();
        (capture, out)
    };
    for (item, reference) in STATIC_REFERENCES {
        for items in SHOWN_CONSTANTS {
            let source = format!("{item}\n{}", items.replace("REFERENCE", reference));
            let (_capture, out) = run(source);
            assert_eq!(out.status.code(), Some(1), "{item} {items}: {}", stdout(&out));
            let refusal = "constant references to static `S`";
            assert!(stdout(&out).contains(refusal), "{item} {items}: {}", stdout(&out));
        }
    }
    // Without a static, the same functions panic.
    for items in SHOWN_CONSTANTS.iter().chain([&SHOWN_CONST_ARGUMENT]) {
        let (capture, out) = run(items.replace("REFERENCE", "&true"));
        assert!(out.status.success(), "{items}: {}", stdout(&out));
        let manifest = capture.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        let blocks: Vec<_> = bodies.iter().flat_map(last_blocks).collect();
        assert_eq!(blocks.len(), 1, "{items}");
        assert_eq!(blocks[0]["terminator"]["op"]["kind"], "panic_abort", "{items}");
    }
}

/// A cleanup block can have a pointer to a local whose storage ended just
/// before the panic. Using it is undefined behavior, so the storage has to end
/// in the lowered body, too.
#[test]
fn a_panic_that_runs_cleanup_code_first_ends_the_storage_of_locals() {
    let types = "
pub struct Guard(*const u8);
impl Drop for Guard {
    fn drop(&mut self) { let _read = unsafe { *self.0 }; }
}
";
    // `_4` is `y`. `_3` and `_5` hold what `next()` returns.
    let functions = [
        "dead(x: u8) {\n\
             let _guard;\n\
             { let y = x; _guard = Guard(&raw const y); next() }\n\
             panic!(\"literal\")\n\
         }",
        "dead_and_shown(x: u8) {\n\
             let _guard;\n\
             { let y = x; _guard = Guard(&raw const y); next() }\n\
             panic!(\"{x}\")\n\
         }",
        "alive(x: u8) { let y = x; let _guard = Guard(&raw const y); next(); panic!(\"a\") }",
        "next() {}",
    ];
    for (panic, expected) in [
        (
            "--panic=unwind",
            [&["dead _4", "dead _3"][..], &["dead _4", "dead _3", "copy _1"], &["dead _5"]],
        ),
        ("--panic=abort", [&[], &["dead _4", "dead _3", "copy _1"], &[]]),
    ] {
        let args = ["--scope=crate", panic, "--experimental-tree-borrows"];
        for ((name, body), expected) in capture(types, &functions, &args).iter().zip(expected) {
            let blocks = last_blocks(body);
            assert_eq!(blocks.len(), 1, "{panic} {name}");
            assert_eq!(blocks[0]["terminator"]["op"]["kind"], "panic_abort", "{panic} {name}");
            assert_eq!(steps(blocks[0]), expected, "{panic} {name}");
        }
    }
}

/// Another thread can have such a pointer, too, even if the panic ends the
/// function or the process.
#[test]
fn a_panic_in_a_concurrent_program_first_ends_the_storage_of_locals() {
    let items = "use core::sync::atomic::{AtomicPtr, Ordering};";
    let function = "publish(p: &AtomicPtr<u32>) {\n\
         { let mut y = 5u32; p.store(&raw mut y, Ordering::Release) }\n\
         panic!(\"literal\")\n\
     }";
    for panic in ["--panic=abort", "--panic=unwind"] {
        let args = ["--scope=crate", "--concurrent", panic];
        let (_, body) = &capture(items, &[function], &args)[0];
        let blocks = last_blocks(body);
        assert_eq!(blocks.len(), 1, "{panic}");
        assert_eq!(blocks[0]["terminator"]["op"]["kind"], "panic_abort", "{panic}");
        // `_4` is `y`.
        let expected = ["dead _6", "dead _5", "dead _4", "dead _3", "dead _2"];
        assert_eq!(steps(blocks[0]), expected, "{panic}");
    }
}
