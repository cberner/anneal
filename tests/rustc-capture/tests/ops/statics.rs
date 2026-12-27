// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Whole-crate admission of immutable `static` items.

use super::{common::*, targets::captured_with_core};

/// Return the census entry of the item at `path`.
fn census_item<'a>(manifest: &'a serde_json::Value, path: &str) -> &'a serde_json::Value {
    let census = manifest["census"].as_array().unwrap();
    census
        .iter()
        .find(|item| item["path"] == path)
        .unwrap_or_else(|| panic!("no {path}: {census:?}"))
}

#[test]
fn crate_scope_admits_immutable_statics_that_bodies_read_as_bytes() {
    // `TABLE` is the example of an accepted `const` table as a `static`, and
    // `MUL` has the shape of the GF(256) table of `raptorq`, which a
    // `const fn` computes. The types of the others stay outside the fragment
    // that `const` items may use, but their initializers hold no pointer.
    let fixture = Capture::new(
        br#"
static TABLE: [u8; 4] = [1, 2, 3, 4];
pub fn st_read(i: usize) -> u8 { TABLE[i & 3] }

const fn products() -> [[u8; 4]; 4] {
    let mut table = [[0; 4]; 4];
    let mut i = 0;
    while i < 4 {
        let mut j = 0;
        while j < 4 {
            table[i][j] = (i as u8).wrapping_mul(j as u8);
            j += 1;
        }
        i += 1;
    }
    table
}
pub static MUL: [[u8; 4]; 4] = products();
pub fn product(a: usize, b: usize) -> u8 { MUL[a & 3][b & 3] }

/// The initializer reads another static.
#[allow(dead_code)]
static THIRD: u8 = TABLE[2];
pub static EMPTY: Vec<u8> = Vec::new();
pub static NO_NAME: Option<&'static str> = None;
pub static SPAN: core::ops::Range<usize> = 1..3;

pub fn local() -> u32 {
    static LOCAL: u32 = 7;
    LOCAL
}
"#,
    );
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(output.status.success(), "{} {}", stdout(&output), stderr(&output));
    let manifest = fixture.manifest();
    for path in ["TABLE", "MUL", "THIRD", "EMPTY", "NO_NAME", "SPAN", "local::LOCAL"] {
        let item = census_item(&manifest, path);
        assert_eq!(item["kind"], "Static { safety: Safe, mutability: Not, nested: false }");
        assert_eq!((&item["required"], &item["selected"]), (&true.into(), &true.into()), "{item}");
    }
    // A static contributes no body, and the bodies hold its bytes.
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let identities: Vec<_> = bodies.iter().map(|b| b["identity"].as_str().unwrap()).collect();
    let functions = ["st_read", "products", "product", "local"];
    assert_eq!(identities, functions.map(|name| format!("rust-path-v1::{name}")));
    let lean = fixture.lean_source();
    for bytes in [vec![1, 2, 3, 4], vec![0, 0, 0, 0, 0, 1, 2, 3, 0, 2, 4, 6, 0, 3, 6, 9]] {
        let image: Vec<_> =
            bytes.iter().map(|b: &u8| format!("(Trusted.MirAst.RodataByte.init {b})")).collect();
        let image = image.join(", ");
        assert!(lean.contains(&image), "expected the bytes `{image}` in {lean}");
    }
}

#[test]
fn crate_scope_refuses_statics_whose_reads_need_not_see_the_initializer() {
    const REFUSED: &str = "whole-crate obligation is unsupported: Static";
    for (name, source, item, reason) in [
        (
            "once_lock",
            "use std::sync::{Mutex, OnceLock};\n\
             static CACHE: OnceLock<Mutex<u32>> = OnceLock::new();\n",
            "CACHE",
            "interior-mutable static `CACHE` is unsupported: its type \
             `std::sync::OnceLock<std::sync::Mutex<u32>>` holds an `UnsafeCell`, so its value \
             can change at run time",
        ),
        (
            "atomic_in_struct",
            "use core::sync::atomic::AtomicU32;\n\
             pub struct Counter { pub hits: AtomicU32 }\n\
             pub static HITS: Counter = Counter { hits: AtomicU32::new(0) };\n",
            "HITS",
            "interior-mutable static `HITS`",
        ),
        (
            "static_mut",
            "pub static mut COUNT: u32 = 0;\n",
            "COUNT",
            "mutable static `COUNT` is unsupported: its value can change at run time",
        ),
        (
            "reference",
            "pub static NAME: &str = \"name\";\n",
            "NAME",
            "static `NAME` is unsupported: provenance-bearing",
        ),
        (
            "function_pointer",
            "pub fn f() {}\npub static F: fn() = f;\n",
            "F",
            "static `F` is unsupported: provenance-bearing",
        ),
        (
            "no_mangle",
            "#[unsafe(no_mangle)]\npub static SYMBOL: u32 = 1;\n",
            "SYMBOL",
            "static `SYMBOL` with codegen or symbol attributes is unsupported",
        ),
        (
            "used",
            "#[used]\nstatic KEPT: u32 = 1;\n",
            "KEPT",
            "static `KEPT` with codegen or symbol attributes is unsupported",
        ),
        (
            "unsafe_initializer",
            "pub static RAW: u32 = unsafe { core::mem::transmute([1u8; 4]) };\n",
            "RAW",
            "unsafe blocks are unsupported in constants",
        ),
        (
            "link_section",
            "#[unsafe(link_section = \".rodata.kept\")]\npub static PLACED: u32 = 1;\n",
            "PLACED",
            "static `PLACED` with codegen or symbol attributes is unsupported",
        ),
        (
            "export_name",
            "#[unsafe(export_name = \"renamed\")]\npub static NAMED: u32 = 1;\n",
            "NAMED",
            "static `NAMED` with codegen or symbol attributes is unsupported",
        ),
        (
            "linkage",
            "#![feature(linkage)]\n#[linkage = \"weak\"]\npub static WEAK: u32 = 1;\n",
            "WEAK",
            "static `WEAK` with codegen or symbol attributes is unsupported",
        ),
        (
            "thread_local",
            "#![feature(thread_local)]\n#[thread_local]\npub static LOCAL: u32 = 1;\n",
            "LOCAL",
            "static `LOCAL` with codegen or symbol attributes is unsupported",
        ),
        (
            "foreign",
            "unsafe extern \"C\" { pub static ENVIRON: u32; }\n",
            "ENVIRON",
            "foreign static `ENVIRON` is unsupported: its initializer is unknown",
        ),
        (
            // rustc makes a static for the memory that `OUTER` points to.
            "nested",
            "pub static mut OUTER: &mut [u32] = &mut [1, 2];\n",
            "OUTER::{nested#0}",
            "it is not a `static` item of the captured crate",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let mut command = fixture.command();
        command.args(["--scope=crate", "--report-unsupported"]);
        if ["linkage", "thread_local"].contains(&name) {
            command.arg(format!("--allow-unstable-feature={name}"));
        }
        let output = command.output().unwrap();
        assert_refused(name, &fixture, &output, reason);
        let items = status(&output)["unsupported"].clone();
        let refused: Vec<_> = items
            .as_array()
            .unwrap()
            .iter()
            .filter(|entry| entry["path"] == item)
            .map(|entry| entry["reason"].as_str().unwrap())
            .collect();
        assert_eq!(refused.len(), 1, "{name}: {items}");
        assert!(refused[0].starts_with(REFUSED), "{name}: {items}");
        assert!(refused[0].contains(reason), "{name}: {items}");
    }

    // rustc evaluates every initializer, so an undefined or panicking one
    // never reaches capture.
    for (name, initializer) in
        [("overflow", "[1u8, 2][2]"), ("panic", "if true { panic!(\"no\") } else { 1 }")]
    {
        let source = format!("pub static BAD: u8 = {initializer};\n");
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        assert_eq!(status(&output)["status"], "compiler_failed", "{name}: {output:?}");
        fixture.assert_no_capture_artifacts();
    }
}

/// A body holds the bytes of a static as the target stores them: numbers in its
/// byte order, and a `usize` with the size and alignment of its pointers.
#[test]
fn statics_have_the_memory_of_the_target() {
    let source = "#![no_std]
        static WORDS: [usize; 2] = [0x0102, 3];
        static CODES: [u16; 2] = [0x0102, 0x0304];
        pub fn word(i: usize) -> usize { WORDS[i & 1] }
        pub fn code(i: usize) -> u16 { CODES[i & 1] }
    ";
    // The logarithm of the size and alignment of a pointer.
    for (target, big_endian, word) in [
        ("x86_64-unknown-linux-gnu", false, 3),
        ("s390x-unknown-linux-gnu", true, 3),
        ("armv7-unknown-linux-gnueabihf", false, 2),
        ("powerpc-unknown-linux-gnu", true, 2),
        ("msp430-none-elf", false, 1),
    ] {
        let lean = captured_with_core(target, source, &[]).lean_source();
        let holds = |numbers: [u64; 2], align: u32| {
            let bytes = numbers.into_iter().flat_map(|number| {
                let mut bytes = number.to_le_bytes()[..1 << align].to_vec();
                if big_endian {
                    bytes.reverse();
                }
                bytes
            });
            let bytes: Vec<_> =
                bytes.map(|b| format!("(Trusted.MirAst.RodataByte.init {b})")).collect();
            let memory = format!("rodataRef [{}] {align} 0 none", bytes.join(", "));
            assert_eq!(lean.matches(&memory).count(), 1, "{target}: `{memory}` in {lean}");
        };
        holds([0x0102, 3], word);
        holds([0x0102, 0x0304], 1);
    }
}

/// A table that is long enough to get a name holds the same bytes.
#[test]
fn named_tables_have_the_memory_of_the_target() {
    let source = "#![no_std]
        static CODES: [u16; 130] = {
            let mut codes = [0; 130];
            let mut i = 0;
            while i < 130 {
                codes[i] = 0x0100 + i as u16;
                i += 1;
            }
            codes
        };
        pub fn code(i: usize) -> u16 { CODES[i % 130] }
        pub fn last() -> u16 { CODES[129] }
    ";
    for (target, stored) in [
        ("x86_64-unknown-linux-gnu", u16::to_le_bytes as fn(u16) -> [u8; 2]),
        ("armv7-unknown-linux-gnueabihf", u16::to_le_bytes),
        ("powerpc-unknown-linux-gnu", u16::to_be_bytes),
    ] {
        let capture = captured_with_core(target, source, &[]);
        let lean = capture.lean_source();
        let (_, table) = lean.split_once("def rodata_0 ").expect(target);
        let bytes: Vec<u8> = table[..table.find("\n\n").unwrap()]
            .split("RodataByte.init ")
            .skip(1)
            .map(|byte| byte[..byte.find(')').unwrap()].parse().unwrap())
            .collect();
        let want: Vec<u8> = (0..130).flat_map(|i| stored(0x0100 + i)).collect();
        assert_eq!(bytes, want, "{target}");
        assert_eq!(lean.matches("rodataRef rodata_0 1 0 none").count(), 2, "{target}: {lean}");
        compile_captured_lean_if_trusted_sources_present(&capture.output.join("Captured.lean"));
    }
}

/// The Lean list of recorded bytes. `None` is a byte without a value.
pub(super) fn recorded_bytes(bytes: &[Option<u8>]) -> String {
    let byte = |byte: &Option<u8>| match byte {
        Some(b) => format!("(Trusted.MirAst.RodataByte.init {b})"),
        None => "Trusted.MirAst.RodataByte.uninit".to_owned(),
    };
    format!("[{}]", bytes.iter().map(byte).collect::<Vec<_>>().join(", "))
}

/// Check the bytes that capture records for a static, a borrowed constant, and
/// a constant used by value. All have the type `Padded`, whose field `b` is a
/// `u32`, and are made from `init` with `transmute`.
fn check_padded_constants(types: &str, init: &str, bytes: &[Option<u8>]) {
    let src = format!(
        "use core::mem::{{MaybeUninit, transmute}};
         {types}
         static STATIC: Padded = unsafe {{ transmute({init}) }};
         const CONST: MaybeUninit<Padded> = unsafe {{ transmute({init}) }};
         pub fn read_static() -> u32 {{ STATIC.b }}
         pub fn borrow_const() -> u32 {{ unsafe {{ (&CONST).assume_init_ref() }}.b }}
         pub fn use_const() -> u32 {{ let value = CONST; unsafe {{ value.assume_init() }}.b }}\n"
    );
    let fixture = Capture::new(src.as_bytes());
    let output = fixture
        .command()
        .args(["--select=read_static", "--select=borrow_const", "--select=use_const"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{} {}", stdout(&output), stderr(&output));
    let lean = fixture.lean_source();
    let bytes = recorded_bytes(bytes);
    assert_eq!(lean.matches(&bytes).count(), 3, "`{bytes}` in {lean}");
}

/// The padding of a static, of a borrowed constant, and of a constant used by
/// value has no value, although all bytes of the initializer have one. `rustc`
/// drops it in the typed copy to the constant (`-Zextra-const-ub-checks`).
#[test]
fn constants_have_no_values_in_padding() {
    check_padded_constants(
        "#[derive(Clone, Copy)] #[repr(C)] pub struct Padded { pub a: u16, pub b: u32 }",
        "[0x0403_0201u32, 0x0807_0605]",
        &[Some(1), Some(2), None, None, Some(5), Some(6), Some(7), Some(8)],
    );
}

/// The copy drops a pointer in the padding, too. So capture records a constant
/// whose initializer has a pointer there and nowhere else.
#[test]
fn constants_have_no_pointers_in_padding() {
    let types = "
        #[derive(Clone, Copy)] #[repr(C, align(16))] pub struct Padded { pub b: u32 }
        #[repr(C)] pub struct Source(pub [u32; 2], pub &'static u8);";
    let word = [Some(1), Some(0), Some(0), Some(0)];
    let bytes: Vec<_> = word.into_iter().chain([None; 12]).collect();
    check_padded_constants(types, "Source([1, 2], &7)", &bytes);
}

/// If only a part of a pointer lies in the padding, the copy would leave the
/// rest of the pointer. `rustc` rejects such a constant.
#[test]
fn refuses_a_constant_with_a_part_of_a_pointer() {
    let fixture = Capture::new(
        br#"
use core::mem::{MaybeUninit, transmute};
#[repr(C, align(8))] pub struct Padded { pub b: MaybeUninit<u32> }
static STATIC: Padded = unsafe { transmute(&7u8) };
pub fn borrow_static() -> &'static MaybeUninit<u32> { &STATIC.b }
"#,
    );
    let output = fixture.command().args(["--select=borrow_static"]).output().unwrap();
    assert_eq!(status(&output)["status"], "compiler_failed", "{output:?}");
    assert!(stderr(&output).contains("partial pointer in final value"), "{output:?}");
    fixture.assert_no_capture_artifacts();
}

/// `rustc` rejects a constant whose evaluation has undefined behavior
/// (`-Zextra-const-ub-checks`), even if its value is valid.
#[test]
fn refuses_a_constant_whose_evaluation_has_undefined_behavior() {
    let fixture = Capture::new(
        br#"
use core::mem::transmute;
const BYTES: [u8; 1] = unsafe { let flags: [bool; 1] = transmute([2u8]); transmute(flags) };
pub fn byte() -> u8 { BYTES[0] }
"#,
    );
    let output = fixture.command().args(["--select=byte"]).output().unwrap();
    assert_eq!(status(&output)["status"], "compiler_failed", "{output:?}");
    assert!(stderr(&output).contains("constructing invalid value"), "{output:?}");
    fixture.assert_no_capture_artifacts();
}

/// `--exclude-trait` never leaves out a `static`, wherever it is nested.
#[test]
fn exclude_trait_keeps_nested_statics_required() {
    let fixture = Capture::new(
        br#"
pub struct Local(pub u32);
pub fn get(l: &Local) -> u32 { l.0 }
impl core::fmt::Debug for Local {
    fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        static LABEL: [u8; 2] = *b"ok";
        let _ = LABEL[0];
        Ok(())
    }
}
"#,
    );
    let output = fixture
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{} {}", stdout(&output), stderr(&output));
    let manifest = fixture.manifest();
    let statics: Vec<_> = manifest["census"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|item| item["kind"].as_str().unwrap().starts_with("Static"))
        .collect();
    assert_eq!(statics.len(), 1, "{statics:?}");
    assert_eq!(statics[0]["required"], true, "{statics:?}");
    assert_eq!(statics[0]["selected"], true, "{statics:?}");
}
