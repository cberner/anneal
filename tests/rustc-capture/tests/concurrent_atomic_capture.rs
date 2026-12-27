// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture of `UnsafeCell<T>`, `Atomic<T>`, `Ordering`, atomic operations,
//! `spin_loop`, and `Result::{is_ok, is_err}` under `--concurrent`, plus
//! fail-closed confinement and mutual-exclusion checks.

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::{Command, Output};

use anneal_testkit::captured_lean::{elaborate_captured_lean, elaborate_with_captured_lean};
use serde_json::Value;

struct Capture {
    directory: tempfile::TempDir,
    source: PathBuf,
    output: PathBuf,
}

impl Capture {
    fn new(source: &str) -> Self {
        let directory = tempfile::tempdir().expect("create capture fixture");
        let source_path = directory.path().join("input.rs");
        std::fs::write(&source_path, source).expect("write capture fixture");
        let output = directory.path().join("output");
        Self { directory, source: source_path, output }
    }

    fn from_corpus(rel_path: &str) -> Self {
        let corpus_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../").join(rel_path);
        let source = std::fs::read_to_string(&corpus_path).expect("read corpus file");
        Self::new(&source)
    }

    fn run(&self, extra_args: &[&str]) -> Output {
        let sysroot =
            anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot");
        Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .current_dir(self.directory.path())
            .arg("capture")
            .arg("--crate-root")
            .arg(&self.source)
            .arg("--crate-name=session")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--panic=abort")
            .arg("--out-dir")
            .arg(&self.output)
            .arg("--sysroot")
            .arg(sysroot)
            .arg("--source-file")
            .arg(&self.source)
            .args(extra_args)
            .output()
            .expect("run anneal-rustc-capture")
    }

    /// The functions that a concurrent capture of the crate refuses, with the
    /// reasons.
    fn refusals(&self) -> BTreeMap<String, String> {
        let out = self.run(&["--concurrent", "--scope=crate"]);
        let report: Value = serde_json::from_slice(&out.stdout).expect("parse the report");
        assert_eq!(report["status"], "unsupported", "{report}");
        let functions = report["unsupported"].as_array().expect("a list of functions");
        let field = |function: &Value, name| function[name].as_str().unwrap().to_owned();
        functions.iter().map(|f| (field(f, "path"), field(f, "reason"))).collect()
    }

    fn manifest(&self) -> Value {
        serde_json::from_slice(
            &std::fs::read(self.output.join("capture.json")).expect("read capture manifest"),
        )
        .expect("parse capture manifest")
    }
}

#[test]
fn captures_weakmem_corpora_and_elaborates_lean() {
    let seqlock = Capture::from_corpus("tests/corpora/weakmem/seqlock.rs");
    let out = seqlock.run(&["--scope=crate", "--concurrent"]);
    assert!(
        out.status.success(),
        "seqlock capture failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let manifest = seqlock.manifest();
    assert_eq!(manifest["configuration"]["concurrent"], Value::Bool(true));
    assert_eq!(manifest["program"]["mir_profile_version"], Value::from(2));
    elaborate_captured_lean(&seqlock.output.join("Captured.lean"));

    let spinlock = Capture::from_corpus("tests/corpora/weakmem/raw_spinlock.rs");
    let out = spinlock.run(&[
        "--concurrent",
        "--select=RawSpinLock::new",
        "--select=RawSpinLock::try_lock",
        "--select=RawSpinLock::lock",
        "--select=RawSpinLock::unlock",
        "--select=RawSpinLock::try_write_guarded",
        "--select=RawSpinLock::try_read_guarded",
        "--select=RawSpinLock::lock_write_unlock",
        "--select=RawSpinLock::lock_read_unlock",
    ]);
    assert!(
        out.status.success(),
        "raw_spinlock capture failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    elaborate_captured_lean(&spinlock.output.join("Captured.lean"));

    let arc = Capture::from_corpus("tests/corpora/weakmem/arc_count.rs");
    let out = arc.run(&[
        "--concurrent",
        "--select=ArcCountCore::new",
        "--select=ArcCountCore::clone_inc",
        "--select=ArcCountCore::read_and_drop",
    ]);
    assert!(
        out.status.success(),
        "arc_count capture failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    elaborate_captured_lean(&arc.output.join("Captured.lean"));
}

#[test]
fn captures_atomic_ops_wrappers_and_atomics_ptr() {
    let fixture = Capture::new(
        "use core::cell::UnsafeCell;\n\
         use core::sync::atomic::{AtomicPtr, AtomicU64, Ordering, compiler_fence};\n\
         pub struct ReadOnly<T>(T);\n\
         pub fn ro_cell(r: &ReadOnly<UnsafeCell<u64>>, v: u64) -> u64 {\n\
             unsafe { *r.0.get() = v; *r.0.get() }\n\
         }\n\
         pub fn ro_atomic(r: &ReadOnly<AtomicU64>, v: u64) -> u64 {\n\
             let _ = r.0.fetch_and(v, Ordering::Relaxed);\n\
             let _ = r.0.fetch_or(v, Ordering::Relaxed);\n\
             let _ = r.0.fetch_xor(v, Ordering::Relaxed);\n\
             let _ = r.0.fetch_max(v, Ordering::Acquire);\n\
             let _ = r.0.fetch_min(v, Ordering::Release);\n\
             compiler_fence(Ordering::AcqRel);\n\
             r.0.swap(v, Ordering::AcqRel)\n\
         }\n\
         pub fn atomic_ptr_ops(a: &AtomicPtr<u64>, p: *mut u64) -> *mut u64 {\n\
             let _ = a.swap(p, Ordering::AcqRel);\n\
             a.load(Ordering::Acquire)\n\
         }\n\
         pub fn atomic_helpers(mut a: AtomicU64, mut c: UnsafeCell<u64>) -> u64 {\n\
             let p = a.as_ptr();\n\
             let _ = p;\n\
             *a.get_mut() = 7;\n\
             *c.get_mut() = 9;\n\
             a.into_inner() + c.into_inner()\n\
         }\n",
    );
    let out = fixture.run(&[
        "--concurrent",
        "--select=ro_cell",
        "--select=ro_atomic",
        "--select=atomic_ptr_ops",
        "--select=atomic_helpers",
    ]);
    assert!(
        out.status.success(),
        "concurrent helpers capture failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    elaborate_captured_lean(&fixture.output.join("Captured.lean"));
}

#[test]
fn refuses_concurrent_confinement_violations_and_flag_conflicts() {
    let ptr_add = Capture::new(
        "use core::cell::UnsafeCell;\n\
         pub unsafe fn bad(c: &UnsafeCell<u64>) -> *mut u64 {\n\
             unsafe { c.get().add(1) }\n\
         }\n",
    );
    let out = ptr_add.run(&["--concurrent", "--select=bad"]);
    assert!(!out.status.success(), "expected PtrAdd confinement refusal");

    let int_to_ptr = Capture::new(
        "use core::cell::UnsafeCell;\n\
         pub fn bad(_c: &UnsafeCell<u64>, x: usize) -> *mut u64 {\n\
             x as *mut u64\n\
         }\n",
    );
    let out = int_to_ptr.run(&["--concurrent", "--select=bad"]);
    assert!(!out.status.success(), "expected IntToPtr confinement refusal");

    let widen = Capture::new(
        "use core::cell::UnsafeCell;\n\
         pub fn bad(c: &UnsafeCell<u8>) -> *mut u64 {\n\
             c.get() as *mut u64\n\
         }\n",
    );
    let out = widen.run(&["--concurrent", "--select=bad"]);
    assert!(!out.status.success(), "expected widening PtrToPtr refusal");

    let conflict = Capture::new("pub fn ok() -> u8 { 0 }\n");
    let out = conflict.run(&["--concurrent", "--experimental-tree-borrows", "--select=ok"]);
    assert!(!out.status.success(), "expected clap conflict with --experimental-tree-borrows");
}

/// A pointer from `UnsafeCell::get` or `Atomic::as_ptr` reaches only its cell.
/// Through a wider one, `selected` would reach `next`, which `n` borrows. The
/// pointer of an empty slice would reach the memory behind it.
#[test]
fn refuses_operations_that_widen_a_pointer() {
    let run = |functions: &str| {
        let capture = Capture::new(&format!(
            "use core::cell::UnsafeCell;\n\
             use core::mem;\n\
             use core::ptr::{{self, NonNull}};\n\
             use core::sync::atomic::AtomicU32;\n\
             #[repr(C)]\n\
             pub struct Node {{\n\
                 pub cell: UnsafeCell<u32>,\n\
                 pub word: AtomicU32,\n\
                 pub next: u32,\n\
             }}\n\
             {functions}"
        ));
        let out = capture.run(&["--concurrent", "--scope=crate"]);
        (capture, out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned())
    };
    let node = "n: &Node";
    for (parameter, body, reason) in [
        (node, "n.cell.get().cast::<[u32; 3]>().write([1; 3])", "PtrCast cannot widen"),
        (node, "n.word.as_ptr().cast::<[u32; 2]>().write([1; 2])", "PtrCast cannot widen"),
        (
            node,
            "NonNull::new_unchecked(n.cell.get()).cast::<[u32; 3]>().as_ptr().write([1; 3])",
            "PtrCast cannot widen",
        ),
        (
            node,
            "let cell = Some(NonNull::new_unchecked(n.cell.get())); \
             cell.unwrap().cast::<[u32; 3]>().as_ptr().write([1; 3])",
            "PtrCast cannot widen",
        ),
        (
            node,
            "mem::transmute::<*mut u32, *mut [u32; 3]>(n.cell.get()).write([1; 3])",
            "Transmute cannot widen",
        ),
        (
            node,
            "(*ptr::slice_from_raw_parts_mut(n.cell.get(), 3))[2] = 1",
            "prohibit CoreCallOp::PtrSliceFromRawParts",
        ),
        (
            "s: &mut [u32]",
            "let (empty, rest) = s.split_at_mut(0); let next = &rest[0]; \
             empty.as_mut_ptr().write(1); let _borrowed = *next;",
            "prohibit CoreCallOp::SliceAsMutPtr",
        ),
        ("s: &[u32]", "let _first = s.as_ptr().read();", "prohibit CoreCallOp::SliceAsPtr"),
    ] {
        let (_, captured, stdout) =
            run(&format!("pub unsafe fn selected({parameter}) {{ unsafe {{ {body} }} }}\n"));
        assert!(!captured, "{body}: {stdout}");
        assert!(stdout.contains(reason), "{body}: {stdout}");
    }
    let (capture, captured, stdout) = run("\
        pub unsafe fn same_size(n: &Node) { unsafe { n.cell.get().cast::<i32>().write(1) } }\n\
        pub unsafe fn smaller(n: &Node) { unsafe { n.word.as_ptr().cast::<u8>().write(1) } }\n\
        pub unsafe fn same(n: &Node) {\n\
            unsafe { NonNull::new_unchecked(n.cell.get()).as_ptr().write(1) }\n\
        }\n\
        pub unsafe fn slice(p: NonNull<[u32]>) { unsafe { (*p.as_ptr())[0] = 1 } }\n\
        pub unsafe fn array(c: &UnsafeCell<[u32; 2]>) {\n\
            let p: *mut [u32] = c.get();\n\
            unsafe { (*p)[1] = 1 }\n\
        }\n\
        pub unsafe fn transmuted(n: &Node) {\n\
            unsafe { mem::transmute::<*mut u32, *mut u16>(n.cell.get()).write(1) }\n\
        }\n");
    assert!(captured, "{stdout}");
    elaborate_captured_lean(&capture.output.join("Captured.lean"));
}

/// The model knows only one address of each allocation. In a real run, the
/// address of `local` may be odd, and then `odd_local` is undefined.
#[test]
fn refuses_pointer_to_integer_casts() {
    let run = |function: &str| {
        let capture = Capture::new(&format!(
            "use core::cell::UnsafeCell;\n\
             use core::sync::atomic::AtomicU32;\n\
             {function}"
        ));
        let out = capture.run(&["--concurrent", "--scope=crate"]);
        (capture, out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned())
    };
    for function in [
        "pub fn odd_local() {\n\
             let local = 0u8;\n\
             let address = &raw const local as usize;\n\
             if address & 1 == 1 {\n\
                 unsafe { core::hint::unreachable_unchecked() }\n\
             }\n\
         }\n",
        "pub fn cell(c: &UnsafeCell<u32>) -> usize { c.get() as usize }\n",
        "pub fn atomic(a: &AtomicU32) -> u64 { a.as_ptr() as u64 }\n",
        "pub fn low_byte(c: &UnsafeCell<u32>) -> u8 { c.get() as *const u32 as u8 }\n",
        "pub fn store(c: &UnsafeCell<usize>, p: *mut u8) { unsafe { *c.get() = p as usize } }\n",
        "pub struct Odd(u8);\n\
         impl PartialEq for Odd {\n\
             fn eq(&self, _: &Odd) -> bool {\n\
                 let local = 0u8;\n\
                 &raw const local as usize & 1 == 1\n\
             }\n\
         }\n\
         pub fn differ(a: &Odd, b: &Odd) -> bool { a != b }\n",
    ] {
        let (_, captured, stdout) = run(function);
        assert!(!captured, "{function}: {stdout}");
        assert!(stdout.contains("prohibit PtrToInt casts"), "{function}: {stdout}");
    }
    let (capture, captured, stdout) =
        run("pub fn is_null(c: &UnsafeCell<u32>) -> bool { c.get().is_null() }\n");
    assert!(captured, "{stdout}");
    elaborate_captured_lean(&capture.output.join("Captured.lean"));
}

/// Functions that could read an address as an integer, or an integer as an
/// address.
const SHOWS_AN_ADDRESS: &str = r"
use core::cell::UnsafeCell;
use core::mem;
use core::ptr;
use core::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

fn leaf() {}
fn target() -> fn() { leaf }
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Holder { f: fn() }
fn holder() -> Holder { Holder { f: leaf } }
pub enum Choice { Call(fn()), Nothing }
pub enum Slot { Word(UnsafeCell<usize>), Call(fn()) }
pub enum AtomicSlot { Word(AtomicUsize), Call(fn()) }
#[repr(C)]
pub union Bits { word: usize, pointer: *mut u8 }
#[repr(C)]
pub union Code { word: usize, call: fn() }

// These store a pointer in the memory of an integer.
pub fn assign_to_cell() -> usize {
    let mut local = 0u8;
    let slot = UnsafeCell::new(0usize);
    unsafe { *(slot.get() as *mut AtomicPtr<u8>) = AtomicPtr::new(&raw mut local); *slot.get() }
}
pub fn write_to_cell() -> usize {
    let mut local = 0u8;
    let slot = UnsafeCell::new(0usize);
    let pointer = AtomicPtr::new(&raw mut local);
    unsafe { ptr::write(slot.get() as *mut AtomicPtr<u8>, pointer); *slot.get() }
}
pub fn cast_and_write() -> usize {
    let mut local = 0u8;
    let slot = UnsafeCell::new(0usize);
    let pointer = AtomicPtr::new(&raw mut local);
    unsafe { slot.get().cast::<AtomicPtr<u8>>().write(pointer); *slot.get() }
}
pub fn assign_to_local() -> usize {
    let mut local = 0u8;
    let mut slot = 0usize;
    unsafe { *(&raw mut slot as *mut AtomicPtr<u8>) = AtomicPtr::new(&raw mut local); }
    slot
}
pub fn assign_to_atomic() -> usize {
    let mut local = 0u8;
    let slot = AtomicUsize::new(0);
    unsafe { *(slot.as_ptr() as *mut AtomicPtr<u8>) = AtomicPtr::new(&raw mut local); }
    slot.load(Ordering::Relaxed)
}
pub fn assign_to_array() -> usize {
    let mut local = 0u8;
    let slot = UnsafeCell::new([0usize; 1]);
    unsafe { *(slot.get() as *mut AtomicPtr<u8>) = AtomicPtr::new(&raw mut local); }
    unsafe { (*slot.get())[0] }
}
pub fn two_steps(slot: &UnsafeCell<usize>, pointer: AtomicPtr<u8>) {
    unsafe { *(slot.get() as *mut i64 as *mut AtomicPtr<u8>) = pointer }
}
pub unsafe fn through_a_byte(slot: *mut usize) -> *mut AtomicPtr<u8> {
    slot as *mut u8 as *mut AtomicPtr<u8>
}
pub unsafe fn transmuted(slot: *mut usize) -> *mut AtomicPtr<u8> {
    unsafe { mem::transmute(slot) }
}
pub unsafe fn raw_slices(slots: *mut [usize]) -> *mut [AtomicPtr<u8>] {
    slots as *mut [AtomicPtr<u8>]
}
pub unsafe fn transmuted_slices(slots: *mut [usize]) -> *mut [AtomicPtr<u8>] {
    unsafe { mem::transmute(slots) }
}
pub unsafe fn arrays(slots: *mut [usize; 1]) -> *mut [fn(); 1] { slots as *mut [fn(); 1] }

// These read one, or copy its bytes.
pub unsafe fn load(pointer: *const AtomicPtr<u8>) -> usize {
    unsafe { (*(pointer as *const AtomicUsize)).load(Ordering::Relaxed) }
}
pub unsafe fn copy(from: *const AtomicPtr<u8>, to: *mut usize) {
    unsafe { ptr::copy(from as *const usize, to, 1) }
}
pub unsafe fn copy_nonoverlapping(from: *const AtomicPtr<u8>, to: *mut usize) {
    unsafe { ptr::copy_nonoverlapping(from, to as *mut AtomicPtr<u8>, 1) }
}
pub unsafe fn swap(a: *mut AtomicPtr<u8>, b: *mut usize) {
    unsafe { ptr::swap(a as *mut usize, b) }
}
pub unsafe fn replace(slot: *mut usize, pointer: AtomicPtr<u8>) {
    let _ = unsafe { mem::replace(&mut *(slot as *mut AtomicPtr<u8>), pointer) };
}
pub fn view(slot: &AtomicUsize) -> *mut u8 {
    unsafe { (*(slot.as_ptr() as *const AtomicPtr<u8>)).load(Ordering::Relaxed) }
}

// This reads a pointer that reaches one byte as one that reaches two.
pub unsafe fn wider(pointer: *const AtomicPtr<u8>) -> *mut [u8; 2] {
    unsafe { (*(pointer as *const AtomicPtr<[u8; 2]>)).load(Ordering::Relaxed) }
}

// These do the same with a function pointer, from thirteen places.
pub fn result() -> usize { let f = target(); unsafe { *(&raw const f as *const usize) } }
pub fn parameter(f: fn()) -> usize { unsafe { *(&raw const f as *const usize) } }
pub fn struct_result() -> usize { let h = holder(); unsafe { *(&raw const h as *const usize) } }
pub fn struct_parameter(h: Holder) -> usize { unsafe { *(&raw const h as *const usize) } }
unsafe fn read(p: *const usize) -> usize { unsafe { *p } }
pub fn argument() -> usize { let h = holder(); unsafe { read(&raw const h as *const usize) } }
pub unsafe fn pointer(h: *const Holder) -> usize { unsafe { *(h as *const usize) } }
pub fn option(o: Option<fn()>) -> usize { unsafe { *(&raw const o as *const usize) } }
pub fn array(a: [fn(); 1]) -> usize { unsafe { *(&raw const a as *const usize) } }
pub fn choice(c: Choice) -> usize { unsafe { *(&raw const c as *const usize) } }
unsafe fn put(p: *mut fn()) { unsafe { *p = leaf } }
pub fn stored() -> usize { let mut w = 0; unsafe { put(&raw mut w as *mut fn()) } w }
unsafe fn put_struct(p: *mut Holder) { unsafe { p.write(Holder { f: leaf }) } }
pub fn stored_struct() -> usize {
    let mut w = 0;
    unsafe { put_struct(&raw mut w as *mut Holder) }
    w
}
pub fn repeated() -> usize { let a = [leaf as fn(); 3]; unsafe { *(&raw const a as *const usize) } }
pub fn constants() -> usize {
    let a = [const { leaf as fn() }; 3];
    unsafe { *(&raw const a as *const usize) }
}

// The variants of these enums share their bytes.
pub fn cell_in_a_variant() -> usize {
    let mut slot = Slot::Word(UnsafeCell::new(0));
    if let Slot::Word(ref cell) = slot {
        let word = cell.get();
        slot = Slot::Call(leaf);
        return unsafe { *word };
    }
    0
}
pub fn atomic_in_a_variant() -> usize {
    let mut slot = AtomicSlot::Word(AtomicUsize::new(0));
    if let AtomicSlot::Word(ref word) = slot {
        let word = word.as_ptr();
        slot = AtomicSlot::Call(leaf);
        return unsafe { *word };
    }
    0
}
pub unsafe fn pointer_to_enum(slot: *mut Slot) { unsafe { *slot = Slot::Call(leaf) } }
pub fn constant_enum() -> Slot {
    const SLOT: Slot = Slot::Word(UnsafeCell::new(3));
    SLOT
}

// These are refused without a rule of their own.
pub fn union(pointer: *mut u8) -> usize { unsafe { Bits { pointer }.word } }
pub fn union_of_function() -> usize { unsafe { Code { call: leaf }.word } }
pub fn vec_that_grows() -> usize {
    let mut cells = vec![UnsafeCell::new(7usize)];
    let word = cells[0].get();
    cells.push(UnsafeCell::new(8));
    unsafe { *word }
}
pub fn variable() -> usize {
    static SLOT: AtomicUsize = AtomicUsize::new(3);
    SLOT.load(Ordering::Relaxed)
}
pub fn value(pointer: AtomicPtr<u8>) -> usize { unsafe { mem::transmute(pointer) } }
";

/// The model knows only one address of each allocation and of each function, so
/// no concurrent function may read one as an integer.
#[test]
fn refuses_operations_that_could_show_an_address() {
    let (pointee, variants) = (
        "cannot change the pointee from or to a type that holds an address",
        "has an enum with both a cell and an address",
    );
    let mut expected: BTreeMap<&str, &str> = [
        ("cell_in_a_variant", variants),
        ("atomic_in_a_variant", variants),
        ("pointer_to_enum", variants),
        ("constant_enum", variants),
        ("union", "contains a reference or raw pointer"),
        ("union_of_function", "outside the Profile v2 type fragment"),
        ("vec_that_grows", "interior-mutable"),
        ("variable", "references to static"),
        ("value", "unsupported cast Transmute"),
    ]
    .into();
    expected.extend(
        [
            "assign_to_cell",
            "write_to_cell",
            "cast_and_write",
            "assign_to_local",
            "assign_to_atomic",
            "assign_to_array",
            "two_steps",
            "through_a_byte",
            "transmuted",
            "raw_slices",
            "transmuted_slices",
            "arrays",
            "load",
            "copy",
            "copy_nonoverlapping",
            "swap",
            "replace",
            "view",
            "wider",
            "result",
            "parameter",
            "struct_result",
            "struct_parameter",
            "argument",
            "pointer",
            "option",
            "array",
            "choice",
            "stored",
            "stored_struct",
            "repeated",
            "constants",
        ]
        .map(|name| (name, pointee)),
    );
    let refused = Capture::new(SHOWS_AN_ADDRESS).refusals();
    for (name, reason) in &expected {
        let found = refused.get(*name).unwrap_or_else(|| panic!("{name} is captured"));
        assert!(found.contains(reason), "{name}: {found}");
    }
}

/// A pointer to a type without an address may become one to another such type.
/// A pointer to an address keeps its type, and an enum may hold a cell or an
/// address.
#[test]
fn captures_casts_that_show_no_address() {
    let capture = Capture::new(
        "use core::cell::UnsafeCell;\n\
         use core::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};\n\
         pub fn signed(c: &UnsafeCell<usize>) { unsafe { *(c.get() as *mut i64) = -1 } }\n\
         pub fn byte(a: &AtomicUsize) -> u8 { unsafe { a.as_ptr().cast::<u8>().read() } }\n\
         pub unsafe fn same(p: *mut AtomicPtr<u8>) -> *mut u8 {\n\
             unsafe { (*p.cast::<AtomicPtr<u8>>()).load(Ordering::Relaxed) }\n\
         }\n\
         pub enum Slot { Word(UnsafeCell<usize>), Byte(u8) }\n\
         pub fn cell(s: Slot) -> Slot { s }\n\
         pub enum Choice { Word(usize), Call(fn()) }\n\
         pub fn call(c: Choice) -> Choice { c }\n",
    );
    let out = capture.run(&["--concurrent", "--scope=crate"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
    elaborate_captured_lean(&capture.output.join("Captured.lean"));
}

/// Capture and the model agree on the types that hold an address. Capture
/// refuses to cast a pointer to one of them to `*mut u8`, and in Lean,
/// `Trusted.MirSemantics.tyHoldsNoAddressV2` is false for the same type.
#[test]
fn capture_and_the_model_agree_on_types_with_an_address() {
    let declarations = "\
        #[derive(Clone, Copy)] pub enum Fieldless { A, B }\n\
        #[repr(C)] pub struct Words { a: usize, b: u8 }\n\
        #[repr(C)] pub struct Holder<F> { a: usize, f: F }\n\
        pub enum Tag { A(u32), B(u8) }\n\
        pub enum Choice<F> { Call(F), Word(u32) }\n";
    let types = [
        ("usize", true),
        ("bool", true),
        ("char", true),
        ("f64", true),
        ("core::cmp::Ordering", true),
        ("core::num::NonZeroU32", true),
        ("core::arch::x86_64::__m128i", true),
        ("Fieldless", true),
        ("[u16; 4]", true),
        ("Option<u32>", true),
        ("Words", true),
        ("Tag", true),
        ("MaybeUninit<u32>", true),
        ("AtomicUsize", true),
        ("UnsafeCell<[u8; 8]>", true),
        ("F", false),
        ("[F; 2]", false),
        ("Option<F>", false),
        ("Holder<F>", false),
        ("Choice<F>", false),
        ("UnsafeCell<F>", false),
        ("AtomicPtr<u8>", false),
        ("AtomicPtr<F>", false),
    ];
    agree(declarations, &types, "p as *mut u8", "tyHoldsNoAddressV2");
}

/// They also agree on the enums that a concurrent function may not have, which
/// hold both an address and a cell.
#[test]
fn capture_and_the_model_agree_on_enums_with_an_address() {
    let declarations = "\
        pub enum Slot<F> { Word(UnsafeCell<usize>), Call(F) }\n\
        pub enum Counter<F> { Word(AtomicUsize), Call(F) }\n\
        pub enum Three<F> { Word(usize), Byte(UnsafeCell<u8>), Call(F) }\n\
        pub enum Outer<F> { Slot(Slot<F>), Nothing }\n\
        #[repr(C)] pub struct Behind<F> { word: usize, slot: Slot<F> }\n\
        pub enum Choice<F> { Word(usize), Call(F) }\n\
        pub enum Cells { Half(UnsafeCell<u32>), Word(UnsafeCell<u64>) }\n\
        #[repr(C)] pub struct Both<F> { cell: UnsafeCell<usize>, call: F }\n";
    let types = [
        ("Slot<F>", false),
        ("Counter<F>", false),
        ("Three<F>", false),
        ("Outer<F>", false),
        ("Behind<F>", false),
        ("[Slot<F>; 2]", false),
        ("[Slot<F>]", false),
        ("UnsafeCell<Slot<F>>", false),
        ("Option<Slot<F>>", false),
        ("Choice<F>", true),
        ("Cells", true),
        ("Both<F>", true),
        ("Option<UnsafeCell<usize>>", true),
        ("UnsafeCell<Choice<F>>", true),
        ("UnsafeCell<F>", true),
    ];
    let body = "{ let _ = p; core::ptr::null_mut() }";
    agree(declarations, &types, body, "tyEnumsHideAddressV2");
}

/// Checks for each of `types`, in which `F` stands for `fn()`, that a
/// concurrent capture accepts a function `p: *mut T -> *mut u8` with the body
/// `body` as `types` says, and that `Trusted.MirSemantics.<predicate>` has this
/// value for `T` in Lean. Capture refuses some of the types altogether, so the
/// Lean ones come from a capture with an `i64` in the place of the function
/// pointer, which `call` puts back.
fn agree(declarations: &str, types: &[(&str, bool)], body: &str, predicate: &str) {
    let mut source = format!(
        "use core::cell::UnsafeCell;\n\
         use core::mem::MaybeUninit;\n\
         use core::sync::atomic::{{AtomicPtr, AtomicUsize}};\n\
         {declarations}\
         type F = fn();\n"
    );
    for (i, (ty, _)) in types.iter().enumerate() {
        source += &format!("pub unsafe fn one_{i}(p: *mut {ty}) -> *mut u8 {{ {body} }}\n");
    }
    let parameters: Vec<_> =
        types.iter().enumerate().map(|(i, (ty, _))| format!("_{i}: *mut {ty}")).collect();
    let all = format!("pub unsafe fn all({}) {{}}\n", parameters.join(", "));

    let refused = Capture::new(&source).refusals();
    for (i, (ty, accepted)) in types.iter().enumerate() {
        assert_eq!(!refused.contains_key(&format!("one_{i}")), *accepted, "{ty}: {refused:?}");
    }

    let capture = Capture::new(&(source.replace("type F = fn();", "type F = i64;") + &all));
    let out = capture.run(&["--concurrent", "--select=all"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
    let expected: Vec<_> = types.iter().map(|(_, accepted)| accepted.to_string()).collect();
    let check = format!(
        "import Trusted.MirSemantics.Boundary\n\
         import Captured\n\
         open Trusted.MirAst Trusted.MirSemantics\n\
         mutual\n\
         noncomputable def call : MirTy → MirTy\n\
           | .int .i64 true => .fnPtr 1\n\
           | .rawPtr m ty => .rawPtr m (call ty)\n\
           | .slice ty => .slice (call ty)\n\
           | .array ty n => .array (call ty) n\n\
           | .option ty => .option (call ty)\n\
           | .unsafeCell ty => .unsafeCell (call ty)\n\
           | .atomic ty => .atomic (call ty)\n\
           | .struct_ l tys => .struct_ l (calls tys)\n\
           | .adtEnum l tys => .adtEnum l (calls tys)\n\
           | ty => ty\n\
         noncomputable def calls : List MirTy → List MirTy\n\
           | [] => []\n\
           | ty :: tys => call ty :: calls tys\n\
         end\n\
         noncomputable def holds : MirTy → Bool\n\
           | .rawPtr _ ty => {predicate} (call ty)\n\
           | _ => false\n\
         example : (Captured.program.bodies.flatMap fun body =>\n\
             (body.locals.drop 1).map holds) = [{}] := rfl\n",
        expected.join(", ")
    );
    elaborate_with_captured_lean(
        &capture.output.join("Captured.lean"),
        &["Trusted/MirSemantics/Boundary"],
        &check,
    );
}

/// `--concurrent` selection of every `Mutex` method in the futex corpora.
const FUTEX_MUTEX_ARGS: [&str; 8] = [
    "--concurrent",
    "--select=sys::sync::mutex::futex::Mutex::new",
    "--select=sys::sync::mutex::futex::Mutex::try_lock",
    "--select=sys::sync::mutex::futex::Mutex::lock",
    "--select=sys::sync::mutex::futex::Mutex::lock_contended",
    "--select=sys::sync::mutex::futex::Mutex::spin",
    "--select=sys::sync::mutex::futex::Mutex::unlock",
    "--select=sys::sync::mutex::futex::Mutex::wake",
];

#[test]
fn captures_futex_mutex_corpora_as_os_sync_and_elaborates_lean() {
    for corpus in ["futex_mutex.rs", "futex_mutant_lost_wake.rs", "futex_mutant_relaxed.rs"] {
        let fixture = Capture::from_corpus(&format!("tests/corpora/weakmem/{corpus}"));
        let out = fixture.run(&FUTEX_MUTEX_ARGS);
        assert!(
            out.status.success(),
            "{corpus} capture failed: {}",
            String::from_utf8_lossy(&out.stdout)
        );
        let manifest = fixture.manifest();
        assert_eq!(manifest["configuration"]["concurrent"], Value::Bool(true));
        let captured = fixture.output.join("Captured.lean");
        let lean = std::fs::read_to_string(&captured).expect("read Captured.lean");
        for eff in ["futexWait", "futexWake"] {
            let needle =
                format!("Trusted.MirAst.TerminatorKind.osSync Trusted.MirAst.FutexEff.{eff}");
            assert!(lean.contains(&needle), "{corpus}: missing `{needle}`");
        }
        elaborate_captured_lean(&captured);
    }
}

#[test]
fn refuses_futex_calls_outside_concurrent_and_unauthenticated_declarations() {
    // Without `--concurrent`, the futex corpus stays refused.
    let sequential = Capture::from_corpus("tests/corpora/weakmem/futex_mutex.rs");
    let out = sequential.run(&FUTEX_MUTEX_ARGS[1..]);
    assert!(!out.status.success(), "expected sequential futex capture refusal");

    // A declaration at the authenticated path with another signature.
    let mismatched = Capture::new(
        "use core::sync::atomic::AtomicU32;\n\
         pub mod sys {\n\
             pub mod futex {\n\
                 use core::sync::atomic::AtomicU32;\n\
                 unsafe extern \"Rust\" {\n\
                     pub safe fn futex_wait(futex: &AtomicU32, expected: u64) -> bool;\n\
                 }\n\
             }\n\
         }\n\
         pub fn wait(f: &AtomicU32) -> bool {\n\
             sys::futex::futex_wait(f, 2)\n\
         }\n",
    );
    let out = mismatched.run(&["--concurrent", "--select=wait"]);
    assert!(!out.status.success(), "expected mismatched futex signature refusal");

    // The right signature at a path outside `sys::futex`.
    let unauthenticated = Capture::new(
        "use core::sync::atomic::AtomicU32;\n\
         pub mod os {\n\
             use core::sync::atomic::AtomicU32;\n\
             unsafe extern \"Rust\" {\n\
                 pub safe fn futex_wake(futex: &AtomicU32) -> bool;\n\
             }\n\
         }\n\
         pub fn wake(f: &AtomicU32) -> bool {\n\
             os::futex_wake(f)\n\
         }\n",
    );
    let out = unauthenticated.run(&["--concurrent", "--select=wake"]);
    assert!(!out.status.success(), "expected unauthenticated futex path refusal");
}

/// `as_chunks` splits a slice of byte arrays, but not of atomic arrays: the
/// model refuses array elements with interior mutability.
#[test]
fn refuses_as_chunks_on_atomic_arrays() {
    let split = |elem: &str| {
        let capture = Capture::new(&format!(
            "pub fn selected(d: &[[{elem}; 2]]) -> usize {{ d.as_chunks::<4>().1.len() }}\n"
        ));
        let out = capture.run(&["--concurrent", "--select=selected"]);
        (out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned())
    };
    let (captured, stdout) = split("u8");
    assert!(captured, "{stdout}");
    let (captured, stdout) = split("core::sync::atomic::AtomicU8");
    assert!(!captured, "{stdout}");
    assert!(stdout.contains("invalid CoreCall SliceAsChunks"), "{stdout}");
}
