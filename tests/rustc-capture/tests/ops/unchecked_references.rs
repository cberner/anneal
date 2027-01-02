// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Ways to get a reference, a `Box`, or a `Vec` that the borrow checker does
//! not check.

use crate::common::*;

const TREE_BORROWS: &str = "--experimental-tree-borrows";

/// No rule of the model notices a write to the bytes of an `Arc<[u8]>`. So
/// capture has to refuse each function that could get at the pointer in one
/// (#252). The library gives it away in several ways. Capture does not know
/// these methods, or refuses their receiver. It knows `deref` and `as_ref`, but
/// they may not be in a program with raw pointers.
#[test]
fn no_function_uses_the_pointer_of_a_byte_arc_under_tree_borrows() {
    let source = r#"
use std::{mem::transmute, sync::Arc};
pub fn cast(a: &Arc<[u8]>) {
    let p = unsafe { transmute::<&Arc<[u8]>, &*mut u8>(a) };
    unsafe { *(*p).add(16) = 9 }
}
pub fn raw(a: &Arc<[u8]>) {
    let p = &raw const *a as *const *mut u8;
    unsafe { *(*p).add(16) = 9 }
}
pub fn as_ptr(a: &Arc<[u8]>) { unsafe { *(Arc::as_ptr(a) as *mut u8) = 9 } }
pub fn into_raw(a: Arc<[u8]>) { unsafe { *(Arc::into_raw(a) as *mut u8) = 9 } }
pub fn get_mut(a: &mut Arc<[u8]>) { Arc::get_mut(a).unwrap()[0] = 9 }
pub fn make_mut(a: &mut Arc<[u8]>) { Arc::make_mut(a)[0] = 9 }
"#;
    let reference = "Arc<[u8]> requires a shared reference";
    let reasons = [
        ("cast", "unsupported cast Transmute from Ref { mutability: Shared, pointee: Struct("),
        ("raw", reference),
        ("as_ptr", "unsupported core/alloc call `alloc::sync::Arc::<T, A>::as_ptr`"),
        ("into_raw", "unsupported core/alloc call `alloc::sync::Arc::<T>::into_raw`"),
        ("get_mut", reference),
        ("make_mut", reference),
    ];
    each_refused(source, &[TREE_BORROWS], &reasons);
    for bytes in ["&raw const **a", "&raw const *a.as_ref()"] {
        let source = format!(
            "pub fn cast(a: &std::sync::Arc<[u8]>) {{ unsafe {{ *({bytes} as *mut u8) = 9 }} }}"
        );
        let report = refused(&source, &[TREE_BORROWS]);
        assert!(report.contains("combines Arc<[u8]> with a potentially writable or raw alias"));
    }
}

/// The pointer of a `Box` without bytes can lead into other memory. The model
/// does not check what a run uses it for, because capture refuses each function
/// that could use it.
#[test]
fn no_function_uses_the_pointer_of_a_box_without_bytes_under_tree_borrows() {
    let source = r#"
use std::mem::transmute;
pub fn raw(b: &Box<()>) -> u8 {
    let p: *const () = &raw const **b;
    unsafe { *(p as *const u8) }
}
pub fn reference(b: &Box<()>) -> u8 { **unsafe { transmute::<&Box<()>, &&u8>(b) } }
pub fn slice(b: &Box<[u8]>) -> u8 {
    let bytes = unsafe { transmute::<&Box<[u8]>, &&[u8]>(b) };
    bytes[0]
}
"#;
    let cast = "unsupported cast Transmute from Ref { mutability: Shared, pointee: Box ";
    let reasons =
        [("raw", "body mixes Box and raw-pointer locals"), ("reference", cast), ("slice", cast)];
    each_refused(source, &[TREE_BORROWS], &reasons);
}

/// Each function gets one of its own, and `bodyMayBreakRefsTb` in
/// `Trusted.MirSemantics.State` does not look for it.
const UNCOUNTED: &str = r#"
use std::{
    cell::Cell,
    mem::{ManuallyDrop, transmute, transmute_copy},
    ptr::NonNull,
};

pub union Address<'a> { number: usize, reference: &'a u8 }
pub struct Shared(Cell<u8>);
unsafe impl Sync for Shared {}
static mut BYTE: u8 = 1;
static CELL: Shared = Shared(Cell::new(1));

pub fn non_null<'a>(mut p: NonNull<u8>) -> &'a mut u8 { unsafe { p.as_mut() } }
pub fn box_from_raw(p: *mut u8) -> Box<u8> { unsafe { Box::from_raw(p) } }
pub fn box_leak<'a>(b: Box<u8>) -> &'a mut u8 { Box::leak(b) }
pub fn vec_from_raw(p: *mut u8) -> Vec<u8> { unsafe { Vec::from_raw_parts(p, 1, 1) } }
pub fn vec_set_len(v: &mut Vec<u8>, n: usize) { unsafe { v.set_len(n) } }
pub fn vec_leak<'a>(v: Vec<u8>) -> &'a mut [u8] { v.leak() }
pub fn take(v: &mut ManuallyDrop<Vec<u8>>) -> Vec<u8> { unsafe { ManuallyDrop::take(v) } }
pub fn copy<'a>(r: &u8) -> &'a u8 { unsafe { transmute_copy(&r) } }
pub fn union<'a>(number: usize) -> &'a u8 { unsafe { Address { number }.reference } }
pub fn from_int<'a>(x: usize) -> &'a u8 { unsafe { transmute(x) } }
pub fn from_box<'a>(b: Box<u8>) -> &'a mut u8 { unsafe { transmute(b) } }
pub fn to_box(r: &mut u8) -> Box<u8> { unsafe { transmute(r) } }
#[allow(static_mut_refs)]
pub fn mutable_static<'a>() -> &'a mut u8 { unsafe { &mut BYTE } }
pub fn cell_static<'a>() -> &'a Shared { &CELL }
pub fn to_str(x: &[u8]) -> &str { unsafe { std::str::from_utf8_unchecked(x) } }
pub fn str_bytes(x: &mut str) -> &mut [u8] { unsafe { x.as_bytes_mut() } }
pub fn aligned(x: &mut [u8]) -> &mut [u16] { unsafe { x.align_to_mut().1 } }
"#;

/// The end of a run asks nothing if `bodyMayBreakRefsTb` finds no body that can
/// break a reference. It may ignore these functions because capture refuses
/// them. If this test fails because one of them is captured, first make
/// `bodyMayBreakRefsTb` count what that function does.
#[test]
fn body_may_break_refs_tb_ignores_only_refused_functions() {
    let reasons = [
        ("non_null", "unsupported type: std::ptr::NonNull<u8>"),
        ("box_from_raw", "body mixes Box and raw-pointer locals"),
        ("box_leak", "unsupported core/alloc call `alloc::boxed::Box::<T, A>::leak`"),
        ("vec_from_raw", "unsupported core/alloc call `alloc::vec::Vec::<T>::from_raw_parts`"),
        ("vec_set_len", "unsupported core/alloc call `alloc::vec::Vec::<T, A>::set_len`"),
        ("vec_leak", "unsupported core/alloc call `alloc::vec::Vec::<T, A>::leak`"),
        ("take", "core::mem::manually_drop::ManuallyDrop::<T>::take`"),
        ("copy", "unsupported core/alloc call `core::mem::transmute_copy`"),
        ("union", "contains a reference or raw pointer"),
        ("from_int", "unsupported cast Transmute from Int("),
        ("from_box", "unsupported cast Transmute from Box "),
        ("to_box", "unsupported cast Transmute from Ref "),
        ("mutable_static", "references to static `BYTE`"),
        ("cell_static", "references to static `CELL`"),
        ("to_str", "core::str::converts::from_utf8_unchecked`"),
        ("str_bytes", "core::str::<impl str>::as_bytes_mut`"),
        ("aligned", "core::slice::<impl [T]>::align_to_mut`"),
    ];
    each_refused(UNCOUNTED, &[TREE_BORROWS], &reasons);
}

/// A `NonNull` that is captured is a raw pointer in the model, which
/// `bodyMayBreakRefsTb` counts.
#[test]
fn body_may_break_refs_tb_counts_a_captured_non_null() {
    let source = "pub fn f(x: &mut u8) { unsafe { std::ptr::NonNull::new_unchecked(x) }; }";
    let (manifest, _) = captured(source, &[TREE_BORROWS]);
    let tys = body(&manifest, "f")["local_tys"].as_array().unwrap();
    assert!(tys.iter().any(|ty| ty["kind"] == "raw_ptr"), "{tys:?}");
}

/// Names each function of `source` that the capture marks, because `unsafe`
/// code in it can give a reference a lifetime that nothing checks (#142).
fn with_unchecked_lifetimes(source: &str, args: &[&str]) -> Vec<String> {
    let (manifest, _) = captured(source, args);
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let marked = bodies.iter().filter(|body| {
        let mark = body.get("unchecked_lifetimes");
        assert!(mark.is_none_or(|mark| mark == true), "{mark:?}");
        mark.is_some()
    });
    let mut names: Vec<_> = marked
        .map(|body| body["identity"].as_str().unwrap().rsplit("::").next().unwrap().into())
        .collect();
    names.sort_unstable();
    names
}

/// Without raw pointers, only a `transmute` can make up a lifetime.
#[test]
fn profile_v2_marks_each_body_that_makes_up_a_lifetime() {
    let source = r#"
use core::mem::transmute;
pub struct Name<'a>(pub &'a [u8]);
pub fn longer<'a>(x: &u8) -> &'a u8 { unsafe { transmute(x) } }
pub fn stored<'a>(to: &mut &'a u8, x: &u8) { *to = unsafe { transmute::<&u8, &'a u8>(x) } }
pub fn caller<'a>(x: &u8) -> &'a u8 { longer(x) }
pub fn plain<'a>(to: &mut &'a u8, x: &'a u8) -> &'a u8 { *to = x; x }
pub fn number(x: u32) -> f32 { unsafe { transmute(x) } }
pub fn name<'a>(x: &'a [u8]) -> Name<'a> { Name(x) }
"#;
    assert_eq!(with_unchecked_lifetimes(source, &[]), ["longer", "stored"]);
}

/// A raw pointer has no lifetime. So a borrow through one has any, and a cast
/// of one that leads to references can give these any.
#[test]
fn tree_borrows_marks_each_body_that_makes_up_a_lifetime() {
    let source = r#"
use core::mem::transmute;
#[derive(Clone, Copy)]
pub struct Name<'a>(pub &'a u8);
pub struct Pair { a: u8, b: u8 }
pub fn renamed<'a>(x: Name<'_>) -> Name<'a> { unsafe { transmute(x) } }
pub fn shared<'a>(x: &u8) -> &'a u8 { unsafe { &*(x as *const u8) } }
pub fn unique<'a>(x: &mut Pair) -> &'a mut u8 { let p = x as *mut Pair; unsafe { &mut (*p).b } }
pub unsafe fn slice<'a>(p: *const u8) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(p, 1) }
}
pub fn read<'a>(x: &&u8) -> &'a u8 { unsafe { *(x as *const &u8 as *const &'a u8) } }
pub fn write(to: &mut &u8, x: &u8) {
    unsafe { *(to as *mut &u8 as *mut *const u8) = x }
}
pub fn bytes(x: &mut [u8; 2]) -> u8 {
    let p = x as *mut [u8; 2] as *mut u8;
    unsafe { *p = 1; *p.add(1) }
}
fn same(x: &u8) -> &u8 { x }
pub fn called<'a>(x: &u8) -> &'a u8 {
    let f: fn(&u8) -> &u8 = same;
    let p = &raw const f as *const fn(&u8) -> &'a u8;
    unsafe { (*p)(x) }
}
pub fn number(x: u32) -> f32 { unsafe { transmute(x) } }
pub fn field(x: &Pair) -> &u8 { &x.a }
"#;
    let marked = ["called", "read", "renamed", "shared", "slice", "unique", "write"];
    assert_eq!(with_unchecked_lifetimes(source, &[TREE_BORROWS]), marked);
}
