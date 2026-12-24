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
        ("box_from_raw", "body mixes Vec/Box heap-handle and raw-pointer locals"),
        ("box_leak", "unsupported core/alloc call `alloc::boxed::Box::<T, A>::leak`"),
        ("vec_from_raw", "body mixes Vec/Box heap-handle and raw-pointer locals"),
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
