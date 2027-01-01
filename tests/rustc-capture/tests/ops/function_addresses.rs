// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Under Tree Borrows a raw pointer can access the address of a function or of
//! a vtable. The model numbers them, so no operation may move or split one.

use crate::common::*;

const TREE_BORROWS: &str = "--experimental-tree-borrows";

/// `movesFnAddressTb` in `Trusted.MirSemantics.Step.CoreDispatchV2` does not
/// look for these functions. The first ones use the address of a function (or
/// of data) as a number, or turn it into the other kind of pointer. The last
/// ones would let a raw pointer access the address of a vtable.
const UNSEEN: &str = r#"
use std::{mem::transmute, ptr};

pub trait Speak { fn speak(&self) -> u8; }
pub struct Speaker<'a>(&'a dyn Speak);

pub fn addr(p: *const u8) -> usize { p.addr() }
pub fn with_addr(p: *const u8, n: usize) -> *const u8 { p.with_addr(n) }
pub fn map_addr(p: *const u8) -> *const u8 { p.map_addr(|n| n + 1) }
pub fn align_offset(p: *const u8) -> usize { p.align_offset(2) }
pub fn offset_from(p: *const u8, q: *const u8) -> isize { unsafe { p.offset_from(q) } }
pub fn less(p: *const u8, q: *const u8) -> bool { p < q }
pub fn without_provenance(n: usize) -> *const u8 { ptr::without_provenance(n) }
pub fn cast(f: fn()) -> *const u8 { f as *const u8 }
pub fn transmuted(f: fn()) -> *const u8 { unsafe { transmute(f) } }
pub fn from_data(p: *const u8) -> fn() { unsafe { transmute(p) } }
pub fn in_reference(r: &mut &dyn Speak) -> *mut [usize; 2] { &raw mut *r as *mut [usize; 2] }
pub fn in_local(r: &dyn Speak) -> *const [usize; 2] { &raw const r as *const [usize; 2] }
pub fn in_raw(r: *const dyn Speak) -> *const [usize; 2] { &raw const r as *const [usize; 2] }
pub fn in_struct(r: &mut Speaker) -> *mut [usize; 2] { &raw mut *r as *mut [usize; 2] }
pub fn in_option(r: &mut Option<&dyn Speak>) -> *mut [usize; 2] { &raw mut *r as *mut [usize; 2] }
pub fn in_array(r: &mut [&dyn Speak; 1]) -> *mut [usize; 2] { &raw mut *r as *mut [usize; 2] }
pub fn in_tuple(r: &mut (&dyn Speak, u8)) -> *mut [usize; 2] { &raw mut *r as *mut [usize; 2] }
pub fn in_box(r: &mut Box<dyn Speak>) -> *mut [usize; 2] { &raw mut *r as *mut [usize; 2] }
"#;

/// If this test fails because one of the functions is captured, make sure that
/// the address of a function or vtable cannot become that of another one
/// through it. `movesFnAddressTb` is the rule for the operations that are
/// captured.
#[test]
fn moves_fn_address_tb_ignores_only_refused_operations() {
    let vtable = "pointee: DynTrait";
    let reasons = [
        ("addr", "core::ptr::const_ptr::<impl *const T>::addr`"),
        ("with_addr", "core::ptr::const_ptr::<impl *const T>::with_addr`"),
        ("map_addr", "closure value escapes into a call of FnDef("),
        ("align_offset", "core::ptr::const_ptr::<impl *const T>::align_offset`"),
        ("offset_from", "core::ptr::const_ptr::<impl *const T>::offset_from`"),
        ("less", "invalid comparison operand or destination types for Lt: (RawPtr "),
        ("without_provenance", "core::ptr::without_provenance`"),
        ("cast", "unsupported cast kind: FnPtrToPtr"),
        ("transmuted", "unsupported cast Transmute from FnPtr "),
        ("from_data", "unsupported cast Transmute from RawPtr "),
        ("in_reference", vtable),
        ("in_local", vtable),
        ("in_raw", vtable),
        ("in_struct", vtable),
        ("in_option", vtable),
        ("in_array", vtable),
        ("in_tuple", vtable),
        ("in_box", vtable),
    ];
    each_refused(UNSEEN, &[TREE_BORROWS], &reasons);
}

/// A pointer in a packed struct can lie across two pointers of an array.
const PACKED: &str = r#"
#[repr(C, packed(4))] pub struct Raw { a: u32, p: *const u8 }
#[repr(C, packed(4))] pub struct Function { a: u32, f: fn() -> u8 }
#[repr(C, packed(4))] pub struct Reference<'a> { a: u32, r: &'a u8 }
#[repr(C, packed)] pub struct Nested { a: u8, f: [Option<fn() -> u8>; 2] }
#[repr(C)] pub struct Outer { a: u64, raw: Raw }

pub unsafe fn raw(q: *mut Raw, p: *const u8) { unsafe { (*q).p = p } }
pub unsafe fn function(q: *const Function) -> u8 { let f = unsafe { (*q).f }; f() }
pub fn reference(q: &Reference) -> u8 { q.a as u8 }
pub unsafe fn nested(q: *const Nested) -> u8 { unsafe { (*q).a } }
pub unsafe fn outer(q: *const Outer) -> u64 { unsafe { (*q).a } }
"#;

#[test]
fn tree_borrows_refuses_pointers_in_packed_structs() {
    let reason = "reaches a pointer in a packed struct";
    let reasons = ["raw", "function", "reference", "nested", "outer"].map(|name| (name, reason));
    each_refused(PACKED, &[TREE_BORROWS], &reasons);
    // Without pointers in it, a packed struct is captured, and so is one with
    // pointers that is aligned like one.
    let accepted = r#"
        #[repr(C, packed)] pub struct Plain { a: u8, b: u32 }
        #[repr(C, packed(8))] pub struct Aligned { a: u32, p: *const u8 }
        pub fn plain(q: &mut Plain) { let p = &raw mut *q; unsafe { (*p).b = 1 } }
        pub fn many(v: &mut Vec<Plain>, x: Plain) -> usize { v.push(x); v.len() }
        pub unsafe fn aligned(q: *mut Aligned, p: *const u8) { unsafe { (*q).p = p } }
    "#;
    captured(accepted, &[TREE_BORROWS]);
}
