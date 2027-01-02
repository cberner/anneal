// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! What a function leaves to its caller under Tree Borrows. Miri finds no
//! undefined behavior in the unsound functions here, only in a caller that uses
//! what they leave. The Lean machine runs a function without a caller, so it
//! refuses them at their end.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanPtrVal, LeanQuery,
        LeanVal, LegOutcome,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::{
    prov_scalar_and_ptr_splice_probes::{
        LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case, observed_to_leg, ptr_arg,
        render_lean_query_literal, scalar_val, slice_arg,
    },
    slice_raw_parts_tb_probes::BATCH_TB_LEAN_PREAMBLE,
};

const RUN_END_DEFS: &str = r#"
use core::{
    cell::{Cell, UnsafeCell},
    mem::transmute,
    num::{NonZeroI8, NonZeroU8, NonZeroUsize},
    ops::Range,
    ptr::{self, NonNull},
    slice,
};

// References that a function stores behind an argument.

pub fn store_local<'a>(p: &mut &'a u8, x: u8) {
    let local = x;
    *p = unsafe { &*(&raw const local) };
}

pub struct Holder<'a>(&'a u8);

pub fn store_holder<'a>(p: &mut Holder<'a>, x: u8) {
    *p = unsafe { transmute::<Holder<'_>, Holder<'a>>(Holder(&x)) };
}

fn forever(x: &u8) -> &'static u8 {
    unsafe { &*(&raw const *x) }
}

pub fn store_by_fn(p: &mut &u8, x: u8) {
    let make: fn(&u8) -> &'static u8 = forever;
    *p = make(&x);
}

pub fn store_constant(p: &mut &u8) {
    let p = &raw mut *p;
    unsafe { *p = &5 };
}

pub fn store_flag<'a>(p: &mut &'a mut u8, flag: &'a mut bool) {
    let flag = &raw mut *flag;
    *p = unsafe { &mut *(flag as *mut u8) };
}

pub fn store_disabled<'a>(p: &mut &'a mut u8, x: &'a mut u8) {
    let x = &raw mut *x;
    unsafe {
        *p = &mut *x;
        *x = 5;
    }
}

pub fn store_frozen<'a>(p: &mut &'a mut u8, x: &'a mut u8) {
    let shared = &*x;
    *p = unsafe { &mut *(&raw const *shared as *mut u8) };
}

pub fn store_and_return<'a>(p: &mut &'a mut u8, x: &'a mut u8) -> &'a mut u8 {
    let x = &raw mut *x;
    unsafe {
        *p = &mut *x;
        &mut *x
    }
}

pub fn copy_ref<'a>(p: &mut &'a mut u8, q: &mut &'a mut u8) {
    let to = &raw mut *p as *mut *mut u8;
    let from = &raw const *q as *const *mut u8;
    unsafe { *to = *from };
}

pub fn swap_refs<'a>(p: &mut &'a mut u8, q: &mut &'a mut u8) {
    let p = &raw mut *p as *mut *mut u8;
    let q = &raw mut *q as *mut *mut u8;
    unsafe {
        let old = *p;
        *p = *q;
        *q = old;
    }
}

pub struct Named<'a> {
    name: &'a u8,
    id: u8,
}

pub fn name_itself(x: &mut Named<'_>) {
    let id = &raw const x.id;
    x.name = unsafe { &*id };
}

// Values that a function writes.

pub fn store_byte(flag: &mut bool, byte: u8) {
    let p = &raw mut *flag;
    unsafe { *(p as *mut u8) = byte };
}

pub fn store_cell_byte(flag: &mut Cell<bool>, byte: u8) {
    let p = &raw mut *flag;
    unsafe { *(p as *mut u8) = byte };
}

// References that a function returns.

pub fn make_mut(x: &u8) -> &mut u8 {
    let p = &raw const *x;
    unsafe { &mut *(p as *mut u8) }
}

pub fn as_byte(flag: &mut bool) -> &mut u8 {
    let p = &raw mut *flag;
    unsafe { &mut *(p as *mut u8) }
}

pub fn as_flag(flag: &mut bool) -> &mut bool {
    let p = &raw mut *flag;
    unsafe { &mut *p }
}

pub fn shared_as_cell(x: &u8) -> &Cell<u8> {
    let p = &raw const *x;
    unsafe { &*(p as *const Cell<u8>) }
}

pub fn mut_as_cell(x: &mut u8) -> &Cell<u8> {
    let p = &raw mut *x;
    unsafe { &*(p as *const Cell<u8>) }
}

pub fn frozen_as_cell(x: &mut u8) -> &Cell<u8> {
    let shared = &*x;
    unsafe { &*(&raw const *shared as *const Cell<u8>) }
}

pub fn cell_from_mut(x: &Cell<u8>) -> &Cell<u8> {
    let p = &raw mut *unsafe { &mut *x.as_ptr() };
    unsafe { &*(p as *const Cell<u8>) }
}

pub fn cell_as_shared(x: &Cell<u8>) -> &u8 {
    unsafe { &*x.as_ptr() }
}

pub fn cell_as_mut(x: &Cell<u8>) -> &mut u8 {
    unsafe { &mut *x.as_ptr() }
}

pub fn inside_cell(x: &mut Cell<u8>) -> &mut u8 {
    unsafe { &mut *x.as_ptr() }
}

pub struct Window<'a> {
    byte: &'a mut u8,
    reads: Cell<usize>,
}

pub fn window_byte<'a>(x: &'a Window<'_>) -> &'a u8 {
    let p: *const u8 = &*x.byte;
    unsafe { &*p }
}

pub fn byte_at<'a>(bytes: &'a [u8; 8], at: &Cell<usize>) -> &'a u8 {
    let p = bytes.as_ptr();
    unsafe { &*p.add(at.get() % 8) }
}

// Functions that are sound because of what their module knows.

#[repr(C)]
pub struct Slot {
    used: Cell<bool>,
    value: UnsafeCell<u8>,
}

pub fn slot_get(slot: &Slot) -> Option<&u8> {
    if slot.used.get() { Some(unsafe { &*slot.value.get() }) } else { None }
}

pub fn slot_take(slot: &Slot) -> Option<&mut u8> {
    if slot.used.replace(true) { None } else { Some(unsafe { &mut *slot.value.get() }) }
}

pub fn payload(x: &mut Option<u32>) -> Option<&mut u32> {
    let p = &raw mut *x;
    match unsafe { &mut *p } {
        Some(value) => Some(value),
        None => None,
    }
}

pub fn store_payload<'a>(p: &mut &'a mut u8, x: &'a mut Option<u8>) {
    let x = &raw mut *x;
    if let Some(value) = unsafe { &mut *x } {
        *p = value;
    }
}

pub fn store_inner<'a>(p: &'a mut &mut u8, q: &mut &'a mut u8) {
    let inner = &raw mut **p;
    *q = unsafe { &mut *inner };
}

pub fn count(done: &Cell<bool>, count: &Cell<u8>) {
    let p = count.as_ptr();
    unsafe { *p = if done.get() { 5 } else { 0 } };
}

pub fn count_beside(count: &Cell<u8>, seen: &mut &u8) -> u8 {
    let p = count.as_ptr();
    unsafe { *p += 1 };
    **seen
}

// A function that writes next to a reference.

#[repr(C)]
pub struct Config<'a> {
    verbose: &'a bool,
    level: u8,
}

pub fn set_level(config: &mut Config<'_>, level: u8) {
    config.level = level;
}

pub fn set_level_raw(config: &mut Config<'_>, level: u8) {
    let p = &raw mut config.level;
    unsafe { *p = level };
}

// Functions that use memory next to the place that they got.

pub fn write_beside(first: &mut u8) {
    let both = &raw mut *first as *mut [u8; 2];
    unsafe { (*both)[1] = 2 };
}

pub fn read_beside(first: &u8) -> u8 {
    let both = &raw const *first as *const [u8; 2];
    unsafe { (*both)[1] }
}

pub fn write_beside_stored(first: &mut &mut u8) {
    let both = &raw mut **first as *mut [u8; 2];
    unsafe { (*both)[1] = 2 };
}

pub fn read_beside_stored(first: &&u8) -> u8 {
    let both = &raw const **first as *const [u8; 2];
    unsafe { (*both)[1] }
}

pub fn write_beside_nothing(nothing: &mut [u8; 0]) {
    let byte = &raw mut *nothing as *mut u8;
    unsafe { *byte = 2 };
}

pub fn cell_beside(first: &Cell<u8>) -> &Cell<u8> {
    let both = &raw const *first as *const [Cell<u8>; 2];
    unsafe { &(*both)[1] }
}

pub fn widen(first: &mut u8) -> &mut [u8] {
    unsafe { slice::from_raw_parts_mut(first, 2) }
}

pub fn next(first: &mut u8) -> &mut u8 {
    unsafe { &mut *(&raw mut *first).add(1) }
}

pub fn beside_nothing(nothing: &mut [u8; 0]) -> &mut u8 {
    unsafe { &mut *(&raw mut *nothing as *mut u8) }
}

// The same for each other way in which an argument can lead to a pointer.

fn write_second(first: *mut u8) {
    unsafe { (*(first as *mut [u8; 2]))[1] = 2 };
}

pub fn write_beside_option(first: Option<&mut u8>) {
    if let Some(first) = first {
        write_second(first)
    }
}

pub fn write_beside_part(first: (&mut u8, u8)) {
    write_second(first.0)
}

pub struct First<'a>(&'a mut u8);

pub fn write_beside_field(first: First<'_>) {
    write_second(first.0)
}

pub fn write_beside_raw(first: *mut u8) {
    write_second(first)
}

pub fn write_beside_non_null(first: NonNull<u8>) {
    write_second(first.as_ptr())
}

pub fn write_beside_cell(first: &Cell<*mut u8>) {
    write_second(first.get())
}

pub fn write_into_slice(_slice: &[u8], first: &Cell<*mut u8>) {
    write_second(first.get())
}

pub fn write_beside_address(first: &mut u8) {
    let address = &raw mut *first as usize;
    write_second(address as *mut u8)
}

// The contract of an unsafe function says what it may use through the raw
// pointers that it gets, but not what it may use through other arguments.

pub unsafe fn write_beside_contract(first: *mut u8) {
    write_second(first)
}

pub unsafe fn write_beside_apart(first: &mut &mut u8, _other: *mut u8) {
    write_second(*first)
}

pub unsafe fn store_through(to: *mut u8, from: &&u8) {
    unsafe { *to = *(&raw const **from) + 1 };
}

// Functions that are sound for a reason that the model does not know.

pub fn signed(x: &mut NonZeroU8) -> &mut NonZeroI8 {
    let x = &raw mut *x;
    unsafe { &mut *(x as *mut NonZeroI8) }
}

/// # Safety
///
/// `p` points to a byte that nothing else uses as long as the result.
pub unsafe fn from_pointer<'a>(p: *mut u8) -> &'a mut u8 {
    unsafe { &mut *p }
}

/// # Safety
///
/// `to` points to a byte that the caller may write, and the caller does not use
/// `*seen` after the call.
pub unsafe fn replace_seen(to: *mut u8, seen: &mut &u8) -> u8 {
    let old = **seen;
    unsafe { *to = 2 };
    old
}

/// # Safety
///
/// There is a byte after `*header` that the caller may read.
pub unsafe fn after_header(header: &u8) -> u8 {
    unsafe { *(&raw const *header).add(1) }
}

pub struct Text<'a> {
    name: &'a [u8],
    data: Vec<u8>,
}

/// This frees `text.data`. The caller has nothing left of `text`.
pub fn text_len(text: Text<'_>, x: &u8) -> u8 {
    let x = unsafe { transmute::<Holder<'_>, Holder<'_>>(Holder(x)) };
    (text.name.len() + text.data.len()) as u8 + *x.0
}

// A type like `Vec` that is written by hand. Its module can guarantee more
// about `start` than the type of `start` says.

pub struct List {
    start: *const u8,
    len: usize,
}

pub fn list_get(list: &List, i: usize) -> u8 {
    if i < list.len { unsafe { *list.start.add(i) } } else { 0 }
}

// The result can outlive the borrow of `lease`.

pub struct Lease<'a>(&'a mut u8);

pub fn outlives<'a>(lease: &mut Lease<'a>) -> &'a u8 {
    unsafe { &*&raw const *lease.0 }
}

// Another argument leads to the memory next to the place of the first one. So
// the function may use it, but only through that argument. Each of these
// functions has one after it that does the same in the right way.

pub fn read_next(first: &mut &u8, second: &mut &mut u8) -> u8 {
    let next = unsafe { (&raw const **first).add(1) };
    if next as usize == &raw const **second as usize { unsafe { *next } } else { 0 }
}

pub fn read_second(first: &mut &u8, second: &mut &mut u8) -> u8 {
    let next = unsafe { (&raw const **first).add(1) } as usize;
    let second = &raw const **second;
    if next == second as usize { unsafe { *second } } else { 0 }
}

pub fn write_next(first: &mut &mut u8, second: &mut &mut u8) {
    let next = unsafe { (&raw mut **first).add(1) };
    if next as usize == &raw const **second as usize {
        unsafe { *next = 2 };
    }
}

pub fn write_both(first: &mut &mut u8, second: &mut &mut u8) {
    let first = &raw mut **first;
    let second = &raw mut **second;
    if unsafe { first.add(1) } as usize == second as usize {
        unsafe { (*first, *second) = (2, 3) };
    }
}

pub fn next_cell<'a>(first: &'a Cell<u8>, second: &'a mut u8) -> &'a Cell<u8> {
    let next = unsafe { (&raw const *first).add(1) };
    if next as usize == &raw const *second as usize { unsafe { &*next } } else { first }
}

pub fn second_cell<'a>(first: &'a Cell<u8>, second: &'a mut u8) -> &'a Cell<u8> {
    let next = unsafe { (&raw const *first).add(1) } as usize;
    let second = &raw mut *second as *const Cell<u8>;
    if next == second as usize { unsafe { &*second } } else { first }
}

pub fn next_of_cells<'a>(first: &'a Cell<u8>, second: &'a Cell<u8>) -> &'a Cell<u8> {
    let next = unsafe { (&raw const *first).add(1) };
    if next as usize == &raw const *second as usize { unsafe { &*next } } else { first }
}

pub fn second_of_cells<'a>(first: &'a Cell<u8>, second: &'a Cell<u8>) -> &'a Cell<u8> {
    let next = unsafe { (&raw const *first).add(1) } as usize;
    let second = &raw const *second;
    if next == second as usize { unsafe { &*second } } else { first }
}

pub fn previous_cell<'a>(first: &'a mut u8, second: &'a Cell<u8>) -> &'a Cell<u8> {
    let second = &raw const *second;
    if second as usize == &raw const *first as usize + 1 {
        unsafe { &*second.sub(1) }
    } else {
        unsafe { &*second }
    }
}

pub fn cell_from_raw<'a>(cell: &'a Cell<u8>, raw: *const Cell<u8>) -> &'a Cell<u8> {
    if raw as usize == &raw const *cell as usize { unsafe { &*raw } } else { cell }
}

// These do not return after they have used the memory.

pub fn read_next_and_loop(first: &mut &u8, second: &mut &mut u8) -> u8 {
    read_next(first, second);
    loop {}
}

pub fn read_second_and_loop(first: &mut &u8, second: &mut &mut u8) -> u8 {
    read_second(first, second);
    loop {}
}

pub fn read_next_and_panic(first: &mut &u8, second: &mut &mut u8) -> u8 {
    [0; 1][read_next(first, second) as usize]
}

pub fn write_between(first: &mut u8, last: &u8) {
    let three = &raw mut *first as *mut [u8; 3];
    if three as usize + 2 == &raw const *last as usize {
        unsafe { (*three)[1] = 2 };
    }
}

pub fn write_inside(pair: &mut [u8; 2]) {
    let first = &raw mut pair[0] as *mut [u8; 2];
    unsafe { (*first)[1] = 2 };
}

// Accesses of no bytes, which a pointer to freed memory permits, too. The
// machine still refuses some that Miri permits, such as `&*p` (#257).

pub fn read_nothing(p: *const [u8; 0]) -> [u8; 0] {
    unsafe { *p }
}

pub fn write_nothing(p: *mut [u8; 0]) {
    unsafe { *p = [] };
}

pub fn read_unit(p: *const ()) {
    unsafe { *p }
}

pub fn write_unit(p: *mut ()) {
    unsafe { *p = () };
}

pub fn read_stored_nothing(p: &*const [u8; 0]) -> [u8; 0] {
    unsafe { **p }
}

pub fn call_read_nothing(p: *const [u8; 0]) -> [u8; 0] {
    unsafe { ptr::read(p) }
}

pub fn call_write_nothing(p: *mut [u8; 0]) {
    unsafe { ptr::write(p, []) };
}

pub fn copy_nothing(p: *mut u8) {
    unsafe { ptr::copy_nonoverlapping(p, p, 0) };
}

// Functions that write to a place that their caller shares, because a reference
// on the way there is a shared one.

pub fn write_behind(x: &&mut u8) {
    let x = &raw const *x as *const *mut u8;
    unsafe { **x = 2 };
}

pub fn write_back(x: &&mut u8) {
    let x = &raw const *x as *const *mut u8;
    unsafe {
        let old = **x;
        **x = old;
    }
}

pub fn write_shared(x: &mut &u8) {
    let x = &raw mut *x as *mut *mut u8;
    unsafe { **x = 2 };
}

// A comparison of the bytes, or of the places at the end, would miss these.

pub fn write_same(x: &mut &u8) {
    let x = &raw const **x as *mut u8;
    unsafe {
        let old = *x;
        *x = old;
    }
}

pub fn write_restored(x: &mut &u8) {
    let x = &raw const **x as *mut u8;
    unsafe {
        let old = *x;
        *x = 2;
        *x = old;
    }
}

pub fn write_replaced(x: &mut &u8) {
    unsafe { *(&raw const **x as *mut u8) = 2 };
    *x = &5;
}

// The write is undefined behavior for a caller whose `*p` leads to a place that
// one of the arguments has. This function makes sure that this is not so.

pub fn write_own(p: &mut &u8, q: &mut &mut u8) {
    let to = &raw const **p;
    let address = to as usize;
    if address.wrapping_add(1) == &raw const **q as usize
        && address.wrapping_sub(&raw const *p as usize) >= 8
        && address.wrapping_sub(&raw const *q as usize) >= 8
    {
        unsafe { *(to as *mut u8) = 2 }
    }
}

pub fn write_last(x: &mut &[u8]) {
    let bytes = &raw const **x as *mut u8;
    let last = x.len().wrapping_sub(1);
    unsafe { *bytes.add(last) = 2 };
}

pub fn write_nonzero(x: &&mut NonZeroUsize) {
    let x = &raw const *x as *const *mut NonZeroUsize;
    unsafe { **x = NonZeroUsize::MIN };
}

pub enum Payload {
    Empty,
    Byte(u8),
}

pub fn write_payload(x: &&mut Payload) {
    let x = &raw const *x as *const *mut Payload;
    unsafe { **x = Payload::Empty };
}

#[repr(u64)]
pub enum Code {
    Low = 5,
    High = 13,
}

pub fn write_code(x: &&mut Code) {
    let x = &raw const *x as *const *mut Code;
    unsafe { **x = Code::High };
}

// Nor does it help if the function does not return.

pub fn write_behind_and_loop(x: &&mut u8) {
    write_behind(x);
    loop {}
}

pub fn write_behind_and_panic(x: &&mut u8) -> u8 {
    write_behind(x);
    [0; 1][**x as usize]
}

// Functions that reach the contents of a cell although the caller may have got a
// mutable reference to them from `slot_take`, and stored it in memory.

pub fn write_slot(slot: &Slot, _taken: &mut &mut u8) {
    unsafe { *slot.value.get() = 5 };
}

pub fn read_slot(slot: &Slot, _taken: &mut &mut u8) -> u8 {
    unsafe { *slot.value.get() }
}

pub fn write_slot_and_loop(slot: &Slot, taken: &mut &mut u8) {
    write_slot(slot, taken);
    loop {}
}

pub fn write_slot_and_panic(slot: &Slot, taken: &mut &mut u8) -> u8 {
    write_slot(slot, taken);
    [0; 1][slot.used.get() as usize]
}

pub fn write_taken(slot: &Slot, taken: &mut &mut u8) {
    let taken = &raw mut **taken;
    unsafe { *taken = if slot.used.get() { 5 } else { 6 } };
}

pub fn write_option(x: &Option<&mut u8>) {
    let x = &raw const *x as *const *mut u8;
    unsafe { **x = 2 };
}

pub fn write_optional(x: Option<&&mut u8>) {
    if let Some(x) = x {
        let x = &raw const *x as *const *mut u8;
        unsafe { **x = 2 };
    }
}

pub fn write_window(x: &Window<'_>) {
    let x = &raw const x.byte as *const *mut u8;
    unsafe { **x = 2 };
}

pub struct Deep<'a, T> {
    value: &'a mut T,
}

pub fn write_field_nonzero(x: &Deep<'_, NonZeroUsize>) {
    let x = &raw const x.value as *const *mut NonZeroUsize;
    unsafe { **x = NonZeroUsize::MIN };
}

pub fn write_field_payload(x: &Deep<'_, Payload>) {
    let x = &raw const x.value as *const *mut Payload;
    unsafe { **x = Payload::Empty };
}

pub fn write_deep_nonzero(x: &mut &Deep<'_, NonZeroUsize>) {
    let x = &raw const x.value as *const *mut NonZeroUsize;
    unsafe { **x = NonZeroUsize::MIN };
}

pub fn write_deep_payload(x: &mut &Deep<'_, Payload>) {
    let x = &raw const x.value as *const *mut Payload;
    unsafe { **x = Payload::Empty };
}

// Functions that only read such a place, or write to one that only their caller
// can use.

pub fn read_behind(x: &&mut u8, to: &mut u8) {
    let x = &raw const *x as *const *const u8;
    let to = &raw mut *to;
    unsafe { *to = **x };
}

pub fn write_through(x: &mut &mut u8) {
    let x = &raw mut *x as *mut *mut u8;
    unsafe { **x = 2 };
}

pub fn write_reads(x: &Window<'_>) {
    let reads = x.reads.as_ptr();
    unsafe { *reads += 1 };
}

// Safe code that relies on what safe callers pass.

pub fn set_through(p: &mut &mut u8) {
    **p = 5;
}

pub fn set_flag(flag: &Cell<bool>) -> u8 {
    u8::from(flag.replace(true)) + 1
}

pub fn set_last_flag(flags: &[Cell<bool>]) {
    flags[1].set(flags[0].get());
}

pub fn has_flag(flag: &Option<Cell<bool>>) -> u8 {
    u8::from(flag.is_some())
}

// Function pointers, which the caller can call.

pub fn make_fn(address: &usize) -> fn() -> u8 {
    let p = &raw const *address;
    unsafe { *(p as *const fn() -> u8) }
}

pub fn store_fn(slot: &mut fn() -> u8, address: &usize) {
    let p = &raw mut *slot;
    unsafe { *(p as *mut usize) = *address };
}

pub fn copy_fn(slot: &mut fn() -> u8, function: &fn() -> u8) {
    let p = &raw mut *slot;
    unsafe { *p = *function };
}

pub fn pick_fn(table: &[fn() -> u8; 1]) -> fn() -> u8 {
    let p = &raw const *table;
    unsafe { (*p)[0] }
}

pub fn retype_fn(f: &fn() -> u8) -> fn(u8) -> u8 {
    let p = &raw const *f;
    unsafe { *(p as *const fn(u8) -> u8) }
}

pub fn store_other_fn(slot: &mut fn() -> u8, f: &fn(u8) -> u8) {
    let p = &raw mut *slot;
    unsafe { *(p as *mut fn(u8) -> u8) = *f };
}

fn seven() -> u8 {
    7
}

const SEVEN: fn() -> u8 = seven;

pub fn store_own_fn(slot: &mut fn() -> u8) {
    let p = &raw mut *slot;
    unsafe { *p = seven };
}

pub fn store_const_fn(slot: &mut fn() -> u8) {
    let p = &raw mut *slot;
    unsafe { *p = SEVEN };
}

pub fn store_unsafe_fn(slot: &mut unsafe fn() -> u8, f: &fn() -> u8) {
    let p = &raw mut *slot;
    unsafe { *p = *f };
}

// Text, which the caller expects to be UTF-8.

pub fn store_in_str(s: &mut str, byte: u8) {
    let p = &raw mut *s as *mut u8;
    unsafe { *p = byte };
}

pub fn as_text(bytes: &[u8]) -> &str {
    let p = &raw const *bytes as *const str;
    unsafe { &*p }
}

// Functions that get a vector. A raw pointer to `count` reaches its three
// words, which are the capacity, the pointer to the buffer, and the length.

#[repr(C)]
pub struct Buffer {
    count: usize,
    data: Vec<u8>,
}

fn write_first(first: &mut u8) {
    let p = &raw mut *first;
    unsafe { *p = 2 };
}

/// The caller lends a vector to this function, and also gives it the only
/// reference to an element. No safe caller can do that. The machine must not
/// find undefined behavior then, because the function has none.
pub fn write_beside_lent(_v: &Vec<u8>, first: &mut &mut u8) {
    write_first(first)
}

/// A pointer from `as_ptr` is only for reading.
pub fn write_as_ptr(v: &Vec<u8>) {
    if v.len() != 0 {
        unsafe { *(v.as_ptr() as *mut u8) = 0 };
    }
}

pub fn read_lent(b: &Buffer) -> u8 {
    let words = &raw const b.count as *const *mut u8;
    unsafe { **words.add(2) }
}

pub fn write_lent(b: &Buffer) {
    let words = &raw const b.count as *const *mut u8;
    unsafe { **words.add(2) = 7 };
}

pub fn write_lent_back(b: &Buffer) {
    let words = &raw const b.count as *const *mut u8;
    unsafe {
        let p = *words.add(2);
        let old = *p;
        *p = 7;
        *p = old;
    }
}

// The caller of these functions can itself have got a reference to the
// elements, which the write ends at once. The reference to the `Buffer` need
// not be the argument itself.

pub fn write_lent_and_panic(b: &Buffer) -> u8 {
    write_lent(b);
    [0; 1][b.data.len()]
}

pub fn write_held_and_panic(b: (&Buffer, u8)) -> u8 {
    write_lent_and_panic(b.0)
}

pub fn write_held_and_loop(b: Option<&Buffer>) {
    if let Some(b) = b {
        write_lent(b);
        loop {}
    }
}

pub fn count_mut(b: &mut Buffer) -> &mut usize {
    let words = &raw mut b.count;
    unsafe { &mut *words }
}

pub fn len_mut(b: &mut Buffer) -> &mut usize {
    let words = &raw mut b.count;
    unsafe { &mut *words.add(3) }
}

pub fn data_mut(b: &mut Buffer) -> &mut Vec<u8> {
    let count = &raw mut b.count;
    unsafe { *count += 1 };
    &mut b.data
}

pub fn lengthen(b: &mut Buffer) {
    let words = &raw mut b.count;
    unsafe { *words.add(3) += 1 };
}

pub fn share_buffer(a: &mut Buffer, b: &mut Buffer) {
    let a = &raw mut a.count as *mut *mut u8;
    let b = &raw mut b.count as *mut *mut u8;
    unsafe { *a.add(2) = *b.add(2) };
}

pub fn swap_buffers(a: &mut Buffer, b: &mut Buffer) {
    let a = &raw mut a.count as *mut *mut u8;
    let b = &raw mut b.count as *mut *mut u8;
    unsafe {
        let p = *a.add(2);
        *a.add(2) = *b.add(2);
        *b.add(2) = p;
    }
}

pub fn store_element(flags: &mut Vec<bool>, byte: u8) {
    let p = flags.as_mut_ptr();
    unsafe { *(p as *mut u8) = byte };
}

pub fn write_past(v: &mut Vec<u8>) {
    let p = v.as_mut_ptr();
    unsafe { *p.add(1) = 2 };
}

pub fn element(v: &Vec<u8>) -> &mut u8 {
    let p = v.as_ptr() as *mut u8;
    unsafe { &mut *p }
}

pub fn element_mut(v: &mut Vec<u8>) -> &mut u8 {
    let p = v.as_mut_ptr();
    unsafe { &mut *p }
}

// With `_other`, the machine gives the pointer in `v` a tag of its own.

pub fn element_beside<'a>(v: &'a Vec<u8>, _other: &mut &u8) -> &'a mut u8 {
    element(v)
}

pub fn element_mut_beside<'a>(v: &'a mut Vec<u8>, _other: &mut &u8) -> &'a mut u8 {
    element_mut(v)
}

// A `Vec` may not get a pointer that was made from its own one. If the caller
// writes through the own one, the other one permits nothing any more.

pub fn put_back(b: &mut Buffer) {
    let words = &raw mut b.count as *mut *mut u8;
    unsafe {
        let all = core::slice::from_raw_parts_mut(*words.add(2), 1);
        *words.add(2) = &raw mut *all as *mut u8;
    }
}

pub fn put_back_beside(b: &mut Buffer, _other: &mut &u8) {
    put_back(b)
}

// The pointer in a `Vec` without a buffer can lead to something else.

pub fn enlarge(b: &mut Buffer, _other: &mut &u8) {
    let words = &raw mut b.count;
    unsafe {
        *words.add(1) = 1;
        *words.add(3) = 1;
    }
}

pub fn count_beside_empty(b: &mut Buffer, _other: &mut &u8) {
    let words = &raw mut b.count;
    unsafe { *words += 1 };
}

/// This reads the pointer out of the `Vec`. The one from `as_ptr` has another
/// tag in the model.
pub fn store_empty<'a>(b: &'a Buffer, slot: &mut &'a [u8; 0]) {
    let words = &raw const b.count as *const *const u8;
    let slot = &raw mut *slot as *mut *const u8;
    unsafe { *slot = *words.add(2) };
}

/// This keeps the pointer in the `Vec`, but frees no memory.
pub fn leak_buffer(b: &mut Buffer) {
    let words = &raw mut b.count;
    unsafe {
        *words.add(1) = 0;
        *words.add(3) = 0;
    }
}

pub fn write_empty(v: &mut Vec<u8>, other: &mut &mut u8) {
    let p = v.as_mut_ptr();
    if v.len() == 0 && p as usize == &raw const **other as usize {
        unsafe { *p = 2 };
    }
}

pub fn write_empty_shared(v: &Vec<u8>, other: &mut &mut u8) {
    let p = v.as_ptr() as *mut u8;
    if v.len() == 0 && p as usize == &raw const **other as usize {
        unsafe { *p = 2 };
    }
}

pub fn read_empty(v: &Vec<u8>, other: &mut &mut u8) -> u8 {
    let p = v.as_ptr();
    if v.len() == 0 && p as usize == &raw const **other as usize { unsafe { *p } } else { 0 }
}

pub fn use_empty(v: &Vec<u8>) -> u8 {
    unsafe { *v.as_ptr() }
}

pub fn write_other(_v: &Vec<u8>, other: &mut &mut u8) {
    let other = &raw mut **other;
    unsafe { *other = 2 };
}

pub fn write_passed(_v: &Vec<u8>, passed: &mut u8, _other: &mut &u8) {
    let passed = &raw mut *passed;
    unsafe { *passed = 2 };
}

pub fn write_empty_beside(v: &mut Vec<u8>, first: &u8) {
    let p = v.as_mut_ptr();
    if v.len() == 0 && p as usize == &raw const *first as usize + 1 {
        unsafe { *p = 2 };
    }
}

pub fn has_address(vectors: &[Vec<u8>]) -> u8 {
    let p = vectors[0].as_ptr();
    (p as usize != 0) as u8
}

// A type like `SymbolSlab` of the crate `raptorq`.

#[repr(C)]
pub struct Slab {
    data: Vec<u8>,
    count: usize,
    symbol_size: usize,
    mapping: Option<Vec<usize>>,
}

fn physical_index(slab: &Slab, i: usize) -> usize {
    match slab.mapping {
        Some(ref mapping) => mapping[i],
        None => i,
    }
}

pub fn pair_mut(slab: &mut Slab, dest: usize, src: usize) -> (&mut [u8], &[u8]) {
    let dest = physical_index(slab, dest);
    let src = physical_index(slab, src);
    assert!(dest != src && dest < slab.count && src < slab.count);
    let size = slab.symbol_size;
    assert!(size == 0 || slab.count <= slab.data.len() / size);
    let p = slab.data.as_mut_ptr();
    unsafe {
        let dest = slice::from_raw_parts_mut(p.add(dest * size), size);
        (dest, slice::from_raw_parts(p.add(src * size), size))
    }
}

// Calls that change a vector, in functions that use a raw pointer to something
// else.

pub fn pop_and_write(v: &mut Vec<Range<usize>>, first: &mut u8) -> usize {
    let first = &raw mut *first;
    unsafe { *first = 2 };
    match v.pop() {
        Some(last) => last.end,
        None => 0,
    }
}

pub fn take_and_write(data: &mut Option<Vec<u8>>, first: &mut u8) -> Option<Vec<u8>> {
    let first = &raw mut *first;
    unsafe { *first = 2 };
    data.take()
}

// A `vec::IntoIter` may not be next to raw pointers. But a function can have one
// that runs after another one with raw pointers has returned.

#[derive(Clone, Copy)]
pub struct Byte(u8);

fn sum(v: Vec<Byte>) -> u8 {
    let mut sum = 0;
    for byte in v {
        sum += byte.0;
    }
    sum
}

pub fn write_and_sum(first: &mut u8, v: Vec<Byte>) -> u8 {
    write_first(first);
    sum(v)
}

// Vectors with cells. The model does not know which elements have one, so it
// would count a write to a cell as one to a shared place. But it does not get
// there, because it does not index such a vector.

pub fn set_element(v: &Vec<Cell<u8>>, x: &u8) -> u8 {
    let x = unsafe { transmute::<&u8, &u8>(x) };
    v[0].set(2);
    *x
}

// Capture refuses them in a function with raw pointers, so the pointers are in
// a function that does not see the vector.

#[repr(C)]
pub struct Cells {
    count: Cell<usize>,
    data: Vec<Cell<u8>>,
}

fn first_byte(count: &Cell<usize>) -> &u8 {
    let words = count.as_ptr() as *const *const u8;
    unsafe { &**words.add(2) }
}

pub fn view_first(c: &Cells) -> &u8 {
    first_byte(&c.count)
}

fn add_one(count: &Cell<usize>) {
    let p = count.as_ptr();
    unsafe { *p += 1 };
}

pub fn count_up(c: &Cells) {
    add_one(&c.count);
}

#[repr(C)]
pub struct InCell {
    count: Cell<usize>,
    data: Cell<Vec<u8>>,
}

fn share_third_word(a: &Cell<usize>, b: &Cell<usize>) {
    let a = a.as_ptr() as *mut *mut u8;
    let b = b.as_ptr() as *mut *mut u8;
    unsafe { *a.add(2) = *b.add(2) };
}

pub fn share_in_cells(a: &InCell, b: &InCell) {
    share_third_word(&a.count, &b.count);
}

// Other owners in cells, next to which no function that a run calls may have
// raw pointers.

#[repr(C)]
pub struct TextInCell {
    count: Cell<usize>,
    data: Cell<String>,
}

pub fn count_up_text(c: &TextInCell) {
    add_one(&c.count);
}

#[repr(C)]
pub struct BoxInCell {
    count: Cell<usize>,
    data: Cell<Box<u8>>,
}

pub fn count_up_box(c: &BoxInCell) {
    add_one(&c.count);
}
"#;

const MIRI_WRAPPERS: &str = r#"
use core::hint::black_box;

pub fn miri_store_local_ub() -> u8 {
    let mut p = &1;
    store_local(&mut p, black_box(7));
    *p
}
pub fn miri_store_holder_ub() -> u8 {
    let mut p = Holder(&1);
    store_holder(&mut p, black_box(7));
    *p.0
}
pub fn miri_store_by_fn_ub() -> u8 {
    let mut p = &1;
    store_by_fn(&mut p, black_box(7));
    *p
}
pub fn miri_store_constant() -> u8 {
    let one = black_box(1);
    let mut p = &one;
    store_constant(&mut p);
    *p
}
pub fn miri_store_flag_ub() -> u8 {
    let (mut one, mut flag) = (1, black_box(false));
    let mut p = &mut one;
    store_flag(&mut p, &mut flag);
    *p = 2;
    flag as u8
}
pub fn miri_store_disabled_ub() -> u8 {
    let (mut one, mut two) = (1, black_box(2));
    let mut p = &mut one;
    store_disabled(&mut p, &mut two);
    *p
}
pub fn miri_store_frozen_ub() -> u8 {
    let (mut one, mut two) = (1, black_box(2));
    let mut p = &mut one;
    store_frozen(&mut p, &mut two);
    *p = 3;
    two
}
pub fn miri_store_and_return_ub() -> u8 {
    let (mut one, mut two) = (1, black_box(2));
    let mut p = &mut one;
    *store_and_return(&mut p, &mut two) = 3;
    *p
}
pub fn miri_copy_ref_ub() -> u8 {
    let (mut one, mut two) = (1, black_box(2));
    let (mut p, mut q) = (&mut one, &mut two);
    copy_ref(&mut p, &mut q);
    let first = &mut *p;
    *q = 3;
    *first
}
pub fn miri_swap_refs() -> u8 {
    let (mut one, mut two) = (1, black_box(2));
    let (mut p, mut q) = (&mut one, &mut two);
    swap_refs(&mut p, &mut q);
    let first = &mut *p;
    *q = 3;
    *first
}
pub fn miri_name_itself_ub() -> u8 {
    let mut x = Named { name: &1, id: black_box(2) };
    name_itself(&mut x);
    let name = x.name;
    x.id = 3;
    *name
}
pub fn miri_store_byte() -> u8 {
    let mut flag = false;
    store_byte(&mut flag, black_box(1));
    flag as u8
}
pub fn miri_store_byte_ub() -> u8 {
    let mut flag = false;
    store_byte(&mut flag, black_box(2));
    flag as u8
}
pub fn miri_store_cell_byte() -> u8 {
    let mut flag = Cell::new(false);
    store_cell_byte(&mut flag, black_box(1));
    flag.get() as u8
}
pub fn miri_store_cell_byte_ub() -> u8 {
    let mut flag = Cell::new(false);
    store_cell_byte(&mut flag, black_box(2));
    flag.get() as u8
}
pub fn miri_make_mut_ub() -> u8 {
    let x = black_box(1);
    *make_mut(&x) = 2;
    x
}
pub fn miri_as_byte_ub() -> u8 {
    let mut flag = black_box(false);
    *as_byte(&mut flag) = 2;
    flag as u8
}
pub fn miri_as_flag() -> u8 {
    let mut flag = black_box(false);
    *as_flag(&mut flag) = true;
    flag as u8
}
pub fn miri_shared_as_cell_ub() -> u8 {
    let x = black_box(1);
    shared_as_cell(&x).set(2);
    x
}
pub fn miri_mut_as_cell() -> u8 {
    let mut x = black_box(1);
    mut_as_cell(&mut x).set(2);
    x
}
pub fn miri_frozen_as_cell_ub() -> u8 {
    let mut x = black_box(1);
    frozen_as_cell(&mut x).set(2);
    x
}
pub fn miri_cell_from_mut_ub() -> u8 {
    let x = Cell::new(black_box(1));
    let y = cell_from_mut(&x);
    x.set(2);
    y.get()
}
pub fn miri_window_byte() -> u8 {
    let mut byte = black_box(1);
    let window = Window { byte: &mut byte, reads: Cell::new(0) };
    let byte = window_byte(&window);
    window.reads.set(1);
    *byte + window.reads.get() as u8
}
pub fn miri_byte_at() -> u8 {
    *byte_at(&[1, 2, 3, 4, 5, 6, 7, 8], &Cell::new(black_box(9)))
}
pub fn miri_cell_as_shared_ub() -> u8 {
    let x = Cell::new(black_box(1));
    let shared = cell_as_shared(&x);
    x.set(2);
    *shared
}
pub fn miri_cell_as_mut_ub() -> u8 {
    let x = Cell::new(black_box(1));
    let (first, second) = (cell_as_mut(&x), cell_as_mut(&x));
    *first = 2;
    *second = 3;
    *first
}
pub fn miri_inside_cell() -> u8 {
    let mut x = Cell::new(black_box(1));
    *inside_cell(&mut x) = 2;
    x.get()
}
pub fn miri_slot_get() -> u8 {
    let slot = Slot { used: Cell::new(true), value: UnsafeCell::new(black_box(1)) };
    let (first, second) = (slot_get(&slot), slot_get(&slot));
    *first.unwrap() + *second.unwrap()
}
pub fn miri_slot_take() -> u8 {
    let slot = Slot { used: Cell::new(false), value: UnsafeCell::new(black_box(1)) };
    let (first, second) = (slot_take(&slot), slot_take(&slot));
    let first = first.unwrap();
    *first += second.is_none() as u8;
    *first
}
pub fn miri_payload() -> u8 {
    let mut x = Some(black_box(1));
    *payload(&mut x).unwrap() = 2;
    x.unwrap() as u8
}
pub fn miri_store_payload() -> u8 {
    let (mut one, mut two) = (1, Some(black_box(2)));
    let mut p = &mut one;
    store_payload(&mut p, &mut two);
    *p = 3;
    two.unwrap()
}
pub fn miri_store_inner() -> u8 {
    let (mut one, mut two) = (1, black_box(2));
    let (mut p, mut q) = (&mut one, &mut two);
    store_inner(&mut p, &mut q);
    *q = 3;
    *p
}
pub fn miri_count() -> u8 {
    let (done, total) = (Cell::new(true), Cell::new(black_box(1)));
    count(&done, &total);
    total.get()
}
pub fn miri_count_beside() -> u8 {
    let (total, one) = (Cell::new(1), black_box(1));
    count_beside(&total, &mut &one) + total.get()
}
pub fn miri_set_level() -> u8 {
    let mut config = Config { verbose: &true, level: 1 };
    set_level(&mut config, black_box(2));
    config.level + *config.verbose as u8
}
pub fn miri_set_level_raw() -> u8 {
    let mut config = Config { verbose: &true, level: 1 };
    set_level_raw(&mut config, black_box(2));
    config.level + *config.verbose as u8
}
pub fn miri_write_beside_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    write_beside(&mut first[0]);
    second[0]
}
pub fn miri_write_beside_flag_ub() -> u8 {
    #[repr(C)]
    struct Pair(u8, bool);
    let mut pair = Pair(1, black_box(true));
    write_beside(&mut pair.0);
    pair.1 as u8
}
pub fn miri_read_beside_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    second[0] = 2;
    let byte = read_beside(&first[0]);
    second[0] = 3;
    byte
}
pub fn miri_write_beside_stored_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    write_beside_stored(&mut &mut first[0]);
    second[0]
}
pub fn miri_read_beside_stored_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    second[0] = 2;
    let byte = read_beside_stored(&&first[0]);
    second[0] = 3;
    byte
}
pub fn miri_write_beside_nothing_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (nothing, both) = pair.split_at_mut(0);
    write_beside_nothing(nothing.try_into().unwrap());
    both[0]
}
pub fn miri_widen_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    widen(&mut first[0])[1] = 3;
    second[0]
}
pub fn miri_next_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    *next(&mut first[0]) = 3;
    second[0]
}
pub fn miri_beside_nothing_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (nothing, both) = pair.split_at_mut(0);
    *beside_nothing(nothing.try_into().unwrap()) = 3;
    both[0]
}
pub fn miri_write_beside_option_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    write_beside_option(Some(&mut first[0]));
    second[0]
}
pub fn miri_write_beside_part_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    write_beside_part((&mut first[0], 1));
    second[0]
}
pub fn miri_write_beside_field_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    write_beside_field(First(&mut first[0]));
    second[0]
}
pub fn miri_write_beside_raw_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    write_beside_raw(&raw mut first[0]);
    second[0]
}
pub fn miri_write_beside_non_null_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    write_beside_non_null(NonNull::from(&mut first[0]));
    second[0]
}
pub fn miri_write_beside_cell_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    write_beside_cell(&Cell::new(&raw mut first[0]));
    second[0]
}
pub fn miri_write_into_slice_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let first = Cell::new(&raw mut pair[0]);
    write_into_slice(&pair, &first);
    pair[1]
}
pub fn miri_write_beside_address_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    write_beside_address(&mut first[0]);
    second[0]
}
pub fn miri_write_beside_contract_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    unsafe { write_beside_contract(&raw mut first[0]) };
    second[0]
}
pub fn miri_write_beside_apart_ub() -> u8 {
    let (mut pair, mut other) = ([1, black_box(1)], 1);
    let (first, second) = pair.split_at_mut(1);
    unsafe { write_beside_apart(&mut &mut first[0], &raw mut other) };
    second[0]
}
pub fn miri_store_through() -> u8 {
    let mut bytes = [black_box(1), 1];
    let (first, second) = bytes.split_at_mut(1);
    unsafe { store_through(&raw mut second[0], &&first[0]) };
    second[0]
}
pub fn miri_signed() -> u8 {
    let mut x = NonZeroU8::MIN;
    signed(&mut x).get() as u8
}
pub fn miri_from_pointer() -> u8 {
    let mut x = 1;
    unsafe { *from_pointer(&raw mut x) = 2 };
    x
}
pub fn miri_replace_seen() -> u8 {
    let mut byte = black_box(1);
    let to = &raw mut byte;
    unsafe { replace_seen(to, &mut &*to) }
}
pub fn miri_after_header() -> u8 {
    let pair = [1, black_box(2)];
    unsafe { after_header(&pair[0]) }
}
pub fn miri_text_len() -> u8 {
    let name = [black_box(2)];
    let text = Text { name: &name, data: black_box(vec![3]) };
    text_len(text, &black_box(1)) + name[0]
}
pub fn miri_outlives_ub() -> u8 {
    let mut byte = 1;
    let mut lease = Lease(&mut byte);
    let out = outlives(&mut lease);
    *lease.0 = 2;
    *out
}
pub fn miri_list_get() -> u8 {
    let bytes = [1, black_box(2)];
    list_get(&List { start: bytes.as_ptr(), len: 2 }, 1)
}
pub fn miri_read_next_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    second[0] = 2;
    let byte = read_next(&mut &first[0], &mut &mut second[0]);
    second[0] = 3;
    byte
}
pub fn miri_read_next() -> u8 {
    let mut pair = [1, black_box(2)];
    let (first, second) = pair.split_at_mut(1);
    let byte = read_next(&mut &first[0], &mut &mut second[0]);
    second[0] = 3;
    byte
}
pub fn miri_read_next_and_loop_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    second[0] = 2;
    read_next_and_loop(&mut &first[0], &mut &mut second[0])
}
pub fn miri_read_next_and_panic_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    second[0] = 2;
    read_next_and_panic(&mut &first[0], &mut &mut second[0])
}
pub fn miri_read_second() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    second[0] = 2;
    let byte = read_second(&mut &first[0], &mut &mut second[0]);
    second[0] = 3;
    byte
}
pub fn miri_write_next_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    write_next(&mut &mut first[0], &mut &mut second[0]);
    second[0]
}
pub fn miri_write_next_written_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    second[0] = 2;
    write_next(&mut &mut first[0], &mut &mut second[0]);
    1
}
pub fn miri_write_both() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    write_both(&mut &mut first[0], &mut &mut second[0]);
    first[0] + second[0]
}
pub fn miri_next_cell_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    next_cell(Cell::from_mut(&mut first[0]), &mut second[0]).set(2);
    second[0]
}
pub fn miri_next_cell_written_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    second[0] = 2;
    next_cell(Cell::from_mut(&mut first[0]), &mut second[0]).set(3);
    1
}
pub fn miri_second_cell() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    second_cell(Cell::from_mut(&mut first[0]), &mut second[0]).set(2);
    second[0]
}
pub fn miri_next_of_cells_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    let (first, second) = (Cell::from_mut(&mut first[0]), Cell::from_mut(&mut second[0]));
    second.set(2);
    next_of_cells(first, second).set(3);
    second.get()
}
pub fn miri_second_of_cells() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    let (first, second) = (Cell::from_mut(&mut first[0]), Cell::from_mut(&mut second[0]));
    second.set(2);
    second_of_cells(first, second).set(3);
    second.get()
}
pub fn miri_previous_cell_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let (first, second) = pair.split_at_mut(1);
    previous_cell(&mut first[0], Cell::from_mut(&mut second[0])).set(2);
    first[0]
}
pub fn miri_cell_from_raw_ub() -> u8 {
    let mut byte = black_box(1);
    let raw = &raw const *Cell::from_mut(&mut byte);
    byte = 2;
    cell_from_raw(Cell::from_mut(&mut byte), raw).set(3);
    byte
}
pub fn miri_cell_beside_ub() -> u8 {
    let mut pair = [Cell::new(1), Cell::new(1)];
    let (first, second) = pair.split_at_mut(1);
    let second = second[0].get_mut();
    *second = black_box(2);
    cell_beside(&first[0]).set(3);
    *second
}
pub fn miri_write_between_ub() -> u8 {
    let mut three = [1, black_box(1), 1];
    let (first, rest) = three.split_at_mut(1);
    let (second, last) = rest.split_at_mut(1);
    write_between(&mut first[0], &last[0]);
    second[0]
}
// Both addresses are multiples of 4, so `last` is not two bytes after `first`.
#[repr(align(4))]
struct Aligned(u8);
pub fn miri_write_between_apart() -> u8 {
    let (mut first, last) = (Aligned(1), Aligned(black_box(1)));
    write_between(&mut first.0, &last.0);
    first.0
}
pub fn miri_write_inside() -> u8 {
    let mut pair = [1, black_box(1)];
    write_inside(&mut pair);
    pair[1]
}
fn freed<T>() -> *mut T {
    let mut byte = Box::new(1_u8);
    &raw mut *byte as *mut T
}
pub fn miri_read_nothing() -> u8 {
    read_nothing(freed()).len() as u8
}
pub fn miri_write_nothing() -> u8 {
    write_nothing(freed());
    0
}
pub fn miri_read_unit() -> u8 {
    read_unit(freed());
    0
}
pub fn miri_write_unit() -> u8 {
    write_unit(freed());
    0
}
pub fn miri_read_stored_nothing() -> u8 {
    read_stored_nothing(&(freed::<[u8; 0]>() as *const _)).len() as u8
}
pub fn miri_call_read_nothing() -> u8 {
    call_read_nothing(freed()).len() as u8
}
pub fn miri_call_write_nothing() -> u8 {
    call_write_nothing(freed());
    0
}
pub fn miri_copy_nothing() -> u8 {
    copy_nothing(freed());
    0
}
pub fn miri_write_behind_ub() -> u8 {
    let mut byte = black_box(1);
    let x = &mut byte;
    let shared = &*x;
    write_behind(&x);
    *shared
}
pub fn miri_write_back_ub() -> u8 {
    let mut byte = black_box(1);
    let x = &mut byte;
    let shared = &*x;
    write_back(&x);
    *shared
}
pub fn miri_write_shared_ub() -> u8 {
    let byte = black_box(1);
    write_shared(&mut &byte);
    byte
}
pub fn miri_write_same_ub() -> u8 {
    let byte = black_box(1);
    write_same(&mut &byte);
    byte
}
pub fn miri_write_restored_ub() -> u8 {
    let byte = black_box(1);
    write_restored(&mut &byte);
    byte
}
pub fn miri_write_replaced_ub() -> u8 {
    let byte = black_box(1);
    write_replaced(&mut &byte);
    byte
}
pub fn miri_write_own_ub() -> u8 {
    let mut pair = [black_box(1), 1];
    let (first, second) = pair.split_at_mut(1);
    write_own(&mut &first[0], &mut &mut second[0]);
    first[0]
}
pub fn miri_write_behind_and_loop_ub() -> u8 {
    fn call(_shared: &u8, x: &&mut u8) -> u8 {
        write_behind_and_loop(x);
        0
    }
    let mut byte = black_box(1);
    let x = &mut byte;
    call(&*x, &x)
}
pub fn miri_write_behind_and_panic_ub() -> u8 {
    fn call(_shared: &u8, x: &&mut u8) -> u8 {
        write_behind_and_panic(x)
    }
    let mut byte = black_box(1);
    let x = &mut byte;
    call(&*x, &x)
}
pub fn miri_write_last_ub() -> u8 {
    let bytes = black_box([1, 1]);
    write_last(&mut &bytes[..]);
    bytes[0]
}
pub fn miri_write_nonzero_ub() -> u8 {
    let mut word = black_box(NonZeroUsize::MAX);
    let x = &mut word;
    let shared = &*x;
    write_nonzero(&x);
    shared.get() as u8
}
pub fn miri_write_payload_ub() -> u8 {
    let mut payload = black_box(Payload::Byte(1));
    let x = &mut payload;
    let Payload::Byte(shared) = &*x else { return 0 };
    write_payload(&x);
    *shared
}
pub fn miri_write_code_ub() -> u8 {
    let mut code = black_box(Code::Low);
    let x = &mut code;
    let shared = &*x;
    write_code(&x);
    matches!(shared, Code::Low) as u8
}
fn slot() -> Slot {
    Slot { used: Cell::new(false), value: UnsafeCell::new(black_box(1)) }
}
pub fn miri_write_slot_ub() -> u8 {
    let slot = slot();
    let mut taken = slot_take(&slot).unwrap();
    write_slot(&slot, &mut taken);
    *taken
}
pub fn miri_write_slot_apart() -> u8 {
    let (first, second) = (slot(), slot());
    let mut taken = slot_take(&second).unwrap();
    write_slot(&first, &mut taken);
    *taken + *slot_take(&first).unwrap()
}
pub fn miri_read_slot_ub() -> u8 {
    let slot = slot();
    let mut taken = slot_take(&slot).unwrap();
    *taken = 2;
    let read = read_slot(&slot, &mut taken);
    *taken = 3;
    read
}
pub fn miri_write_slot_and_loop_ub() -> u8 {
    fn call(_taken: &mut u8, slot: &Slot) {
        let mut other = 1;
        write_slot_and_loop(slot, &mut &mut other);
    }
    let slot = slot();
    call(slot_take(&slot).unwrap(), &slot);
    0
}
pub fn miri_write_slot_and_panic_ub() -> u8 {
    fn call(_taken: &mut u8, slot: &Slot) -> u8 {
        let mut other = 1;
        write_slot_and_panic(slot, &mut &mut other)
    }
    let slot = slot();
    call(slot_take(&slot).unwrap(), &slot)
}
pub fn miri_write_taken() -> u8 {
    let slot = slot();
    let mut taken = slot_take(&slot).unwrap();
    write_taken(&slot, &mut taken);
    *taken
}
pub fn miri_write_option_ub() -> u8 {
    let mut byte = black_box(1);
    let x = Some(&mut byte);
    let shared = x.as_deref().unwrap();
    write_option(&x);
    *shared
}
pub fn miri_write_optional_ub() -> u8 {
    let mut byte = black_box(1);
    let x = &mut byte;
    let shared = &*x;
    write_optional(Some(&x));
    *shared
}
pub fn miri_write_window_ub() -> u8 {
    let mut byte = black_box(1);
    let window = Window { byte: &mut byte, reads: Cell::new(0) };
    let shared = &*window.byte;
    write_window(&window);
    *shared
}
fn write_deep<T>(value: T, write: impl FnOnce(&mut &Deep<'_, T>), read: fn(&T) -> u8) -> u8 {
    let mut value = black_box(value);
    let deep = Deep { value: &mut value };
    let shared = &*deep.value;
    write(&mut &deep);
    read(shared)
}
fn low_byte(word: &NonZeroUsize) -> u8 {
    word.get() as u8
}
fn payload_byte(payload: &Payload) -> u8 {
    if let Payload::Byte(byte) = payload { *byte } else { 0 }
}
pub fn miri_write_field_nonzero_ub() -> u8 {
    write_deep(NonZeroUsize::MAX, |x| write_field_nonzero(x), low_byte)
}
pub fn miri_write_field_payload_ub() -> u8 {
    write_deep(Payload::Byte(1), |x| write_field_payload(x), payload_byte)
}
pub fn miri_write_deep_nonzero_ub() -> u8 {
    write_deep(NonZeroUsize::MAX, |x| write_deep_nonzero(x), low_byte)
}
pub fn miri_write_deep_payload_ub() -> u8 {
    write_deep(Payload::Byte(1), |x| write_deep_payload(x), payload_byte)
}
pub fn miri_read_behind() -> u8 {
    let (mut one, mut two) = (black_box(1), 2);
    let x = &mut one;
    let shared = &*x;
    read_behind(&x, &mut two);
    *shared + two
}
pub fn miri_write_through() -> u8 {
    let mut byte = black_box(1);
    let mut x = &mut byte;
    write_through(&mut x);
    *x
}
pub fn miri_set_through() -> u8 {
    let mut byte = black_box(1);
    let mut p = &mut byte;
    set_through(&mut p);
    *p
}
pub fn miri_set_flag() -> u8 {
    let flag = Cell::new(black_box(true));
    set_flag(&flag) + u8::from(flag.get())
}
pub fn miri_set_last_flag() -> u8 {
    let flags = [Cell::new(black_box(true)), Cell::new(false)];
    set_last_flag(&flags);
    u8::from(flags[1].get())
}
pub fn miri_has_flag() -> u8 {
    has_flag(&const { None })
}
pub fn miri_write_reads() -> u8 {
    let mut byte = black_box(1);
    let window = Window { byte: &mut byte, reads: Cell::new(0) };
    let (byte, reads) = (&*window.byte, &window.reads);
    write_reads(&window);
    *byte + reads.get() as u8
}
fn five() -> u8 {
    5
}
fn six() -> u8 {
    6
}
pub fn miri_make_fn_ub() -> u8 {
    make_fn(&black_box(0x1000))()
}
pub fn miri_store_fn_ub() -> u8 {
    let mut f: fn() -> u8 = five;
    store_fn(&mut f, &black_box(0x1000));
    f()
}
pub fn miri_copy_fn() -> u8 {
    let mut f: fn() -> u8 = five;
    copy_fn(&mut f, &(six as fn() -> u8));
    f()
}
pub fn miri_pick_fn() -> u8 {
    pick_fn(&[five])()
}
fn add_one(x: u8) -> u8 {
    x + 1
}
pub fn miri_retype_fn_ub() -> u8 {
    retype_fn(&(five as fn() -> u8))(1)
}
pub fn miri_store_other_fn_ub() -> u8 {
    let mut f: fn() -> u8 = five;
    store_other_fn(&mut f, &(add_one as fn(u8) -> u8));
    f()
}
pub fn miri_store_own_fn() -> u8 {
    let mut f: fn() -> u8 = five;
    store_own_fn(&mut f);
    f()
}
pub fn miri_store_const_fn() -> u8 {
    let mut f: fn() -> u8 = five;
    store_const_fn(&mut f);
    f()
}
pub fn miri_store_unsafe_fn() -> u8 {
    let mut f: unsafe fn() -> u8 = five;
    store_unsafe_fn(&mut f, &(six as fn() -> u8));
    unsafe { f() }
}
fn first_char(s: &str) -> u8 {
    s.chars().next().unwrap() as u32 as u8
}
pub fn miri_store_in_str() -> u8 {
    let mut s = String::from("a");
    store_in_str(&mut s, b'A');
    first_char(&s)
}
pub fn miri_store_in_str_ub() -> u8 {
    let mut s = String::from("a");
    store_in_str(&mut s, 0xC3);
    first_char(&s)
}
pub fn miri_as_text() -> u8 {
    first_char(as_text(&black_box([1])))
}
pub fn miri_as_text_ub() -> u8 {
    first_char(as_text(&black_box([0xC3])))
}
fn buffer(byte: u8) -> Buffer {
    Buffer { count: 0, data: black_box(vec![byte]) }
}
pub fn miri_write_as_ptr_ub() -> u8 {
    let v = black_box(vec![1]);
    let first = &v[0];
    write_as_ptr(&v);
    *first
}
pub fn miri_read_lent() -> u8 {
    let b = buffer(1);
    let first = &b.data[0];
    read_lent(&b) + *first
}
pub fn miri_write_lent_ub() -> u8 {
    let b = buffer(1);
    let first = &b.data[0];
    write_lent(&b);
    *first
}
pub fn miri_write_lent_back_ub() -> u8 {
    let b = buffer(1);
    let first = &b.data[0];
    write_lent_back(&b);
    *first
}
fn lend(_element: &u8, call: impl FnOnce()) -> u8 {
    call();
    0
}
pub fn miri_write_lent_and_panic_ub() -> u8 {
    let b = buffer(1);
    lend(&b.data[0], || _ = write_lent_and_panic(&b))
}
pub fn miri_write_held_and_panic_ub() -> u8 {
    let b = buffer(1);
    lend(&b.data[0], || _ = write_held_and_panic((&b, 0)))
}
pub fn miri_write_held_and_loop_ub() -> u8 {
    let b = buffer(1);
    lend(&b.data[0], || write_held_and_loop(Some(&b)))
}
pub fn miri_count_mut() -> u8 {
    let mut b = buffer(1);
    *count_mut(&mut b) = 2;
    b.count as u8 + b.data[0]
}
pub fn miri_len_mut_ub() -> u8 {
    let mut b = buffer(1);
    *len_mut(&mut b) = 2;
    b.data[1]
}
pub fn miri_data_mut() -> u8 {
    let mut b = buffer(1);
    data_mut(&mut b)[0] = 2;
    b.count as u8 + b.data[0]
}
pub fn miri_lengthen_ub() -> u8 {
    let mut b = buffer(1);
    lengthen(&mut b);
    b.data[1]
}
pub fn miri_share_buffer_ub() -> u8 {
    let (mut a, mut b) = (buffer(1), buffer(5));
    share_buffer(&mut a, &mut b);
    a.data[0] + b.data[0]
}
pub fn miri_swap_buffers() -> u8 {
    let (mut a, mut b) = (buffer(1), buffer(5));
    swap_buffers(&mut a, &mut b);
    a.data[0]
}
pub fn miri_store_element() -> u8 {
    let mut flags = black_box(vec![false]);
    store_element(&mut flags, 1);
    flags[0] as u8
}
pub fn miri_store_element_ub() -> u8 {
    let mut flags = black_box(vec![false]);
    store_element(&mut flags, 2);
    flags[0] as u8
}
pub fn miri_write_past_ub() -> u8 {
    let mut v = black_box(vec![1]);
    write_past(&mut v);
    v[0]
}
pub fn miri_element_ub() -> u8 {
    let v = black_box(vec![1]);
    let first = &v[0];
    *element(&v) = 2;
    *first
}
pub fn miri_element_mut() -> u8 {
    let mut v = black_box(vec![1]);
    *element_mut(&mut v) = 2;
    v[0]
}
pub fn miri_element_beside_ub() -> u8 {
    let v = black_box(vec![1]);
    let first = &v[0];
    *element_beside(&v, &mut &1) = 2;
    *first
}
pub fn miri_element_mut_beside() -> u8 {
    let mut v = black_box(vec![1]);
    *element_mut_beside(&mut v, &mut &1) = 2;
    v[0]
}
pub fn miri_put_back_ub() -> u8 {
    let mut b = buffer(1);
    let p = b.data.as_mut_ptr();
    put_back(&mut b);
    unsafe { *p = 3 };
    b.data[0]
}
pub fn miri_put_back_beside_ub() -> u8 {
    let (mut b, two) = (buffer(1), black_box(2));
    let p = b.data.as_mut_ptr();
    put_back_beside(&mut b, &mut &two);
    unsafe { *p = 3 };
    b.data[0]
}
fn empty_at(p: *mut u8) -> Vec<u8> {
    unsafe { Vec::from_raw_parts(p, 0, 0) }
}
pub fn miri_enlarge_ub() -> u8 {
    let (mut one, two) = (black_box(1), black_box(2));
    let mut b = Buffer { count: 0, data: empty_at(&raw mut one) };
    enlarge(&mut b, &mut &two);
    drop(b);
    one
}
pub fn miri_count_beside_empty() -> u8 {
    let (mut one, two) = (black_box(1), black_box(2));
    let mut b = Buffer { count: 0, data: empty_at(&raw mut one) };
    count_beside_empty(&mut b, &mut &two);
    b.count as u8
}
pub fn miri_store_empty() -> u8 {
    let mut one = black_box(1);
    let b = Buffer { count: 0, data: empty_at(&raw mut one) };
    let mut slot = &[];
    store_empty(&b, &mut slot);
    slot.len() as u8
}
pub fn miri_leak_buffer() -> u8 {
    let mut b = buffer(1);
    let p = b.data.as_mut_ptr();
    leak_buffer(&mut b);
    drop(unsafe { Vec::from_raw_parts(p, 0, 1) });
    b.data.len() as u8
}
pub fn miri_count_mut_leaked() -> u8 {
    let mut b = buffer(1);
    let p = b.data.as_mut_ptr();
    leak_buffer(&mut b);
    *count_mut(&mut b) = 2;
    drop(unsafe { Vec::from_raw_parts(p, 0, 1) });
    b.count as u8
}
pub fn miri_write_empty_new() -> u8 {
    let mut one = black_box(1);
    let mut other = &mut one;
    write_empty(&mut Vec::new(), &mut other);
    *other
}
pub fn miri_write_empty_beside_new() -> u8 {
    let one = black_box(1);
    write_empty_beside(&mut Vec::new(), &one);
    one
}
pub fn miri_write_empty() -> u8 {
    let (mut v, mut one) = (black_box(vec![1]), black_box(1));
    let mut other = &mut one;
    write_empty(&mut v, &mut other);
    *other
}
pub fn miri_write_empty_ub() -> u8 {
    let mut one = black_box(1);
    let p = &raw mut one;
    let mut other = unsafe { &mut *p };
    write_empty(&mut empty_at(p), &mut other);
    *other
}
pub fn miri_write_empty_shared_ub() -> u8 {
    let mut one = black_box(1);
    let p = &raw mut one;
    let mut other = unsafe { &mut *p };
    write_empty_shared(&empty_at(p), &mut other);
    *other
}
pub fn miri_read_empty_ub() -> u8 {
    let mut one = black_box(1);
    let p = &raw mut one;
    let mut other = unsafe { &mut *p };
    *other = 2;
    let byte = read_empty(&empty_at(p), &mut other);
    *other = 3;
    byte
}
pub fn miri_use_empty() -> u8 {
    let mut pair = [1_u8, black_box(5)];
    let p = &raw mut pair as *mut u8;
    use_empty(&empty_at(unsafe { p.add(1) }))
}
pub fn miri_use_empty_twin_ub() -> u8 {
    let mut pair = [1_u8, black_box(5)];
    let p = &raw mut pair as *mut u8;
    use_empty(&empty_at(ptr::without_provenance_mut(p.addr() + 1)))
}
pub fn miri_write_other() -> u8 {
    let mut one = black_box(1);
    let p = &raw mut one;
    let mut other = unsafe { &mut *p };
    write_other(&empty_at(p), &mut other);
    *other
}
pub fn miri_write_passed() -> u8 {
    let (mut one, two) = (black_box(1), black_box(2));
    let p = &raw mut one;
    write_passed(&empty_at(p), unsafe { &mut *p }, &mut &two);
    one
}
pub fn miri_write_empty_beside_ub() -> u8 {
    let mut pair = [1, black_box(1)];
    let p = &raw mut pair as *mut u8;
    let (first, second) = unsafe { (&*p, &mut *p.add(1)) };
    write_empty_beside(&mut empty_at(unsafe { p.add(1) }), first);
    *second
}
pub fn miri_has_address() -> u8 {
    let mut one = black_box(1);
    has_address(&[empty_at(&raw mut one)])
}
fn slab(mapping: Option<Vec<usize>>) -> Slab {
    Slab { data: black_box(vec![1, 5]), count: 2, symbol_size: 1, mapping: black_box(mapping) }
}
pub fn miri_pair_mut() -> u8 {
    let mut slab = slab(None);
    let (dest, src) = pair_mut(&mut slab, 0, 1);
    dest[0] += src[0];
    slab.data[0]
}
pub fn miri_pair_mut_mapped() -> u8 {
    let mut slab = slab(Some(vec![1, 0]));
    let (dest, src) = pair_mut(&mut slab, 0, 1);
    dest[0] += 2 * src[0];
    slab.data[1]
}
pub fn miri_pair_mut_empty() -> u8 {
    let mut slab = slab(Some(Vec::new()));
    let call = std::panic::AssertUnwindSafe(|| _ = pair_mut(&mut slab, 0, 1));
    std::panic::catch_unwind(call).is_err() as u8
}
pub fn miri_pop_and_write() -> u8 {
    let (mut v, mut first) = (black_box(vec![0..5]), 1);
    pop_and_write(&mut v, &mut first) as u8 + first + v.len() as u8
}
pub fn miri_take_and_write() -> u8 {
    let (mut data, mut first) = (black_box(Some(vec![5])), 1);
    let taken = take_and_write(&mut data, &mut first).unwrap();
    taken[0] + first + data.is_some() as u8
}
pub fn miri_write_and_sum() -> u8 {
    let mut first = 1;
    write_and_sum(&mut first, black_box(vec![Byte(3), Byte(4)])) + first
}
pub fn miri_set_element() -> u8 {
    let v = black_box(vec![Cell::new(1)]);
    set_element(&v, &5) + v[0].get()
}
fn cells() -> Cells {
    Cells { count: Cell::new(0), data: black_box(vec![Cell::new(1)]) }
}
pub fn miri_view_first_ub() -> u8 {
    let c = cells();
    let first = view_first(&c);
    c.data[0].set(2);
    *first
}
pub fn miri_count_up() -> u8 {
    let c = cells();
    count_up(&c);
    c.count.get() as u8 + c.data[0].get()
}
fn in_cell(byte: u8) -> InCell {
    InCell { count: Cell::new(0), data: Cell::new(black_box(vec![byte])) }
}
pub fn miri_share_in_cells_ub() -> u8 {
    let (a, b) = (in_cell(1), in_cell(5));
    share_in_cells(&a, &b);
    a.data.take()[0] + b.data.take()[0]
}
pub fn miri_count_up_text() -> u8 {
    let data = Cell::new(black_box("a".to_string()));
    let c = TextInCell { count: Cell::new(0), data };
    count_up_text(&c);
    c.count.get() as u8 + c.data.take().len() as u8
}
pub fn miri_count_up_box() -> u8 {
    let c = BoxInCell { count: Cell::new(0), data: Cell::new(Box::new(black_box(1))) };
    count_up_box(&c);
    c.count.get() as u8 + *c.data.into_inner()
}
"#;

/// Watches every run, as the claims about a program with unsafe code do. The
/// functions without any have the same runs either way.
const RUN_END_LEAN: &str = "
attribute [local instance] watchedRuns

private def returnsTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned _)) => true
  | _ => false

private def abortsTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.aborted _)) => true
  | _ => false

private def endsTb : StepResult StateTb TerminalOut → Bool
  | .done _ => true
  | _ => false

private noncomputable def lastStateTb : Nat → Program → StateTb → Option StateTb
  | 0, _, _ => none
  | n + 1, p, s =>
    match evalStepTbWith p { bodyMeta := [] } 0 s with
    | .step s' => lastStateTb n p s'
    | _ => some s

/-- Whether the machine does not admit this step. -/
private def stopsTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .unsupported) => true
  | _ => false

/-- The last step of the run, if it starts. -/
private noncomputable def endTb (p : Program) (q : Query) :
    Option (StepResult StateTb TerminalOut) :=
  match initStateTbWith p { bodyMeta := [] } q with
  | .error _ => none
  | .ok s => (lastStateTb 256 p s).map (evalStepTbWith p { bodyMeta := [] } 0)

/-- Whether the run is refused at its end, where it would return, unwind, or
abort if nothing watched it. -/
private noncomputable def refusedAtEndTb (p : Program) (q : Query) : Bool :=
  programMayBreakRefsTb p &&
    match initStateTbWith p { bodyMeta := [] } q with
    | .error _ => false
    | .ok s =>
      match lastStateTb 256 p s with
      | none => false
      | some s =>
        (match evalStepTbWith p { bodyMeta := [] } 0 s with
          | .fault .unsupported => true
          | _ => false) &&
          endsTb (evalStepTbWith (runs := unwatchedRuns) p { bodyMeta := [] } 0 s)

/-- The state after `n` steps, if the run gets that far. -/
private noncomputable def afterTb : Nat → Program → StateTb → Option StateTb
  | 0, _, s => some s
  | n + 1, p, s =>
    match evalStepTbWith p { bodyMeta := [] } 0 s with
    | .step s' => afterTb n p s'
    | _ => none

/-- Whether the run still goes on after many steps, and has kept to the memory
that it may use exactly if `kept` holds (`EndlessRunsKeptTb`). -/
private noncomputable def endlessTb (kept : Bool) (p : Program) (q : Query) :
    Bool :=
  programMayBreakRefsTb p &&
    match initStateTbWith p { bodyMeta := [] } q with
    | .error _ => false
    | .ok s =>
      match afterTb 64 p s with
      | none => false
      | some s => if kept then tbUsesKept p.vtables s
        else !tbUsesKept p.vtables s

/-- Whether the claims about the first body of `p` leave out the caller `q`,
because a `Vec` without a buffer has a pointer with provenance. -/
private noncomputable def leftOutTb (p : Program) (q : Query) : Bool :=
  match Trusted.MirSemantics.getElem? p.bodies p.entryDefId with
  | none => false
  | some body => asksPlainVecsTb body &&
    !emptyVecsPlainTb ((body.locals.drop 1).take body.argumentCount) q.args
      q.callerMem

/-- Whether the claims about the first body of `p` leave out the caller `q`,
because no safe code can make its references. -/
private noncomputable def notSafeTb (p : Program) (q : Query) : Bool :=
  match Trusted.MirSemantics.getElem? p.bodies p.entryDefId with
  | none => false
  | some body => asksSafeRefsTb body && !safeRefsTb body q

/-- Whether the run can start from `q` (`ValidEntryArgsTb`). -/
private def startsTb (p : Program) (q : Query) : Prop :=
  ∃ body, Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body ∧
    ValidEntryArgsTb body q

/-- Whether the claims about the first body of `p` cover `q`. -/
private noncomputable def coveredTb (p : Program) (q : Query) : Prop :=
  ∃ body, Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body ∧
    ClaimEntryTb body q

private theorem covered {p : Program} {q : Query} (body : Body)
    (hbody : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hvalid : ValidEntryArgsTb body q)
    (hbytes : asksPlainBytesTb body = false ∨
      callerBytesPlainTb ((body.locals.drop 1).take body.argumentCount)
        q.args q.callerMem = true)
    (hvecs : asksPlainVecsTb body = false ∨
      emptyVecsPlainTb ((body.locals.drop 1).take body.argumentCount)
        q.args q.callerMem = true)
    (hrefs : asksSafeRefsTb body = false ∨ safeRefsTb body q = true) :
    coveredTb p q := by
  refine ⟨body, hbody, ?_⟩
  unfold ClaimEntryTb PlainEntryTb
  cases h : asksPlainBytesTb body <;> cases h' : asksPlainVecsTb body <;>
    cases h'' : asksSafeRefsTb body <;> simp_all
";

/// A caller that uses what the function has left.
#[derive(Clone, Copy)]
enum Caller {
    /// It reads this byte at the end.
    Reads(u8),
    /// It has undefined behavior.
    Undefined,
    /// Safe code cannot call the function like that, but the entry domain has
    /// this caller.
    Impossible,
    /// Safe code cannot call the function like that either, and the claims
    /// leave this caller out. A run can start from it.
    NotSafe,
    /// It waits forever, because the function never returns. Miri cannot run
    /// this one.
    Waits,
    /// It reads this byte at the end, but the claims leave it out. Another
    /// caller stands for it.
    LeftOut(u8),
}

/// What the Lean machine says about the function.
#[derive(Clone, Copy, PartialEq)]
enum End {
    Returns,
    /// The function panics, which aborts the program here.
    Aborts,
    /// It refuses the end of the run.
    Refused,
    /// The run never ends, and the claims refuse it.
    Endless,
    /// The run never ends, and the claims do not refuse it.
    Loops,
    /// It refuses a step before that.
    Stops,
    /// The function itself has undefined behavior.
    Faults,
}

fn allocation(alloc_id: u64, align_log2: u32, bytes: &[u8], prov: Option<u64>) -> LeanAllocation {
    LeanAllocation {
        alloc_id,
        align_log2,
        mutability: LeanMutability::Mut,
        bytes: le_bytes_with_prov(bytes, prov),
        live: true,
    }
}

/// `Window { byte, reads: Cell::new(1) }` in allocation 9, with `byte` in
/// allocation 2.
fn window() -> LeanAllocation {
    let mut window = allocation(9, 3, &[0; 8], Some(2));
    window.bytes.extend(le_bytes_with_prov(&[1, 0, 0, 0, 0, 0, 0, 0], None));
    window
}

/// `Config { verbose, level: 1 }` in allocation 6, with `verbose` at `offset`
/// of allocation `verbose`.
fn config(verbose: u64, offset: u8) -> LeanAllocation {
    let mut config = allocation(6, 3, &[offset, 0, 0, 0, 0, 0, 0, 0], Some(verbose));
    config.bytes.extend(le_bytes_with_prov(&[1, 0, 0, 0, 0, 0, 0, 0], None));
    config
}

/// The allocations that the pointers in `arg` point to.
fn targets(arg: &LeanVal) -> Vec<u64> {
    match arg {
        LeanVal::Ptr(ptr) | LeanVal::SlicePtr { ptr, .. } | LeanVal::Vec { ptr, .. } => {
            ptr.alloc_id.into_iter().collect()
        }
        LeanVal::OptionVal(Some(arg)) | LeanVal::AdtVal { payload: arg, .. } => targets(arg),
        LeanVal::Tuple(args) => args.iter().flat_map(targets).collect(),
        _ => vec![],
    }
}

/// `query` with only the memory that its arguments lead to. The claims about
/// some functions cover no caller with a pointer in other memory
/// (`callerBytesPlainTb`).
fn reached(query: &LeanQuery) -> LeanQuery {
    let mut ids: Vec<_> = query.args.iter().flat_map(targets).collect();
    let mut next = 0;
    while let Some(&id) = ids.get(next) {
        for allocation in query.caller_mem.iter().filter(|a| a.alloc_id == id) {
            for byte in &allocation.bytes {
                if let LeanAllocByte::Init { prov: Some(to), .. } = byte
                    && !ids.contains(to)
                {
                    ids.push(*to);
                }
            }
        }
        next += 1;
    }
    let mut query = query.clone();
    query.caller_mem.retain(|allocation| ids.contains(&allocation.alloc_id));
    query
}

/// `Buffer { count: 0, data }` in allocation `alloc_id`, and before it the
/// `Vec` `data` with one element in allocation `buffer`.
fn buffer(alloc_id: u64, buffer: u64) -> LeanAllocation {
    let word = |n: u64, prov| le_bytes_with_prov(&n.to_le_bytes(), prov);
    let mut handle = allocation(alloc_id, 3, &[], None);
    handle.bytes = [word(0, None), word(1, None), word(0, Some(buffer)), word(1, None)].concat();
    handle
}

#[test]
fn run_end_tb_differential_probes_pass_live() {
    use Caller::{Impossible, LeftOut, NotSafe, Reads, Undefined, Waits};
    use End::{Aborts, Endless, Faults, Loops, Refused, Returns, Stops};

    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-run-end-tb-")
        .tempdir()
        .expect("create differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");

    let on = |pointers: &[u64], byte: Option<u128>, caller_mem| LeanQuery {
        args: pointers
            .iter()
            .map(|pointer| ptr_arg(Some(*pointer), 0))
            .chain(byte.map(|byte| scalar_val(LeanIntWidth::I8, byte)))
            .collect(),
        caller_mem,
    };
    // Allocations 2 and 4 have the byte 1, and the allocations 3 and 8 a
    // reference to them. Allocation 5 is `Some(1)`, allocation 7 a `Slot` with
    // `used` and the value 1, and allocation 9 a `Window` to allocation 2.
    // Allocation 10 has eight bytes, or a `Cell<usize>`, allocation 11 the
    // integer 0x1000, the allocations 12 and 13 the address of a function, and
    // allocation 14 the byte 0xC3.
    let query = |pointers: &[u64], byte, used: u8, config| {
        let caller_mem = vec![
            allocation(2, 0, &[1], None),
            allocation(3, 3, &[0; 8], Some(2)),
            allocation(4, 0, &[1], None),
            allocation(5, 2, &[1, 0, 0, 0, 1, 0, 0, 0], None),
            config,
            allocation(7, 0, &[used, 1], None),
            allocation(8, 3, &[0; 8], Some(4)),
            window(),
            allocation(10, 3, &[1, 0, 0, 0, 0, 0, 0, 0], None),
            allocation(11, 3, &[0, 0x10, 0, 0, 0, 0, 0, 0], None),
            allocation(12, 3, &[1, 0, 0, 0, 0, 0, 0, 0], Some(0)),
            allocation(13, 3, &[2, 0, 0, 0, 0, 0, 0, 0], Some(0)),
            allocation(14, 0, &[0xC3], None),
        ];
        on(pointers, byte, caller_mem)
    };
    let with = |pointers: &[u64], byte| query(pointers, byte, 1, config(2, 0));
    // Allocation 2 has two bytes, and allocation 3 a reference to the first.
    let pair_as = |first| LeanQuery {
        args: vec![first],
        caller_mem: vec![allocation(2, 0, &[1, 1], None), allocation(3, 3, &[0; 8], Some(2))],
    };
    let pair = |pointer| pair_as(ptr_arg(Some(pointer), 0));
    let first = || ptr_arg(Some(2), 0);
    // A reference to read-only memory.
    let constant = |bytes: &[u8]| {
        let mut query = on(&[2], None, vec![allocation(2, 0, bytes, None)]);
        query.caller_mem[0].mutability = LeanMutability::Shared;
        query
    };
    let flags_of = |bytes: &[u8]| LeanQuery {
        args: vec![slice_arg(Some(2), 0, bytes.len() as u64)],
        caller_mem: vec![allocation(2, 0, bytes, None)],
    };
    // And a reference to both bytes before it.
    let mut alias = pair(3);
    alias.args.insert(0, slice_arg(Some(2), 0, 2));
    let mut apart = pair(3);
    apart.args.push(ptr_arg(Some(4), 0));
    apart.caller_mem.push(allocation(4, 0, &[1], None));
    // References to the bytes of allocation 2, stored or passed.
    let stored = |last| LeanQuery {
        args: vec![ptr_arg(Some(3), 0), ptr_arg(Some(4), 0)],
        caller_mem: vec![
            allocation(2, 0, &[1, last], None),
            allocation(3, 3, &[0; 8], Some(2)),
            allocation(4, 3, &[1, 0, 0, 0, 0, 0, 0, 0], Some(2)),
        ],
    };
    let passed = |second| LeanQuery {
        args: vec![ptr_arg(Some(2), 0), ptr_arg(Some(2), second)],
        caller_mem: vec![allocation(2, 0, &[1, 1], None)],
    };
    let mut through = pair(3);
    through.args.insert(0, ptr_arg(Some(2), 1));
    // `Text { name, data }`, whose bytes are in the allocations 3 and 4, and a
    // reference to allocation 2.
    let data = LeanVal::Vec {
        ptr: LeanPtrVal { alloc_id: Some(4), offset_bytes: 0, width: LeanIntWidth::Isize },
        cap: 1,
        len: 1,
    };
    let moved = LeanQuery {
        args: vec![LeanVal::Tuple(vec![slice_arg(Some(3), 0, 1), data]), first()],
        caller_mem: vec![
            allocation(2, 0, &[1], None),
            allocation(3, 0, &[2], None),
            allocation(4, 0, &[3], None),
        ],
    };
    // `List { start, len: 2 }` in allocation 6, with `start` pointing to
    // allocation 2.
    let list = |allocations: &[LeanAllocation]| {
        let mut list = allocation(6, 3, &[0; 8], Some(2));
        list.bytes.extend(le_bytes_with_prov(&[2, 0, 0, 0, 0, 0, 0, 0], None));
        LeanQuery {
            args: vec![ptr_arg(Some(6), 0), scalar_val(LeanIntWidth::Isize, 1)],
            caller_mem: [allocations, &[list]].concat(),
        }
    };
    // The first and the last of three bytes.
    let ends = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), ptr_arg(Some(2), 2)],
        caller_mem: vec![allocation(2, 0, &[1, 1, 1], None)],
    };
    // Allocation 4 was freed, and allocation 8 has a pointer to it.
    let freed = |pointer| {
        let mut query = with(&[pointer], None);
        for allocation in query.caller_mem.iter_mut().filter(|a| a.alloc_id == 4) {
            allocation.live = false;
        }
        query
    };
    // Allocation 2 has a reference to `target`, which is allocation 4, or to
    // allocation 3, which has the reference to `target`.
    let behind = |target| on(&[2], None, vec![allocation(2, 3, &[0; 8], Some(4)), target]);
    let deep = |target| {
        let slot = |alloc_id, to| allocation(alloc_id, 3, &[0; 8], Some(to));
        on(&[2], None, vec![slot(2, 3), slot(3, 4), target])
    };
    let word = || allocation(4, 3, &[1, 0, 0, 0, 0, 0, 0, 0], None);
    let payload = || allocation(4, 0, &[1, 1], None);
    let code = allocation(4, 3, &[5, 0, 0, 0, 0, 0, 0, 0], None);
    // Allocation 2 has a reference to the two bytes in allocation 4.
    let mut slice = behind(allocation(4, 0, &[1, 1], None));
    slice.caller_mem[0].bytes.extend(le_bytes_with_prov(&[2, 0, 0, 0, 0, 0, 0, 0], None));
    // A `Slot` in allocation 7, and a reference in allocation 3 to the byte 1
    // of the allocation `alloc_id`.
    let taken = |alloc_id| {
        let offset = if alloc_id == 7 { 1 } else { 0 };
        on(
            &[7, 3],
            None,
            vec![
                allocation(7, 0, &[1, 1], None),
                allocation(3, 3, &[offset, 0, 0, 0, 0, 0, 0, 0], Some(alloc_id)),
                allocation(4, 0, &[1], None),
            ],
        )
    };
    // `Some` of the first of these references.
    let mut optional = with(&[3], None);
    optional.args[0] = LeanVal::OptionVal(Some(Box::new(optional.args[0].clone())));
    // The byte in allocation `alloc_id` as a slice or a `str`, and then `byte`.
    let text = |alloc_id, byte| {
        let mut query = with(&[], byte);
        query.args.insert(0, slice_arg(Some(alloc_id), 0, 1));
        query
    };
    // Allocations 2 and 4 have a `Buffer`, `Cells`, or `InCell` each, whose
    // vectors have the bytes 1 and 5 in the allocations 3 and 5. The `Vec`
    // starts at byte 8.
    let buffers = |pointers: &[(u64, u64)], byte: Option<u128>| LeanQuery {
        args: pointers
            .iter()
            .map(|(alloc_id, offset)| ptr_arg(Some(*alloc_id), *offset))
            .chain(byte.map(|byte| scalar_val(LeanIntWidth::I8, byte)))
            .collect(),
        caller_mem: vec![
            buffer(2, 3),
            allocation(3, 0, &[1], None),
            buffer(4, 5),
            allocation(5, 0, &[5], None),
        ],
    };
    let one = |byte| buffers(&[(2, 0)], byte);
    let two = || buffers(&[(2, 0), (4, 0)], None);
    let mut held = one(None);
    held.args[0] = LeanVal::Tuple(vec![held.args[0].clone(), scalar_val(LeanIntWidth::I8, 0)]);
    let mut maybe = one(None);
    let some = Box::new(LeanVal::Tuple(maybe.args.clone()));
    maybe.args = vec![LeanVal::AdtVal { variant: 1, payload: some }];
    let flags = |byte| buffers(&[(2, 8)], Some(byte));
    let vector = || buffers(&[(2, 8)], None);
    // And a reference to a reference to the other buffer.
    let and_other = |mut query: LeanQuery| {
        query.args.push(ptr_arg(Some(8), 0));
        query.caller_mem.push(allocation(8, 3, &[0; 8], Some(5)));
        query
    };
    let beside = and_other(vector());
    let mut of_cells = vector();
    of_cells.args.push(ptr_arg(Some(5), 0));
    let mut within = vector();
    within.args.push(ptr_arg(Some(8), 0));
    within.caller_mem.push(allocation(8, 3, &[0; 8], Some(3)));
    // A `Buffer` whose `Vec` has the capacity 0, although its pointer leads to
    // allocation 3.
    let without_buffer = |mut query: LeanQuery| {
        for word in [8..16, 24..32] {
            let zero = le_bytes_with_prov(&[0; 8], None);
            query.caller_mem[0].bytes[word].clone_from_slice(&zero);
        }
        query
    };
    let unowned = without_buffer(and_other(one(None)));
    // A `Vec` without a buffer in allocation 6, whose pointer has the bytes of
    // `pointer`, and an argument that leads to allocation 2.
    let empty = |pointer: u64, prov, last| {
        let mut empty = allocation(6, 3, &[0; 8], None);
        empty.bytes.extend(le_bytes_with_prov(&pointer.to_le_bytes(), prov));
        empty.bytes.extend(le_bytes_with_prov(&[0; 8], None));
        let caller_mem =
            vec![empty, allocation(2, 0, &[1, 1], None), allocation(3, 3, &[0; 8], Some(2))];
        on(&[6, last], None, caller_mem)
    };
    let alone = |pointer, prov| {
        let mut alone = empty(pointer, prov, 2);
        alone.args.truncate(1);
        alone
    };
    let mut passed_empty = and_other(empty(2 << 32, None, 2));
    passed_empty.caller_mem.push(allocation(5, 0, &[1], None));
    let mut addressed = empty(2 << 32, None, 2);
    addressed.args = vec![slice_arg(Some(6), 0, 1)];
    // A `Slab` in allocation 2, with the symbols 1 and 5 in allocation 3. Its
    // `mapping` has the capacity `cap`, a pointer, and the length `len`. This
    // capacity says that there is none.
    let none = u64::MAX;
    let slab = |cap: u64, pointer: u64, prov, len: u64| {
        let word = |n: u64, prov| le_bytes_with_prov(&n.to_le_bytes(), prov);
        let mut slab = allocation(2, 3, &[], None);
        slab.bytes = [
            [word(2, None), word(0, Some(3)), word(2, None)].concat(),
            [word(2, None), word(1, None)].concat(),
            [word(cap, None), word(pointer, prov), word(len, None)].concat(),
        ]
        .concat();
        let mut indices = allocation(5, 3, &1_u64.to_le_bytes(), None);
        indices.bytes.extend(word(0, None));
        let mut query = on(&[2], None, vec![slab, allocation(3, 0, &[1, 5], None), indices]);
        query.args.extend([0, 1].map(|i| scalar_val(LeanIntWidth::Isize, i)));
        query
    };
    // A reference to a vector with one element, which is `0..5` or the byte 5
    // in allocation 5, and one to allocation 2.
    let stack = |element| LeanQuery {
        args: vec![ptr_arg(Some(6), 8), ptr_arg(Some(2), 0)],
        caller_mem: vec![buffer(6, 5), element, allocation(2, 0, &[1], None)],
    };
    let mut range = allocation(5, 3, &[0; 8], None);
    range.bytes.extend(le_bytes_with_prov(&[5, 0, 0, 0, 0, 0, 0, 0], None));
    // Two bytes in a vector that the function gets by value.
    let mut summed = with(&[2], None);
    let pointer = LeanPtrVal { alloc_id: Some(3), offset_bytes: 0, width: LeanIntWidth::Isize };
    summed.args.push(LeanVal::Vec { ptr: pointer, cap: 2, len: 2 });
    summed.caller_mem = vec![allocation(2, 0, &[1], None), allocation(3, 0, &[3, 4], None)];
    // Allocation 2 has a `BoxInCell` with the byte 1 in allocation 3.
    let mut boxed = allocation(2, 3, &[0; 8], None);
    boxed.bytes.extend(le_bytes_with_prov(&[0; 8], Some(3)));
    let boxed = on(&[2], None, vec![boxed, allocation(3, 0, &[1], None)]);
    let probes = [
        ("store_local_ub", "store_local", with(&[3], Some(7)), Undefined, Refused),
        ("store_holder_ub", "store_holder", with(&[3], Some(7)), Undefined, Refused),
        ("store_by_fn_ub", "store_by_fn", with(&[3], Some(7)), Undefined, Refused),
        ("store_constant", "store_constant", with(&[3], None), Reads(5), Returns),
        ("store_flag_ub", "store_flag", with(&[3, 4], None), Undefined, Refused),
        ("store_disabled_ub", "store_disabled", with(&[3, 4], None), Undefined, Refused),
        ("store_frozen_ub", "store_frozen", with(&[3, 4], None), Undefined, Refused),
        ("store_and_return_ub", "store_and_return", with(&[3, 4], None), Undefined, Refused),
        ("copy_ref_ub", "copy_ref", with(&[3, 8], None), Undefined, Refused),
        ("swap_refs", "swap_refs", with(&[3, 8], None), Reads(2), Returns),
        ("name_itself_ub", "name_itself", with(&[6], None), Undefined, Refused),
        ("store_byte", "store_byte", with(&[2], Some(1)), Reads(1), Returns),
        ("store_byte_ub", "store_byte", with(&[2], Some(2)), Undefined, Refused),
        ("store_cell_byte", "store_cell_byte", with(&[2], Some(1)), Reads(1), Returns),
        ("store_cell_byte_ub", "store_cell_byte", with(&[2], Some(2)), Undefined, Refused),
        ("make_mut_ub", "make_mut", with(&[2], None), Undefined, Refused),
        ("as_byte_ub", "as_byte", with(&[2], None), Undefined, Refused),
        ("as_flag", "as_flag", with(&[2], None), Reads(1), Returns),
        ("shared_as_cell_ub", "shared_as_cell", with(&[2], None), Undefined, Refused),
        ("mut_as_cell", "mut_as_cell", with(&[2], None), Reads(2), Returns),
        ("frozen_as_cell_ub", "frozen_as_cell", with(&[2], None), Undefined, Refused),
        ("cell_from_mut_ub", "cell_from_mut", with(&[2], None), Undefined, Refused),
        ("window_byte", "window_byte", with(&[9], None), Reads(2), Returns),
        ("byte_at", "byte_at", with(&[10, 10], None), Reads(2), Returns),
        ("cell_as_shared_ub", "cell_as_shared", with(&[2], None), Undefined, Refused),
        ("cell_as_mut_ub", "cell_as_mut", with(&[2], None), Undefined, Refused),
        ("inside_cell", "inside_cell", with(&[2], None), Reads(2), Returns),
        // These functions are sound, but the model does not see why. It knows
        // neither who can use the contents of an `UnsafeCell`, nor which bytes
        // of an enum are its payload, nor that a caller cannot use `*p` and
        // `*q` of `store_inner` at the same time.
        ("slot_get", "slot_get", with(&[7], None), Reads(2), Refused),
        ("slot_take", "slot_take", query(&[7], None, 0, config(2, 0)), Reads(2), Refused),
        ("payload", "payload", with(&[5], None), Reads(2), Refused),
        ("store_payload", "store_payload", with(&[3, 7], None), Reads(3), Refused),
        ("store_inner", "store_inner", with(&[3, 8], None), Reads(3), Refused),
        // Nor does it know that the two types have the same values, or what a
        // contract allows.
        ("signed", "signed", with(&[2], None), Reads(1), Refused),
        ("from_pointer", "from_pointer", with(&[2], None), Reads(2), Refused),
        ("after_header", "after_header", pair(2), Reads(2), Refused),
        (
            "replace_seen",
            "replace_seen",
            on(
                &[2, 3],
                None,
                vec![allocation(2, 0, &[1], None), allocation(3, 3, &[0; 8], Some(2))],
            ),
            Reads(1),
            Refused,
        ),
        // Or that the caller has nothing left of an argument.
        ("text_len", "text_len", moved, Reads(5), Refused),
        // The entry domain has a caller whose `done` and `count` are the same
        // byte, where the 5 is not a `bool`.
        ("count", "count", with(&[2, 4], None), Reads(5), Returns),
        (
            "count_same",
            "count",
            on(&[2, 2], None, vec![allocation(2, 0, &[1], None)]),
            Impossible,
            Refused,
        ),
        // And one whose `count` and `*seen` are the same byte.
        ("count_beside", "count_beside", with(&[4, 3], None), Reads(3), Returns),
        ("count_beside_same", "count_beside", with(&[2, 3], None), Impossible, Refused),
        // `set_level` may do its work. A run can also start from a caller whose
        // `verbose` is the byte `level`. The end asks nothing of it.
        ("set_level", "set_level", with(&[6], Some(2)), Reads(3), Returns),
        ("set_level_raw", "set_level_raw", with(&[6], Some(2)), Reads(3), Returns),
        (
            "set_level_raw_self",
            "set_level_raw",
            on(&[6], Some(2), vec![config(6, 8)]),
            NotSafe,
            Returns,
        ),
        ("write_beside_ub", "write_beside", pair(2), Undefined, Refused),
        ("write_beside_flag_ub", "write_beside", pair(2), Undefined, Refused),
        // The entry domain also has a caller with nothing next to the byte.
        ("write_beside_end", "write_beside", with(&[2], None), Impossible, Faults),
        ("read_beside_ub", "read_beside", pair(2), Undefined, Refused),
        ("write_beside_stored_ub", "write_beside_stored", pair(3), Undefined, Refused),
        ("read_beside_stored_ub", "read_beside_stored", pair(3), Undefined, Refused),
        ("write_beside_nothing_ub", "write_beside_nothing", pair(2), Undefined, Refused),
        ("cell_beside_ub", "cell_beside", pair(2), Undefined, Refused),
        ("widen_ub", "widen", pair(2), Undefined, Refused),
        ("next_ub", "next", pair(2), Undefined, Refused),
        ("beside_nothing_ub", "beside_nothing", pair(2), Undefined, Refused),
        (
            "write_beside_option_ub",
            "write_beside_option",
            pair_as(LeanVal::AdtVal {
                variant: 1,
                payload: Box::new(LeanVal::Tuple(vec![first()])),
            }),
            Undefined,
            Refused,
        ),
        (
            "write_beside_part_ub",
            "write_beside_part",
            pair_as(LeanVal::Tuple(vec![first(), scalar_val(LeanIntWidth::I8, 1)])),
            Undefined,
            Refused,
        ),
        (
            "write_beside_field_ub",
            "write_beside_field",
            pair_as(LeanVal::Tuple(vec![first()])),
            Undefined,
            Refused,
        ),
        ("write_beside_raw_ub", "write_beside_raw", pair(2), Undefined, Refused),
        ("write_beside_non_null_ub", "write_beside_non_null", pair(2), Undefined, Refused),
        ("write_beside_cell_ub", "write_beside_cell", pair(3), Undefined, Refused),
        ("write_into_slice_ub", "write_into_slice", alias, Undefined, Faults),
        ("write_beside_address_ub", "write_beside_address", pair(2), Undefined, Refused),
        // A limit of the model: it does not know the contract, and accepts this
        // run also if the contract allows the use of only one byte.
        ("write_beside_contract_ub", "write_beside_contract", pair(2), Undefined, Returns),
        ("write_beside_apart_ub", "write_beside_apart", apart, Undefined, Refused),
        // Another one: it does not know that the result has the lifetime of
        // the reference in `lease`, and not that of `lease` (#142).
        ("outlives_ub", "outlives", with(&[3], None), Undefined, Returns),
        ("store_through", "store_through", through, Reads(2), Returns),
        // The model does not know what the module of `List` guarantees. No
        // claim about `list_get` has a proof anyway, because it would also
        // cover a `List` whose pointer dangles.
        ("list_get", "list_get", list(&[allocation(2, 0, &[1, 2], None)]), Reads(2), Refused),
        ("list_get_dangling", "list_get", list(&[]), Impossible, Faults),
        // The end of a run cannot know whether the caller has written through
        // its reference to the second byte before. If not, it is fine to read
        // the byte.
        ("read_next", "read_next", stored(2), Reads(2), Refused),
        ("read_next_ub", "read_next", stored(2), Undefined, Refused),
        ("read_second", "read_second", stored(2), Reads(2), Returns),
        ("write_next_ub", "write_next", stored(1), Undefined, Refused),
        ("write_next_written_ub", "write_next", stored(2), Undefined, Refused),
        ("write_both", "write_both", stored(1), Reads(5), Returns),
        ("next_cell_ub", "next_cell", passed(1), Undefined, Refused),
        ("next_cell_written_ub", "next_cell", passed(1), Undefined, Refused),
        ("second_cell", "second_cell", passed(1), Reads(2), Returns),
        ("next_of_cells_ub", "next_of_cells", passed(1), Undefined, Refused),
        ("second_of_cells", "second_of_cells", passed(1), Reads(3), Returns),
        ("previous_cell_ub", "previous_cell", passed(1), Undefined, Refused),
        ("cell_from_raw_ub", "cell_from_raw", passed(0), Undefined, Refused),
        ("read_next_and_loop_ub", "read_next_and_loop", stored(2), Undefined, Endless),
        ("read_second_and_loop", "read_second_and_loop", stored(2), Waits, Loops),
        ("read_next_and_panic_ub", "read_next_and_panic", stored(2), Undefined, Refused),
        // This function never leaves the allocation.
        ("write_between_ub", "write_between", ends, Undefined, Refused),
        ("write_between_apart", "write_between", with(&[2, 4], None), Reads(1), Returns),
        ("write_inside", "write_inside", pair(2), Reads(2), Returns),
        // The machine does not give a pointer to freed memory another tag. So
        // these run as if nothing watched them.
        ("read_nothing", "read_nothing", freed(4), Reads(0), Returns),
        ("write_nothing", "write_nothing", freed(4), Reads(0), Returns),
        ("read_unit", "read_unit", freed(4), Reads(0), Returns),
        ("write_unit", "write_unit", freed(4), Reads(0), Returns),
        ("read_stored_nothing", "read_stored_nothing", freed(8), Reads(0), Returns),
        ("call_read_nothing", "call_read_nothing", freed(4), Reads(0), Returns),
        ("call_write_nothing", "call_write_nothing", freed(4), Reads(0), Returns),
        ("copy_nothing", "copy_nothing", freed(4), Reads(0), Returns),
        // Safe code can have another reference to a place that it shares, which
        // any write there ends, also one that does not change the value.
        ("write_behind_ub", "write_behind", with(&[3], None), Undefined, Refused),
        ("write_back_ub", "write_back", with(&[3], None), Undefined, Refused),
        ("write_shared_ub", "write_shared", with(&[3], None), Undefined, Refused),
        ("write_same_ub", "write_same", with(&[3], None), Undefined, Refused),
        ("write_restored_ub", "write_restored", with(&[3], None), Undefined, Refused),
        ("write_replaced_ub", "write_replaced", with(&[3], None), Undefined, Refused),
        ("write_own_ub", "write_own", stored(1), Undefined, Refused),
        ("write_last_ub", "write_last", slice, Undefined, Refused),
        ("write_nonzero_ub", "write_nonzero", behind(word()), Undefined, Refused),
        ("write_payload_ub", "write_payload", behind(payload()), Undefined, Refused),
        ("write_code_ub", "write_code", behind(code), Undefined, Refused),
        ("write_behind_and_loop_ub", "write_behind_and_loop", with(&[3], None), Undefined, Endless),
        (
            "write_behind_and_panic_ub",
            "write_behind_and_panic",
            with(&[3], None),
            Undefined,
            Refused,
        ),
        ("write_slot_ub", "write_slot", taken(7), Undefined, Refused),
        ("write_slot_apart", "write_slot", taken(4), Reads(6), Returns),
        // The caller wrote through its reference before.
        ("read_slot_ub", "read_slot", taken(7), Undefined, Refused),
        ("write_slot_and_loop_ub", "write_slot_and_loop", taken(7), Undefined, Endless),
        ("write_slot_and_panic_ub", "write_slot_and_panic", taken(7), Undefined, Refused),
        ("write_taken", "write_taken", taken(7), Reads(5), Returns),
        ("write_option_ub", "write_option", with(&[3], None), Undefined, Refused),
        ("write_optional_ub", "write_optional", optional, Undefined, Refused),
        ("write_window_ub", "write_window", with(&[9], None), Undefined, Refused),
        ("write_field_nonzero_ub", "write_field_nonzero", behind(word()), Undefined, Refused),
        ("write_field_payload_ub", "write_field_payload", behind(payload()), Undefined, Refused),
        ("write_deep_nonzero_ub", "write_deep_nonzero", deep(word()), Undefined, Stops),
        ("write_deep_payload_ub", "write_deep_payload", deep(payload()), Undefined, Stops),
        // A run can also start from a caller whose reference leads to the place
        // that it is stored in. The write is undefined behavior there.
        // `write_code` has no such caller, because no aligned pointer has the
        // value of a `Code`.
        (
            "write_behind_self",
            "write_behind",
            on(&[3], None, vec![allocation(3, 3, &[0; 8], Some(3))]),
            NotSafe,
            Faults,
        ),
        ("set_through", "set_through", with(&[3], None), Reads(5), Returns),
        (
            "set_through_self",
            "set_through",
            on(&[3], None, vec![allocation(3, 3, &[0; 8], Some(3))]),
            NotSafe,
            Faults,
        ),
        // It can also start with a `Cell` that has no valid value, or is in
        // read-only memory. A constant can have the type of an `Option` of one.
        ("set_flag", "set_flag", with(&[2], None), Reads(3), Returns),
        ("set_flag_invalid", "set_flag", with(&[14], None), NotSafe, Faults),
        ("set_flag_constant", "set_flag", constant(&[1]), NotSafe, Faults),
        ("set_last_flag", "set_last_flag", flags_of(&[1, 0]), Reads(1), Returns),
        ("set_last_flag_invalid", "set_last_flag", flags_of(&[1, 7]), NotSafe, Faults),
        ("has_flag", "has_flag", constant(&[0, 0]), Reads(0), Returns),
        ("read_behind", "read_behind", with(&[3, 4], None), Reads(2), Returns),
        ("write_through", "write_through", with(&[3], None), Reads(2), Returns),
        ("write_reads", "write_reads", with(&[9], None), Reads(2), Returns),
        ("make_fn_ub", "make_fn", with(&[11], None), Undefined, Refused),
        ("store_fn_ub", "store_fn", with(&[12, 11], None), Undefined, Refused),
        ("copy_fn", "copy_fn", with(&[12, 13], None), Reads(6), Returns),
        ("pick_fn", "pick_fn", with(&[12], None), Reads(5), Returns),
        ("retype_fn_ub", "retype_fn", with(&[12], None), Undefined, Refused),
        ("store_other_fn_ub", "store_other_fn", with(&[12, 13], None), Undefined, Refused),
        ("store_own_fn", "store_own_fn", with(&[12], None), Reads(7), Returns),
        ("store_const_fn", "store_const_fn", with(&[12], None), Reads(7), Returns),
        ("store_unsafe_fn", "store_unsafe_fn", with(&[12, 13], None), Reads(6), Returns),
        // The first byte of a character with two bytes, alone.
        ("store_in_str", "store_in_str", text(2, Some(0x41)), Reads(0x41), Returns),
        ("store_in_str_ub", "store_in_str", text(2, Some(0xC3)), Undefined, Refused),
        ("as_text", "as_text", text(2, None), Reads(1), Returns),
        ("as_text_ub", "as_text", text(14, None), Undefined, Refused),
        // A safe caller has other references to the buffer meanwhile, which a
        // write ends, also if a later one restores the byte.
        ("write_beside_lent", "write_beside_lent", within, Impossible, Returns),
        ("write_as_ptr_ub", "write_as_ptr", vector(), Undefined, Faults),
        ("read_lent", "read_lent", one(None), Reads(2), Returns),
        ("write_lent_ub", "write_lent", one(None), Undefined, Refused),
        ("write_lent_back_ub", "write_lent_back", one(None), Undefined, Refused),
        ("write_lent_and_panic_ub", "write_lent_and_panic", one(None), Undefined, Refused),
        ("write_held_and_panic_ub", "write_held_and_panic", held, Undefined, Refused),
        ("write_held_and_loop_ub", "write_held_and_loop", maybe, Undefined, Endless),
        ("count_mut", "count_mut", one(None), Reads(3), Returns),
        ("len_mut_ub", "len_mut", one(None), Undefined, Refused),
        ("data_mut", "data_mut", one(None), Reads(3), Returns),
        ("lengthen_ub", "lengthen", one(None), Undefined, Refused),
        ("share_buffer_ub", "share_buffer", two(), Undefined, Refused),
        ("swap_buffers", "swap_buffers", two(), Reads(5), Returns),
        ("store_element", "store_element", flags(1), Reads(1), Returns),
        ("store_element_ub", "store_element", flags(2), Undefined, Refused),
        ("write_past_ub", "write_past", vector(), Undefined, Faults),
        ("element_ub", "element", vector(), Undefined, Refused),
        ("element_mut", "element_mut", vector(), Reads(2), Returns),
        ("element_beside_ub", "element_beside", beside.clone(), Undefined, Refused),
        ("element_mut_beside", "element_mut_beside", beside.clone(), Reads(2), Returns),
        ("put_back_ub", "put_back", one(None), Undefined, Refused),
        ("put_back_beside_ub", "put_back_beside", and_other(one(None)), Undefined, Refused),
        ("enlarge_ub", "enlarge", unowned.clone(), Undefined, Refused),
        ("count_beside_empty", "count_beside_empty", unowned.clone(), Reads(1), Returns),
        // A reference may have the pointer, because it leads to no bytes.
        ("store_empty", "store_empty", unowned, Reads(0), Returns),
        // The caller of this function can go on, but the claims about
        // `count_mut` leave out the `Vec` that it got.
        ("leak_buffer", "leak_buffer", one(None), Reads(0), Returns),
        ("count_mut_leaked", "count_mut", without_buffer(one(None)), LeftOut(2), Refused),
        ("write_empty", "write_empty", beside, Reads(1), Returns),
        // The pointer of `Vec::new()` is no address of anything.
        ("write_empty_new", "write_empty", empty(1, None, 3), Reads(1), Returns),
        ("write_empty_ub", "write_empty", empty(0, Some(2), 3), Undefined, Refused),
        ("write_empty_shared_ub", "write_empty_shared", empty(0, Some(2), 3), Undefined, Faults),
        ("read_empty_ub", "read_empty", empty(0, Some(2), 3), Undefined, Refused),
        // It does not use the pointer.
        ("write_other", "write_other", empty(0, Some(2), 3), Reads(2), Returns),
        // What this function does is fine for the first caller. The claims
        // leave that one out, but not the one with the same address and without
        // provenance, for which the function has undefined behavior.
        ("use_empty", "use_empty", alone(1, Some(2)), LeftOut(5), Refused),
        ("use_empty_twin_ub", "use_empty", alone((2 << 32) + 1, None), Undefined, Faults),
        // The claims about these functions cover only a caller whose pointer
        // has no provenance (`emptyVecsPlainTb`). It is the address of a byte
        // of allocation 2.
        ("write_passed", "write_passed", passed_empty, Reads(2), Returns),
        (
            "write_empty_beside_ub",
            "write_empty_beside",
            empty((2 << 32) + 1, None, 2),
            Undefined,
            Faults,
        ),
        ("write_empty_beside_new", "write_empty_beside", empty(1, None, 2), Reads(1), Returns),
        // The `Vec` can also be in a slice, or in an `Option`.
        ("has_address", "has_address", addressed, Reads(1), Returns),
        ("pair_mut", "pair_mut", slab(none, 0, None, 0), Reads(6), Returns),
        ("pair_mut_mapped", "pair_mut", slab(2, 0, Some(5), 2), Reads(7), Returns),
        ("pair_mut_empty", "pair_mut", slab(0, 8, None, 0), Reads(1), Aborts),
        ("pop_and_write", "pop_and_write", stack(range), Reads(7), Returns),
        (
            "take_and_write",
            "take_and_write",
            stack(allocation(5, 0, &[5], None)),
            Reads(7),
            Returns,
        ),
        ("write_and_sum", "write_and_sum", summed, Reads(9), Returns),
        ("set_element", "set_element", of_cells, Reads(7), Stops),
        // The model does not track which vectors have cells, so it refuses
        // `count_up` too, which is sound.
        ("view_first_ub", "view_first", one(None), Undefined, Refused),
        ("count_up", "count_up", one(None), Reads(2), Refused),
        ("share_in_cells_ub", "share_in_cells", two(), Undefined, Refused),
        ("count_up_text", "count_up_text", one(None), Reads(2), Stops),
        ("count_up_box", "count_up_box", boxed, Reads(2), Stops),
    ];

    let source = work_dir.join("run_end_tb.rs");
    fs::write(&source, RUN_END_DEFS).expect("write captured source");
    let mut selected: Vec<_> = probes.iter().map(|probe| probe.1).collect();
    selected.sort_unstable();
    selected.dedup();
    let compiled = env.capture_and_compile_v3_tb(&work_dir, "run_end_tb", &source, &selected);

    let mut lean = format!("{BATCH_TB_LEAN_PREAMBLE}{RUN_END_LEAN}\n");
    for (id, function, query, caller, end) in &probes {
        let run = format!("prog_{function} {}", render_lean_query_literal(&reached(query)));
        let check = match end {
            Returns => format!("returnsTb (endTb {run})"),
            Aborts => format!("abortsTb (endTb {run})"),
            Refused => format!("refusedAtEndTb {run}"),
            Endless => format!("endlessTb false {run}"),
            Loops => format!("endlessTb true {run}"),
            Stops => format!("(stopsTb (endTb {run}) && !refusedAtEndTb {run})"),
            Faults => format!("isUbTb (endTb {run})"),
        };
        lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
        if let LeftOut(_) = caller {
            let theorem = format!("theorem left_out_{id} : leftOutTb {run} = true");
            lean.push_str(&format!("{theorem} := by decide +kernel\n"));
            continue;
        }
        let starts = "by unfold ValidEntryArgsTb ValidEntryArgsTbWith; decide +kernel";
        if let NotSafe = caller {
            lean.push_str(&format!(
                "theorem not_safe_{id} : notSafeTb {run} = true := by decide +kernel\n\
                 theorem starts_{id} : startsTb {run} := ⟨_, rfl, {starts}⟩\n"
            ));
            continue;
        }
        // The claims cover every other caller here. So the ones about a
        // function are false if the run for one of its callers does not return.
        lean.push_str(&format!(
            "theorem entry_{id} : coveredTb {run} :=\n\
             \x20 covered _ rfl ({starts})\n\
             \x20   (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
        ));
    }
    env.check_lean_file(&work_dir, &compiled.lean_path, "RunEndTb.lean", &lean);

    let miri_source = work_dir.join("run_end_tb_miri.rs");
    fs::write(&miri_source, format!("{RUN_END_DEFS}\n{MIRI_WRAPPERS}")).expect("write Miri source");
    let value = |bits: u8| MirValue::Int { int_kind: IntKind::U8, bits: bits.into() };
    let cases: Vec<_> = probes
        .iter()
        .filter_map(|(id, _, _, caller, _)| {
            let (expected, result) = match caller {
                Reads(byte) | LeftOut(byte) => (Expectation::Pass, Some(value(*byte))),
                Undefined => (Expectation::Ub, None),
                Impossible | NotSafe | Waits => return None,
            };
            Some(mk_miri_case(id, &miri_source, &format!("miri_{id}"), expected, result))
        })
        .collect();
    let outcomes = env.miri_session.run_cases(&cases).expect("run Miri");
    for (id, _, _, caller, _) in &probes {
        let miri = || observed_to_leg(&outcomes[*id]);
        match caller {
            Reads(byte) | LeftOut(byte) => {
                assert_eq!(miri(), LegOutcome::Ok(canonical_mir_value(&value(*byte))), "{id}");
            }
            Undefined => assert!(matches!(miri(), LegOutcome::Ub(_)), "{id}: {:?}", miri()),
            Impossible | NotSafe | Waits => {}
        }
    }
}
