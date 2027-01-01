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
    num::{NonZeroI8, NonZeroU8},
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

fn same(x: &u8) -> &u8 {
    x
}

pub fn store_by_fn(p: &mut &u8, x: u8) {
    let make = unsafe { transmute::<fn(&u8) -> &u8, fn(&u8) -> &'static u8>(same) };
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

// A function that writes through a `&mut` that is behind a shared reference.

pub fn write_behind(x: &&mut u8) {
    let x = &raw const *x as *const *mut u8;
    unsafe { **x = 2 };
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

// Text, which the caller expects to be UTF-8.

pub fn store_in_str(s: &mut str, byte: u8) {
    let p = &raw mut *s as *mut u8;
    unsafe { *p = byte };
}

pub fn as_text(bytes: &[u8]) -> &str {
    let p = &raw const *bytes as *const str;
    unsafe { &*p }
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
"#;

/// Watches every run, as the claims about a program with unsafe code do. The
/// functions without any have the same runs either way.
const RUN_END_LEAN: &str = "
attribute [local instance] watchedRuns

private def returnsTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned _)) => true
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

/-- Whether the claims about the first body of `p` cover `q`. -/
private noncomputable def coveredTb (p : Program) (q : Query) : Prop :=
  ∃ body, Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body ∧
    ClaimEntryTb body q

private theorem covered {p : Program} {q : Query} (body : Body)
    (hbody : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hvalid : ValidEntryArgsTb body q)
    (hplain : asksPlainBytesTb body = false ∨
      callerBytesPlainTb q.callerMem = true) : coveredTb p q := by
  refine ⟨body, hbody, ?_⟩
  unfold ClaimEntryTb
  cases h : asksPlainBytesTb body with
  | false => exact hvalid
  | true => exact ⟨hvalid, hplain.resolve_left (by rw [h]; decide)⟩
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
    /// It waits forever, because the function never returns. Miri cannot run
    /// this one.
    Waits,
}

/// What the Lean machine says about the function.
#[derive(Clone, Copy, PartialEq)]
enum End {
    Returns,
    /// It refuses the end of the run.
    Refused,
    /// The run never ends, and the claims refuse it.
    Endless,
    /// The run never ends, and the claims do not refuse it.
    Loops,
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

#[test]
fn run_end_tb_differential_probes_pass_live() {
    use Caller::{Impossible, Reads, Undefined, Waits};
    use End::{Endless, Faults, Loops, Refused, Returns};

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
            allocation(13, 3, &[1, 0, 0, 0, 0, 0, 0, 0], Some(0)),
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
    // The byte in allocation `alloc_id` as a slice or a `str`, and then `byte`.
    let text = |alloc_id, byte| {
        let mut query = with(&[], byte);
        query.args.insert(0, slice_arg(Some(alloc_id), 0, 1));
        query
    };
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
        // `set_level` may do its work. The entry domain also has a caller whose
        // `verbose` is the byte `level`. No safe code can build it, so the end
        // asks nothing of its run.
        ("set_level", "set_level", with(&[6], Some(2)), Reads(3), Returns),
        ("set_level_raw", "set_level_raw", with(&[6], Some(2)), Reads(3), Returns),
        (
            "set_level_raw_self",
            "set_level_raw",
            on(&[6], Some(2), vec![config(6, 8)]),
            Impossible,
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
        // The machine does not notice this write (#148). But the entry domain
        // has a caller whose `*x` leads to the place behind `x`, where the
        // write is undefined behavior. No safe code can build it (#149), but
        // while it is there, a claim about all callers of `write_behind` is
        // false.
        ("write_behind_ub", "write_behind", with(&[3], None), Undefined, Returns),
        (
            "write_behind_self",
            "write_behind",
            on(&[3], None, vec![allocation(3, 3, &[0; 8], Some(3))]),
            Impossible,
            Faults,
        ),
        ("make_fn_ub", "make_fn", with(&[11], None), Undefined, Refused),
        ("store_fn_ub", "store_fn", with(&[12, 11], None), Undefined, Refused),
        ("copy_fn", "copy_fn", with(&[12, 13], None), Reads(6), Returns),
        ("pick_fn", "pick_fn", with(&[12], None), Reads(5), Returns),
        // The first byte of a character with two bytes, alone.
        ("store_in_str", "store_in_str", text(2, Some(0x41)), Reads(0x41), Returns),
        ("store_in_str_ub", "store_in_str", text(2, Some(0xC3)), Undefined, Refused),
        ("as_text", "as_text", text(2, None), Reads(1), Returns),
        ("as_text_ub", "as_text", text(14, None), Undefined, Refused),
    ];

    let source = work_dir.join("run_end_tb.rs");
    fs::write(&source, RUN_END_DEFS).expect("write captured source");
    let mut selected: Vec<_> = probes.iter().map(|probe| probe.1).collect();
    selected.sort_unstable();
    selected.dedup();
    let compiled = env.capture_and_compile_v3_tb(&work_dir, "run_end_tb", &source, &selected);

    let mut lean = format!("{BATCH_TB_LEAN_PREAMBLE}{RUN_END_LEAN}\n");
    for (id, function, query, _, end) in &probes {
        let run = format!("prog_{function} {}", render_lean_query_literal(&reached(query)));
        let check = match end {
            Returns => format!("returnsTb (endTb {run})"),
            Refused => format!("refusedAtEndTb {run}"),
            Endless => format!("endlessTb false {run}"),
            Loops => format!("endlessTb true {run}"),
            Faults => format!("isUbTb (endTb {run})"),
        };
        lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
        // The claims cover every caller here. So the ones about a function are
        // false if the run for one of its callers does not return.
        lean.push_str(&format!(
            "theorem entry_{id} : coveredTb {run} :=\n\
             \x20 covered _ rfl (by unfold ValidEntryArgsTb ValidEntryArgsTbWith; decide +kernel)\n\
             \x20   (by decide +kernel)\n"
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
                Reads(byte) => (Expectation::Pass, Some(value(*byte))),
                Undefined => (Expectation::Ub, None),
                Impossible | Waits => return None,
            };
            Some(mk_miri_case(id, &miri_source, &format!("miri_{id}"), expected, result))
        })
        .collect();
    let outcomes = env.miri_session.run_cases(&cases).expect("run Miri");
    for (id, _, _, caller, _) in &probes {
        let miri = || observed_to_leg(&outcomes[*id]);
        match caller {
            Reads(byte) => {
                assert_eq!(miri(), LegOutcome::Ok(canonical_mir_value(&value(*byte))), "{id}");
            }
            Undefined => assert!(matches!(miri(), LegOutcome::Ub(_)), "{id}: {:?}", miri()),
            Impossible | Waits => {}
        }
    }
}
