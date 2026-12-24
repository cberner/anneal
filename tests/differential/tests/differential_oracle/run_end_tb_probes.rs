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
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanQuery, LeanVal, LegOutcome,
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
    num::NonZeroUsize,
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

pub fn write_next(x: &Window<'_>) {
    let reads = x.reads.as_ptr();
    unsafe { *reads += 1 };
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

// Functions that get a vector. A raw pointer to `count` reaches its three
// words, which are the capacity, the pointer to the buffer, and the length.

#[repr(C)]
pub struct Buffer {
    count: usize,
    data: Vec<u8>,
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

// Vectors with cells. Capture refuses them in a function with raw pointers, so
// the pointers are in a function that does not see the vector.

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
pub fn miri_write_next() -> u8 {
    let mut byte = black_box(1);
    let window = Window { byte: &mut byte, reads: Cell::new(0) };
    let (byte, reads) = (&*window.byte, &window.reads);
    write_next(&window);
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
"#;

const RUN_END_LEAN: &str = "
private def returnsTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned _)) => true
  | _ => false

private noncomputable def lastStateTb : Nat → Program → StateTb → Option StateTb
  | 0, _, _ => none
  | n + 1, p, s =>
    match evalStepTbWith p { bodyMeta := [] } 0 s with
    | .step s' => lastStateTb n p s'
    | _ => some s

/-- Whether the run starts and then has undefined behavior. -/
private noncomputable def undefinedTb (p : Program) (q : Query) : Bool :=
  match initStateTbWith p { bodyMeta := [] } q with
  | .error _ => false
  | .ok _ => isUbTb (runCaseTb p q)

/-- Whether the entry domain has `q`. -/
private noncomputable def validEntryTb (p : Program) (q : Query) : Prop :=
  ∃ body, Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body ∧
    ValidEntryArgsTb body q

/-- Whether the run is refused at its end, where it would return if nothing were
asked of it there. -/
private noncomputable def refusedAtEndTb (p : Program) (q : Query) : Bool :=
  match initStateTbWith p { bodyMeta := [] } q with
  | .error _ => false
  | .ok s =>
    match lastStateTb 256 p s with
    | none => false
    | some s =>
      (match evalStepTbWith p { bodyMeta := [] } 0 s with
        | .fault .unsupported => true
        | _ => false) &&
        returnsTb (some (evalStepTbWith p { bodyMeta := [] } 0
          { s with run := { s.run with mayBreakRefs := false } }))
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
}

/// What the Lean machine says about the function.
#[derive(Clone, Copy, PartialEq)]
enum End {
    Returns,
    /// It refuses the end of the run.
    Refused,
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

/// The allocation that the reference `arg`, or the one in its `Some`, points
/// to.
fn target(arg: &LeanVal) -> Option<u64> {
    match arg {
        LeanVal::Ptr(ptr) | LeanVal::SlicePtr { ptr, .. } => ptr.alloc_id,
        LeanVal::OptionVal(arg) => target(arg.as_deref()?),
        _ => None,
    }
}

/// `query` with only the memory that its arguments lead to. The entry domain
/// has no caller with pointers in other memory (`callerBytesPlainTb`).
fn reached(query: &LeanQuery) -> LeanQuery {
    let mut ids: Vec<_> = query.args.iter().filter_map(target).collect();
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
    use Caller::{Impossible, Reads, Undefined};
    use End::{Faults, Refused, Returns};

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
    let mut pair = behind(allocation(4, 0, &[1, 1], None));
    pair.caller_mem[0].bytes.extend(le_bytes_with_prov(&[2, 0, 0, 0, 0, 0, 0, 0], None));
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
    let flags = |byte| buffers(&[(2, 8)], Some(byte));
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
        // Safe code can have another reference to a place that it shares, which
        // any write there ends, also one that does not change the value.
        ("write_behind_ub", "write_behind", with(&[3], None), Undefined, Refused),
        ("write_back_ub", "write_back", with(&[3], None), Undefined, Refused),
        ("write_shared_ub", "write_shared", with(&[3], None), Undefined, Refused),
        ("write_last_ub", "write_last", pair, Undefined, Refused),
        ("write_nonzero_ub", "write_nonzero", behind(word()), Undefined, Refused),
        ("write_payload_ub", "write_payload", behind(payload()), Undefined, Refused),
        ("write_code_ub", "write_code", behind(code), Undefined, Refused),
        ("write_option_ub", "write_option", with(&[3], None), Undefined, Refused),
        ("write_optional_ub", "write_optional", optional, Undefined, Refused),
        ("write_window_ub", "write_window", with(&[9], None), Undefined, Refused),
        ("write_field_nonzero_ub", "write_field_nonzero", behind(word()), Undefined, Refused),
        ("write_field_payload_ub", "write_field_payload", behind(payload()), Undefined, Refused),
        // The machine has undefined behavior where it loads a reference like
        // `&Deep` from memory, which is more than Rust has.
        ("write_deep_nonzero_ub", "write_deep_nonzero", deep(word()), Undefined, Faults),
        ("write_deep_payload_ub", "write_deep_payload", deep(payload()), Undefined, Faults),
        // The entry domain also has a caller whose reference leads to the place
        // that it is stored in. No safe code can build it (#149), and the write
        // is undefined behavior there. `write_code` has no such caller, because
        // no aligned pointer has the value of a `Code`.
        (
            "write_behind_self",
            "write_behind",
            on(&[3], None, vec![allocation(3, 3, &[0; 8], Some(3))]),
            Impossible,
            Faults,
        ),
        ("read_behind", "read_behind", with(&[3, 4], None), Reads(2), Returns),
        ("write_through", "write_through", with(&[3], None), Reads(2), Returns),
        ("write_next", "write_next", with(&[9], None), Reads(2), Returns),
        ("make_fn_ub", "make_fn", with(&[11], None), Undefined, Refused),
        ("store_fn_ub", "store_fn", with(&[12, 11], None), Undefined, Refused),
        ("copy_fn", "copy_fn", with(&[12, 13], None), Reads(6), Returns),
        ("pick_fn", "pick_fn", with(&[12], None), Reads(5), Returns),
        // The first byte of a character with two bytes, alone.
        ("store_in_str", "store_in_str", text(2, Some(0x41)), Reads(0x41), Returns),
        ("store_in_str_ub", "store_in_str", text(2, Some(0xC3)), Undefined, Refused),
        ("as_text", "as_text", text(2, None), Reads(1), Returns),
        ("as_text_ub", "as_text", text(14, None), Undefined, Refused),
        // A safe caller has other references to the buffer meanwhile, which a
        // write ends, also if a later one restores the byte.
        ("read_lent", "read_lent", one(None), Reads(2), Returns),
        ("write_lent_ub", "write_lent", one(None), Undefined, Refused),
        ("write_lent_back_ub", "write_lent_back", one(None), Undefined, Refused),
        ("count_mut", "count_mut", one(None), Reads(3), Returns),
        ("len_mut_ub", "len_mut", one(None), Undefined, Refused),
        ("data_mut", "data_mut", one(None), Reads(3), Returns),
        ("lengthen_ub", "lengthen", one(None), Undefined, Refused),
        ("share_buffer_ub", "share_buffer", two(), Undefined, Refused),
        ("swap_buffers", "swap_buffers", two(), Reads(5), Returns),
        ("store_element", "store_element", flags(1), Reads(1), Returns),
        ("store_element_ub", "store_element", flags(2), Undefined, Refused),
        // The model does not track which vectors have cells, so it refuses
        // `count_up` too, which is sound.
        ("view_first_ub", "view_first", one(None), Undefined, Refused),
        ("count_up", "count_up", one(None), Reads(2), Refused),
        ("share_in_cells_ub", "share_in_cells", two(), Undefined, Refused),
    ];

    let source = work_dir.join("run_end_tb.rs");
    fs::write(&source, RUN_END_DEFS).expect("write captured source");
    let mut selected: Vec<_> = probes.iter().map(|probe| probe.1).collect();
    selected.dedup();
    let compiled = env.capture_and_compile_v3_tb(&work_dir, "run_end_tb", &source, &selected);

    let mut lean = format!("{BATCH_TB_LEAN_PREAMBLE}{RUN_END_LEAN}\n");
    for (id, function, query, _, end) in &probes {
        let run = format!("prog_{function} {}", render_lean_query_literal(&reached(query)));
        let check = match end {
            Returns => format!("returnsTb (runCaseTb {run})"),
            Refused => format!("refusedAtEndTb {run}"),
            Faults => format!("undefinedTb {run}"),
        };
        lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
        // The entry domain has every caller. So a claim about all callers of a
        // function is false if the run for one of them does not return.
        lean.push_str(&format!(
            "theorem entry_{id} : validEntryTb {run} :=\n\
             \x20 ⟨_, rfl, by unfold ValidEntryArgsTb ValidEntryArgsTbWith; decide +kernel⟩\n"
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
                Impossible => return None,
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
            Impossible => {}
        }
    }
}
