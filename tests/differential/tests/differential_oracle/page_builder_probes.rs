// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Exercise page ownership, both fallible allocations, and the exact
//! iterator chains in the builders. Scalar results must also leave no
//! live owned buffer, even on early return or partial consumption.

#![forbid(unsafe_code)]

use super::{
    page_index_probes::{PageCase, check_cases, check_indices},
    prov_scalar_and_ptr_splice_probes::LiveV2Env,
};

const BUILDERS: &str = r#"
use std::borrow::Cow;
use std::marker::PhantomData;

struct Lifetime<'a>(PhantomData<&'a ()>);

impl Drop for Lifetime<'_> {
    fn drop(&mut self) {}
}

pub struct Page<'a> {
    data: Vec<u8>,
    _guard: Lifetime<'a>,
}

fn allocate<'a>(len: usize, fail: usize) -> Result<Page<'a>, usize> {
    if fail == len {
        return Err(len);
    }
    let mut data = Vec::with_capacity(len + 1);
    data.resize(len + 1, 39);
    Ok(Page { data, _guard: Lifetime(PhantomData) })
}

fn split<'a>(fail: usize) -> Result<Page<'a>, usize> {
    let mut first = allocate(1, fail)?;
    let bytes: &mut [u8] = &mut first.data;
    bytes[0] = 21;
    let mut second = allocate(2, fail)?;
    let right: &mut [u8] = &mut second.data;
    right[1] = first.data[0];
    Ok(second)
}

pub fn pages(fail: usize) -> usize {
    match split(fail) {
        Ok(p) => p.data.len() * 100 + p.data[1] as usize + p.data[2] as usize,
        Err(e) => e,
    }
}

// A single key on each side of the separator makes the two byte
// counts visible. Check the longer prefix sum in keys below.
pub fn split_keys<'a>(
    left_key: &'a [u8],
    key: Cow<'a, [u8]>,
    right_key: &'a [u8],
    total: usize,
    fail: usize,
) -> Result<(Page<'a>, Cow<'a, [u8]>, Page<'a>), usize> {
    let first_len = left_key.len();
    let separator = key.clone();
    let second_len = total - first_len - separator.len();

    let mut first = allocate(first_len, fail)?;
    let left: &mut [u8] = &mut first.data;
    left[..first_len].copy_from_slice(left_key);
    let mut second = allocate(second_len, fail)?;
    let right: &mut [u8] = &mut second.data;
    right[..second_len].copy_from_slice(right_key);
    Ok((first, separator, second))
}

pub fn observe_split(pages: Result<(Page<'_>, Cow<'_, [u8]>, Page<'_>), usize>) -> usize {
    match pages {
        Ok((left, Cow::Owned(key), right)) => {
            assert!(left.data == [1, 39]);
            assert!(key == [3, 4]);
            assert!(right.data == [5, 6, 7, 39]);
            0
        }
        Ok(_) => panic!(),
        Err(n) => n,
    }
}

pub fn split_pair(mid: usize) -> usize {
    let input = [2u8, 3, 5, 7];
    let (left, right) = input.split_at(mid);
    left[left.len() - 1] as usize * 10 + right[0] as usize
}

pub fn clone_key(len: usize, owned: usize) -> usize {
    let input = [2u8, 3, 5, 7];
    let bytes: &[u8] = &input;
    let key: Cow<'_, [u8]> = if owned == 0 {
        Cow::Borrowed(&bytes[..len])
    } else {
        let mut data = Vec::with_capacity(len + 1);
        data.resize(len, 13);
        Cow::Owned(data)
    };
    let saved = key.clone();
    drop(key);
    let s: &[u8] = saved.as_ref();
    let last = if len == 0 { 0 } else { s[len - 1] as usize };
    match saved {
        Cow::Owned(_) => 1000 + last + saved.len(),
        Cow::Borrowed(_) => 100 + last + saved.len(),
    }
}
"#;

const INPUTS: &str = r#"
use std::borrow::Cow;

pub fn pairs(input: Vec<(&[u8], &[u8])>, stop: usize) -> usize {
    let mut result = 0;
    for (k, v) in input {
        result = result * 100 + 10 * k[0] as usize + v[0] as usize;
        if result >= stop {
            break;
        }
    }
    result
}

pub fn keys(input: Vec<Cow<'_, [u8]>>, n: usize) -> usize {
    input.iter().take(n).map(|k| k.len() + 1).sum()
}

pub fn mapper(input: Vec<Cow<'_, [u8]>>, n: usize) -> usize {
    input.iter().take(n).map(|k| {
        assert!(k.len() == 1);
        k.len()
    }).sum()
}

pub fn overflow(input: Vec<Cow<'_, [u8]>>, n: usize) -> usize {
    input.iter().take(n).map(|k| if k.len() == 1 { usize::MAX } else { k.len() }).sum()
}
"#;

const VECTOR_QUERY: &str = r#"
-- Build the same pairs and keys as the Rust wrappers. Encode with the
-- captured element type to retain the compiler's Cow niche and offsets.
private noncomputable def vectorQuery (p : Program) (pairs : Bool) (n : Nat) : Query :=
  let body := Trusted.MirSemantics.getElem? p.bodies p.entryDefId
  let ty := Trusted.MirSemantics.getElem? ((body.map Body.locals).getD []) 1
  let elem := match ty with | some (.vec e) => e | _ => MirTy.unsupported
  let ptr (id : Nat) (off : UInt64) : PtrVal := ⟨some id, off, .isize⟩
  let byte (id : Nat) := Val.slicePtr (ptr id 0) 1
  let elems : List Val :=
    if pairs then [.tuple [byte 2, byte 3], .tuple [byte 4, byte 5]]
    else [.adtVal 0 (.tuple [byte 2]), .adtVal 1 (.tuple [.vec (ptr 3 0) 2 2])]
  let bytes := elems.flatMap fun v =>
    match encodeValV2 profileV2TargetEndian elem v with
    | .ok bs => bs
    | .error _ => []
  let items : Allocation :=
    { allocId := 1, alignLog2 := 3, mutability := .mut, bytes := bytes }
  -- Keep each field on a distinct allocation so swapping or copying
  -- either tag changes the execution of the next dereference.
  let input (id : Nat) (b : UInt8) : Allocation :=
    { allocId := id, alignLog2 := 0, mutability := .shared, bytes := [.init b none] }
  let owned : Allocation :=
    { allocId := 3, alignLog2 := 0, mutability := .mut, bytes := [.init 3 none, .init 4 none] }
  let mem := if pairs then [items, input 2 1, input 3 2, input 4 3, input 5 4]
    else [items, input 2 1, owned]
  { args := [.vec (ptr 1 0) 2 2, usizeScalarVal n], callerMem := ⟨mem⟩ }
"#;

const SPLIT_QUERY: &str = r#"
private noncomputable def splitQuery (n : Nat) : Query :=
  let ptr (id : Nat) : PtrVal := ⟨some id, 0, .isize⟩
  let input (id : Nat) (m : Mutability) (bytes : List UInt8) : Allocation :=
    { allocId := id, alignLog2 := 0, mutability := m
      bytes := bytes.map fun b => .init b none }
  { args := [.slicePtr (ptr 1) 1, .adtVal 1 (.tuple [.vec (ptr 2) 2 2]),
             .slicePtr (ptr 3) 3, usizeScalarVal 6, usizeScalarVal n]
    callerMem := ⟨[input 1 .shared [1], input 2 .mut [3, 4],
      input 3 .shared [5, 6, 7]]⟩ }

-- The query has three input allocations. Each returned Vec owns
-- a fresh buffer at offset zero. Check every byte, including sentinels
-- after the copied key, and keep the cloned separator distinct.
private noncomputable def ownsBytes (allocs : List Allocation)
    (v : Val) (expected : List UInt8) : Bool :=
  match v with
  | .vec ⟨some id, off, _⟩ cap len =>
    match findAllocation id allocs with
    | some a =>
      let actual := (a.bytes.take len.toNat).map fun b =>
        match b with | .init n none => some n | _ => none
      Nat.blt 3 id && off == 0 && a.live && Mutability.beq a.mutability .mut &&
        Nat.beq len.toNat expected.length && Nat.ble len.toNat cap.toNat &&
        Nat.ble cap.toNat a.bytes.length && actual == expected.map some
    | _ => false
  | _ => false

private noncomputable def observe_split (expected : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned out)) =>
    let allocs := out.callerMem.allocations
    let live := allocs.filter fun a => a.live && Mutability.beq a.mutability .mut
    match out.ret with
    | .adtVal 0 (.tuple [.tuple [.tuple [left, _],
        .adtVal 1 (.tuple [key]), .tuple [right, _]]]) =>
      Nat.beq expected 0 && Nat.beq live.length 3 &&
        ownsBytes live left [1, 39] && ownsBytes live key [3, 4] &&
        ownsBytes live right [5, 6, 7, 39]
    | .adtVal 1 (.tuple [.scalar e]) =>
      Nat.blt 0 expected && Nat.beq e.bits.toNat expected && live.isEmpty
    | _ => false
  | _ => false
"#;

#[test]
fn tree_borrows_page_split_match_miri_live() {
    let env = LiveV2Env::prepare();
    let checks = [("split_returns_both", 0), ("split_first_error", 1), ("split_second_error", 3)]
        .map(|(id, fail)| PageCase {
            id,
            f: "split_keys",
            params: format!("&[1], Cow::Owned(vec![3, 4]), &[5, 6, 7], 6, {fail}"),
            query: format!("(splitQuery {fail})"),
            observer: Some("observe_split"),
            result: Some(fail),
        });
    check_cases(&env, BUILDERS, &["split_keys"], SPLIT_QUERY, &checks, true);
}

#[test]
fn tree_borrows_page_builders_match_miri_live() {
    let env = LiveV2Env::prepare();
    check_indices(
        &env,
        BUILDERS,
        &["pages", "clone_key", "split_pair"],
        &[
            ("both_pages", "pages", &[0], Some(360)),
            ("first_fails", "pages", &[1], Some(1)),
            ("second_fails", "pages", &[2], Some(2)),
            ("split_pair", "split_pair", &[2], Some(35)),
            ("split_pair_bounds", "split_pair", &[5], None),
            ("borrowed_clone", "clone_key", &[2, 0], Some(105)),
            ("owned_clone", "clone_key", &[3, 1], Some(1016)),
            ("empty_clone", "clone_key", &[0, 1], Some(1000)),
            ("borrow_bounds", "clone_key", &[5, 0], None),
        ],
    );

    let vectors = [
        ("first_pair", "pairs", 1, Some(12)),
        ("both_pairs", "pairs", 999, Some(1234)),
        ("take_zero", "keys", 0, Some(0)),
        ("take_one", "keys", 1, Some(2)),
        ("take_all", "keys", 2, Some(5)),
        ("past_end", "keys", 4, Some(5)),
        ("skip_mapper_panic", "mapper", 1, Some(1)),
        ("mapper_panics", "mapper", 2, None),
        ("last_word", "overflow", 1, Some(usize::MAX as u128)),
        ("sum_overflow", "overflow", 2, None),
    ];
    let checks: Vec<_> = vectors
        .into_iter()
        .map(|(id, f, n, result)| {
            let pairs = f == "pairs";
            let input = if pairs {
                "vec![(&[1u8][..], &[2u8][..]), (&[3u8][..], &[4u8][..])]"
            } else {
                "vec![Cow::Borrowed(&[1u8][..]), Cow::Owned(vec![3, 4])]"
            };
            PageCase {
                id,
                f,
                observer: None,
                result,
                params: format!("{input}, {n}"),
                query: format!("(vectorQuery prog_{f} {pairs} {n})"),
            }
        })
        .collect();
    check_cases(
        &env,
        INPUTS,
        &["pairs", "keys", "mapper", "overflow"],
        VECTOR_QUERY,
        &checks,
        true,
    );

    // MAX + 2 wraps to one with checks disabled. Use the same two
    // allocations and the same mapper as the checked overflow case.
    check_cases(
        &env,
        INPUTS,
        &["overflow"],
        VECTOR_QUERY,
        &[PageCase {
            id: "sum_wrap",
            f: "overflow",
            params: "vec![Cow::Borrowed(&[1u8][..]), Cow::Owned(vec![3, 4])], 2".into(),
            query: "(vectorQuery prog_overflow false 2)".into(),
            observer: None,
            result: Some(1),
        }],
        false,
    );
}
