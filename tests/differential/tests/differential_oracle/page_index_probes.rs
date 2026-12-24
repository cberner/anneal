// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Execute page offset calculations through the captured Tree Borrows MIR.
//! Compare returned indices with Miri and require a real abort on panic.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{LeanIntWidth, LeanQuery, LegOutcome},
    verdict::{Expectation, ExpectedMiriOutcome, IntKind, MirValue, ObservedOutcome},
};

use super::{
    prov_scalar_and_ptr_splice_probes::{
        LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg, render_lean_query_literal,
        scalar_val,
    },
    slice_raw_parts_tb_probes::BATCH_TB_LEAN_PREAMBLE,
};

const INDEX_SRC: &str = r#"
pub fn offsets(start: usize, end: usize, present: usize) -> usize {
    let pair = if present == 0 { None } else { Some((start, end)) };
    let len = pair.map(|(a, b)| b - a).unwrap_or_default();
    let value = if present == 0 { None } else { Some(start) };
    let mut result = value.unwrap_or(7) + len;
    for i in start..end {
        result += i;
    }
    result
}

pub fn conditional(i: usize) -> usize {
    let v = if i == 0 { None } else { Some(i) };
    v.map(|_| -> usize { panic!() }).unwrap_or(42)
}

pub fn make_pair(i: usize) -> usize {
    let v = if i == 0 { None } else { Some(i) };
    let (a, b) = v.map(|n| (n, n + 1)).unwrap_or((8, 3));
    10 * a + b
}

pub fn pair_default() -> usize {
    let p: Option<(usize, usize)> = None;
    let (a, b) = p.unwrap_or_default();
    a + b
}

pub fn eager(i: usize) -> usize {
    Some(7usize).unwrap_or(i - 1)
}

fn read_offset(page: &[u8], i: usize) -> Option<usize> {
    use std::convert::TryInto;
    let bytes = page.get(i..i + 4)?;
    Some(u32::from_le_bytes(bytes.try_into().unwrap()) as usize)
}

pub fn lookup(i: usize) -> usize {
    let page = [9u8, 1, 2, 0, 0];
    let offset = read_offset(&page, i);
    if offset.is_some() {
        offset.unwrap()
    } else {
        assert!(offset.is_none());
        7
    }
}
"#;

const PLAN_SRC: &str = r#"
use std::ops::Range;

pub fn width(w: usize) -> usize {
    if [2usize, 4].windows(w).all(|pair| pair[0] == 2) { 1 } else { 0 }
}

fn validate(indices: &[usize]) -> usize {
    assert!(!indices.is_empty());
    assert!(indices.windows(2).all(|pair| pair[0] < pair[1]));
    let mut sum = *indices.last().unwrap();
    for &i in indices {
        sum += i;
    }
    sum
}

pub fn single(i: usize) -> usize {
    validate(&[i])
}

pub fn several(i: usize) -> usize {
    validate(&[1, i, 7])
}

pub fn short(i: usize) -> usize {
    if [1, i, 7].windows(2).all(|pair| {
        assert!(pair[1] != 7);
        pair[0] < pair[1]
    }) { 0 } else { 23 }
}

pub fn resume(i: usize) -> usize {
    let input = [1, i, 7];
    let mut pairs = input.windows(2);
    if pairs.all(|pair| pair[0] < pair[1]) {
        return 11;
    }
    // The first call consumes the failing pair. Repeating it would
    // panic for i == 0. Skipping the next pair would return 12.
    if pairs.all(|pair| {
        assert!(pair[0] != 1);
        pair[0] != 0
    }) { 12 } else { 13 }
}

pub fn span(lo: usize, hi: usize) -> usize {
    let r = lo..hi;
    let s = r.clone();
    s.len()
}

struct Plan<'a> {
    indices: &'a [usize],
    ranges: &'a [Range<usize>],
}

fn lengths(plan: &Plan<'_>) -> usize {
    let mut result = 0;
    for r in plan.ranges {
        let copy = r.clone();
        result += copy.len();
    }
    result + plan.ranges[plan.indices.len() - 1].len()
}

pub fn borrowed(i: usize) -> usize {
    lengths(&Plan { indices: &[1, i], ranges: &[2..5, i..9] })
}

pub fn collect(i: usize) -> usize {
    let indices = [1, i];
    let mut ranges = Vec::with_capacity(indices.len());
    let list: &[usize] = &indices;
    for &j in list {
        ranges.push(j..j + j);
    }
    lengths(&Plan { indices: &indices, ranges: &ranges })
}
"#;

#[test]
fn tree_borrows_page_indices_match_miri_live() {
    let env = LiveV2Env::prepare();
    check_indices(
        &env,
        INDEX_SRC,
        &["offsets", "conditional", "make_pair", "pair_default", "lookup", "eager"],
        &[
            ("several", "offsets", &[2, 5, 1], Some(14)),
            ("one", "offsets", &[2, 3, 1], Some(5)),
            ("empty", "offsets", &[4, 4, 1], Some(4)),
            ("reversed", "offsets", &[5, 2, 0], Some(7)),
            ("absent", "offsets", &[1, 3, 0], Some(10)),
            ("underflow", "offsets", &[5, 2, 1], None),
            ("skip_call", "conditional", &[0], Some(42)),
            ("run_call", "conditional", &[1], None),
            ("pair_some", "make_pair", &[5], Some(56)),
            ("pair_none", "make_pair", &[0], Some(83)),
            ("zeros", "pair_default", &[], Some(0)),
            ("fallback_panics", "eager", &[0], None),
            ("fallback_unused", "eager", &[4], Some(7)),
            ("read", "lookup", &[1], Some(513)),
            ("past_end", "lookup", &[2], Some(7)),
        ],
    );
    check_indices(
        &env,
        PLAN_SRC,
        &["single", "several", "short", "resume", "span", "borrowed", "collect", "width"],
        &[
            ("zero_windows", "single", &[4], Some(8)),
            ("separated", "several", &[3], Some(18)),
            ("duplicate_first", "several", &[1], None),
            ("duplicate_last", "several", &[7], None),
            ("stop_on_false", "short", &[1], Some(23)),
            ("callback_aborts", "short", &[4], None),
            ("cursor_continues", "resume", &[0], Some(13)),
            ("cursor_exhausted", "resume", &[7], Some(12)),
            ("invalid_width", "width", &[0], None),
            ("equal_width", "width", &[2], Some(1)),
            ("shorter", "width", &[3], Some(1)),
            ("cloned", "span", &[3, 7], Some(4)),
            ("backward", "span", &[7, 3], Some(0)),
            ("borrowed", "borrowed", &[4], Some(13)),
            ("collected", "collect", &[4], Some(9)),
        ],
    );
}

type IndexCase<'a> = (&'a str, &'a str, &'a [u128], Option<u128>);

pub(super) fn check_indices(
    env: &LiveV2Env,
    source: &str,
    roots: &[&str],
    checks: &[IndexCase<'_>],
) {
    let cases: Vec<_> = checks
        .iter()
        .map(|&(id, f, args, result)| {
            let q = LeanQuery {
                args: args.iter().map(|n| scalar_val(LeanIntWidth::Isize, *n)).collect(),
                caller_mem: vec![],
            };
            let params = args.iter().map(u128::to_string).collect::<Vec<_>>().join(", ");
            PageCase { id, f, params, query: render_lean_query_literal(&q), observer: None, result }
        })
        .collect();
    check_cases(env, source, roots, "", &cases, true);
}

pub(super) struct PageCase<'a> {
    pub id: &'a str,
    pub f: &'a str,
    pub params: String,
    pub query: String,
    /// Paired Rust and Lean observers for a non-scalar return value.
    pub observer: Option<&'a str>,
    pub result: Option<u128>,
}

pub(super) fn check_cases(
    env: &LiveV2Env,
    source: &str,
    roots: &[&str],
    setup: &str,
    checks: &[PageCase<'_>],
    overflow_checks: bool,
) {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().canonicalize().unwrap();
    let src = dir.join("indices.rs");
    fs::write(&src, source).unwrap();
    let mut flags = vec!["--experimental-tree-borrows"];
    if overflow_checks {
        flags.push("--overflow-checks");
    }
    let compiled = env.capture_and_compile_with_profile(&dir, "indices", &src, roots, 3, &flags);
    let mut lean = format!(
        "{BATCH_TB_LEAN_PREAMBLE}\n\
        private def aborted : Option (StepResult StateTb TerminalOut) → Bool\n\
        | some (.done (.aborted _)) => true\n\
        | _ => false\n"
    );
    // A scalar return transfers no ownership. All writable allocations
    // in these cases belong to the callee and must have been retired.
    lean.push_str(
        r#"
private noncomputable def pageResult (n : Nat)
    (r : Option (StepResult StateTb TerminalOut)) : Bool :=
  isScalarTb .isize n r && match r with
    | some (.done (.returned out)) =>
      out.callerMem.allocations.all fun a =>
        !a.live || Mutability.beq a.mutability .shared
    | _ => false
"#,
    );
    lean.push_str(setup);
    let wrappers = dir.join("wrappers.rs");
    let mut rust = source.to_owned();
    let mut cases = Vec::new();
    let mut expected = Vec::new();
    let mut panics = Vec::new();
    for PageCase { id, f, params, query, observer, result } in checks {
        let run = format!("(runCaseTb prog_{f} {query} 512)");
        let name = format!("miri_{id}");
        let call = format!("{f}({params})");
        let call = match observer {
            Some(obs) => format!("{obs}({call})"),
            None => call,
        };
        rust.push_str(&format!("pub fn {name}() -> usize {{ {call} }}\n"));
        let check = if let Some(n) = *result {
            let value = MirValue::Int { int_kind: IntKind::Usize, bits: n };
            expected.push((*id, LegOutcome::Ok(canonical_mir_value(&value))));
            cases.push(mk_miri_case(id, &wrappers, &name, Expectation::Pass, Some(value)));
            format!("{} {n} {run}", observer.unwrap_or("pageResult"))
        } else {
            // Miri runs with overflow checks off. Compare explicit panics
            // with Miri and pin checked arithmetic separately in Lean.
            if !matches!(*f, "offsets" | "eager" | "overflow") {
                panics.push(*id);
                let mut case =
                    mk_miri_case(id, &wrappers, &name, Expectation::UnsupportedControl, None);
                case.expected_miri = Some(ExpectedMiriOutcome::Panic);
                cases.push(case);
            }
            format!("aborted {run}")
        };
        lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&dir, &compiled.lean_path, "Indices.lean", &lean);
    fs::write(&wrappers, rust).unwrap();
    let observed = env.miri_session.run_cases(&cases).unwrap();
    for id in panics {
        assert!(matches!(observed[id], ObservedOutcome::Panic { .. }), "{id}: {observed:?}");
    }
    for (id, value) in expected {
        assert_eq!(observed_to_leg(&observed[id]), value, "{id}");
    }
}

#[test]
fn tree_borrows_page_keys_match_miri_live() {
    let env = LiveV2Env::prepare();
    let source = r#"
use std::cmp::Ordering;

pub fn prefix(a: usize, b: usize) -> usize {
    let bytes = [1u8, 2, 3];
    let left: &[u8] = &bytes[..a];
    let right: &[u8] = &bytes[..b];
    let result = left.cmp(right);
    if result.is_lt() { 1 } else if result.is_ge() && result.is_ne() { 2 } else { 3 }
}

pub fn subkeys(start: usize, end: usize) -> usize {
    let mut data = [1u8, 2, 3];
    let buffer: &mut [u8] = &mut data[1..end];
    buffer[0] = 1;
    let tail = &data[start..];
    let head = &data[..2];
    if head.cmp(tail).is_le() { 1 } else { 2 }
}

pub fn forwarded(a: usize, b: usize) -> usize {
    let l = [127u8, a as u8, 9];
    let r = [127u8, b as u8, 7];
    let left: &[u8] = l.as_ref();
    let right: &[u8] = r.as_ref();
    if left <= right { 1 } else { 2 }
}

pub fn ordering(a: usize, b: usize) -> usize {
    let left = a.cmp(&b);
    if left == Ordering::Greater { 1 } else if left != Ordering::Less { 2 } else { 3 }
}
"#;
    check_indices(
        &env,
        source,
        &["prefix", "forwarded", "ordering", "subkeys"],
        &[
            ("empty", "prefix", &[0, 0], Some(3)),
            ("short", "prefix", &[1, 2], Some(1)),
            ("long", "prefix", &[2, 1], Some(2)),
            ("equal", "prefix", &[3, 3], Some(3)),
            ("past_end", "prefix", &[4, 2], None),
            ("overlap", "subkeys", &[1, 3], Some(1)),
            ("tail_empty", "subkeys", &[3, 2], Some(2)),
            ("tail_over", "subkeys", &[4, 3], None),
            ("backwards", "subkeys", &[1, 0], None),
            ("below", "forwarded", &[127, 128], Some(1)),
            ("above", "forwarded", &[255, 0], Some(2)),
            ("tail", "forwarded", &[8, 8], Some(2)),
            ("greater", "ordering", &[1, 0], Some(1)),
            ("same", "ordering", &[1, 1], Some(2)),
            ("less", "ordering", &[0, 1], Some(3)),
        ],
    );
}

#[test]
fn tree_borrows_page_errors_match_miri_live() {
    let env = LiveV2Env::prepare();
    let source = r#"
use std::error::Error;
use std::panic::Location;

pub enum StorageError {
    Corrupted(String),
    ValueTooLarge(usize),
    Backend(Box<dyn Error + Send + Sync>),
    Unsupported,
    LockPoisoned(&'static Location<'static>),
}

pub fn check(n: usize) -> Result<usize, StorageError> {
    if n > 100 {
        Err(StorageError::ValueTooLarge(n))
    } else if n == 0 {
        Err(StorageError::Corrupted("".to_string()))
    } else if n == 1 {
        Err(StorageError::Corrupted("\u{03bb}".to_string()))
    } else if n == 2 {
        Err(StorageError::Unsupported)
    } else {
        Ok(n)
    }
}

pub fn question(n: usize) -> Result<usize, StorageError> {
    let value = check(n)?;
    Ok(value + 1)
}

pub fn report(n: usize) -> usize {
    match question(n) {
        Ok(x) => x,
        Err(StorageError::ValueTooLarge(x)) => x + 100,
        Err(StorageError::Corrupted(ref s)) => {
            let msg = s.as_str().as_bytes();
            if msg.is_empty() { 0 } else { msg.len() * 1000 + msg[1] as usize }
        }
        Err(_) => 900,
    }
}
"#;
    check_indices(
        &env,
        source,
        &["report"],
        &[
            ("empty_string", "report", &[0], Some(0)),
            ("utf8_string", "report", &[1], Some(2187)),
            ("unit_error", "report", &[2], Some(900)),
            ("ok", "report", &[3], Some(4)),
            ("limit", "report", &[100], Some(101)),
            ("too_large", "report", &[101], Some(201)),
        ],
    );
}

#[test]
fn tree_borrows_page_bounds_match_miri_live() {
    let env = LiveV2Env::prepare();
    let source = r#"
use std::ops::Bound;

pub fn before_upper(kind: usize, len: usize, used: usize) -> usize {
    let key = [5u8, 5, 8];
    let all: &[u8] = &key;
    let left = &all[..used];
    let mut bytes = Vec::with_capacity(len + 2);
    bytes.resize(len, 5u8);
    let end = match kind {
        0 => Bound::Included(bytes),
        1 => Bound::Excluded(bytes),
        _ => Bound::Unbounded,
    };
    let view = match end.as_ref() {
        Bound::Included(v) => Bound::Included(&v[..]),
        Bound::Excluded(v) => Bound::Excluded(&v[..]),
        Bound::Unbounded => Bound::Unbounded,
    };
    match view {
        Bound::Included(k) => if left <= k { 100 + k.len() } else { 10 },
        Bound::Excluded(k) => if left < k { 200 + k.len() } else { 20 },
        Bound::Unbounded => 300,
    }
}

pub fn borrowed(len: usize) -> usize {
    let key = [3u8, 7, 11];
    let bytes: &[u8] = &key;
    let end = Bound::Excluded(&bytes[1..1 + len]);
    match end.as_ref() {
        Bound::Excluded(p) => if p.is_empty() { 0 } else { p[len - 1] as usize },
        _ => 400,
    }
}
"#;
    check_indices(
        &env,
        source,
        &["before_upper", "borrowed"],
        &[
            ("closed_empty", "before_upper", &[0, 0, 0], Some(100)),
            ("open_empty", "before_upper", &[1, 0, 0], Some(20)),
            ("closed_equal", "before_upper", &[0, 2, 2], Some(102)),
            ("open_equal", "before_upper", &[1, 2, 2], Some(20)),
            ("prefix", "before_upper", &[1, 2, 1], Some(202)),
            ("past", "before_upper", &[0, 3, 3], Some(10)),
            ("unbounded", "before_upper", &[2, 2, 3], Some(300)),
            ("borrow_empty", "borrowed", &[0], Some(0)),
            ("borrow_first", "borrowed", &[1], Some(7)),
            ("borrow_last", "borrowed", &[2], Some(11)),
            ("borrow_over", "borrowed", &[3], None),
        ],
    );
}

#[test]
fn tree_borrows_page_cow_conversions_match_miri_live() {
    let env = LiveV2Env::prepare();
    let source = r#"
use std::borrow::Cow;

pub fn separator(len: usize, owned: usize) -> usize {
    let input = [99u8, 3, 5, 7];
    let bytes: &[u8] = &input;
    let key: Cow<'_, [u8]> = if owned == 0 {
        (&bytes[1..1 + len]).into()
    } else {
        let mut data = Vec::with_capacity(len + 2);
        data.resize(len, 13);
        Cow::from(data)
    };
    let saved = key.clone();
    let prefix = match key {
        Cow::Borrowed(_) => 100,
        Cow::Owned(_) => 200,
    };
    let mut first = key.into_owned();
    if len != 0 {
        let buffer: &mut [u8] = &mut first;
        buffer[0] = 42;
    }
    drop(first);
    let later = saved.into_owned();
    let result: &[u8] = &later;
    let total = if len == 0 { 0 } else { result[0] as usize + result[len - 1] as usize };
    prefix + total + result.len() + input[1] as usize
}
"#;
    check_indices(
        &env,
        source,
        &["separator"],
        &[
            ("borrow_empty", "separator", &[0, 0], Some(103)),
            ("borrow_one", "separator", &[1, 0], Some(110)),
            ("borrow_end", "separator", &[3, 0], Some(116)),
            ("borrow_over", "separator", &[4, 0], None),
            ("own_empty", "separator", &[0, 1], Some(203)),
            ("own_spare", "separator", &[2, 1], Some(231)),
        ],
    );
}

#[test]
fn tree_borrows_page_unwrap_match_miri_live() {
    let env = LiveV2Env::prepare();
    let source = r#"
#[derive(Clone, Copy)]
pub struct PageNumber { pub region: u32, pub index: u32, pub order: u8 }

pub fn struct_number(i: usize) -> usize {
    let n = if i == 0 { None } else {
        Some(PageNumber { region: 4, index: i as u32, order: 2 })
    };
    let p = n.unwrap();
    p.region as usize * 100 + p.index as usize * 10 + p.order as usize
}
pub fn pair(i: usize) -> usize {
    let p = if i == 0 { None } else { Some((i, i + 2)) };
    let (l, r) = p.unwrap();
    l * 10 + r
}
pub fn slice(i: usize) -> usize {
    let input = [3u8, 5, 7];
    let bytes: &[u8] = &input;
    let s = if i == 0 { None } else { Some(&bytes[1..]) };
    let v = s.unwrap();
    v.len() * 10 + v[0] as usize
}
pub struct Entry<'a> { key: &'a [u8], value: &'a [u8] }
fn entry<'a>(i: usize, k: &'a [u8], v: &'a [u8]) -> Option<Entry<'a>> {
    if i == 0 { None } else { Some(Entry { key: &k[1..], value: &v[2..] }) }
}
pub fn last_entry(i: usize) -> usize {
    let key = [1u8, 3];
    let value = [2u8, 4, 7];
    let e = entry(i, &key, &value).unwrap();
    e.key[0] as usize * 10 + e.value[0] as usize
}
pub enum Field<'a> { Key(&'a [u8]), Value(&'a [u8]) }
pub fn field(i: usize) -> usize {
    let input = [3u8, 5, 7];
    let f = match i {
        0 => None,
        1 => Some(Field::Key(&input[..1])),
        _ => Some(Field::Value(&input[1..])),
    };
    match f.unwrap() {
        Field::Key(k) => k[0] as usize,
        Field::Value(v) => v[0] as usize * 10,
    }
}
pub fn checked_pair(i: usize) -> usize {
    let pair = if i == 0 { None } else { Some((i, i > 2)) };
    let (n, large) = pair.unwrap();
    if large { n + 10 } else { n }
}
pub fn borrowed_pair(i: usize) -> usize {
    let input = [2u8, 5, 8];
    let p = if i == 0 { None } else { Some((&input[1..], i)) };
    let (s, n) = p.unwrap();
    s[0] as usize * 10 + n
}
pub fn nested_borrow(i: usize) -> usize {
    let x = 7u8;
    let mut slot = &x;
    let p = if i == 0 { None } else { Some(&mut slot) };
    **p.unwrap() as usize
}
pub fn indexed(i: usize) -> usize {
    let x = 5u8;
    let p = if i == 0 { None } else { Some((i, &x)) };
    let (l, r) = p.unwrap();
    l * 10 + *r as usize
}
"#;
    check_indices(
        &env,
        source,
        &[
            "struct_number",
            "pair",
            "slice",
            "indexed",
            "last_entry",
            "field",
            "checked_pair",
            "borrowed_pair",
            "nested_borrow",
        ],
        &[
            ("number_some", "struct_number", &[3], Some(432)),
            ("number_none", "struct_number", &[0], None),
            ("pair_some", "pair", &[3], Some(35)),
            ("pair_none", "pair", &[0], None),
            ("slice_some", "slice", &[1], Some(25)),
            ("slice_none", "slice", &[0], None),
            ("indexed_some", "indexed", &[3], Some(35)),
            ("indexed_none", "indexed", &[0], None),
            ("entry_some", "last_entry", &[1], Some(37)),
            ("entry_none", "last_entry", &[0], None),
            ("field_none", "field", &[0], None),
            ("field_key", "field", &[1], Some(3)),
            ("field_value", "field", &[2], Some(50)),
            ("checked_none", "checked_pair", &[0], None),
            ("checked_small", "checked_pair", &[2], Some(2)),
            ("checked_large", "checked_pair", &[3], Some(13)),
            ("borrowed_none", "borrowed_pair", &[0], None),
            ("borrowed_some", "borrowed_pair", &[1], Some(51)),
            ("nested_none", "nested_borrow", &[0], None),
            ("nested_some", "nested_borrow", &[1], Some(7)),
        ],
    );
}
