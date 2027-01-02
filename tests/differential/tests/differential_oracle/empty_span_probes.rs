// Copyright 2027 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri, Lean `decide +kernel`, and opt-in `anneal-mir-eval` probes for
//! pointers to zero bytes (`Trusted.MirSemantics.spanFaultV2`).
//!
//! A pointer to zero bytes never dangles in Rust. The model refuses one with
//! provenance into memory that is gone. So it has no verdict about a program
//! with such a pointer. The same program with a pointer to one byte has
//! undefined behavior.

#![forbid(unsafe_code)]

use super::padding_probes::{Machine, check_byte_programs};

const HELPERS: &str = r#"
    use std::mem::transmute;

    fn bytes(len: usize) -> &'static [u8] {
        let array = [1u8; 2];
        unsafe { transmute::<&[u8], &'static [u8]>(&array[2 - len..]) }
    }

    fn array<const N: usize>() -> &'static [u8; N] {
        let array = [1u8; N];
        unsafe { transmute::<&[u8; N], &'static [u8; N]>(&array) }
    }

    fn length(s: &[u8]) -> u8 { s.len() as u8 }

    fn add_length(s: &[u8], n: &mut u8) -> u8 {
        *n += s.len() as u8;
        *n
    }

    fn one_byte() -> Vec<u8> {
        let mut v = Vec::new();
        v.push(1u8);
        v
    }

    fn elements(v: &Vec<u8>) -> std::slice::Iter<'static, u8> {
        unsafe { transmute::<&[u8], &'static [u8]>(v) }.iter()
    }

    #[derive(Clone, Copy)]
    struct Pair((), ());

    fn pair() -> &'static Pair {
        let pair = Pair((), ());
        unsafe { transmute::<&Pair, &'static Pair>(&pair) }
    }
"#;

/// Programs that Rust defines and the model refuses. Each of them returns 1.
const EMPTY: &[(&str, &str)] = &[
    (
        "last_step_of_an_iterator",
        "let v = one_byte(); let mut i = elements(&v); i.next(); drop(v);
         match i.next() { None => 1, Some(_) => 0 }",
    ),
    (
        "loop_that_drops_the_elements",
        "let v = one_byte(); let i = elements(&v); let mut v = Some(v); let mut n = 0;
         for x in i { n += *x; drop(v.take()); }
         n",
    ),
    ("returned_array", "array::<0>().len() as u8 + 1"),
    ("returned_slice", "bytes(0).len() as u8 + 1"),
    ("argument", "length(bytes(0)) + 1"),
    ("two_arguments", "let mut n = 1; add_length(bytes(0), &mut n)"),
    ("payload", "Some(bytes(0)).unwrap().len() as u8 + 1"),
    (
        "array_in_a_block",
        "let r = { let a = [0u8; 0]; unsafe { transmute::<&[u8; 0], &'static [u8; 0]>(&a) } };
         r.len() as u8 + 1",
    ),
    ("field", "let () = pair().1; 1"),
    ("add", "let p; { let b = 5u8; p = &raw const b; } let _q = unsafe { p.add(0) }; 1"),
    ("sub", "let p; { let b = 5u8; p = &raw const b; } let _q = unsafe { p.sub(0) }; 1"),
    ("offset", "let p; { let b = 5u8; p = &raw const b; } let _q = unsafe { p.offset(0) }; 1"),
];

/// The same programs with one byte where the others have none.
const NOT_EMPTY: &[(&str, &str)] = &[
    (
        "last_step_of_an_iterator",
        "let v = one_byte(); let mut i = elements(&v); drop(v);
         match i.next() { None => 1, Some(_) => 0 }",
    ),
    ("returned_array", "array::<1>().len() as u8 + 1"),
    ("returned_slice", "bytes(1).len() as u8 + 1"),
    ("add", "let p; { let b = 5u8; p = &raw const b; } let _q = unsafe { p.add(1) }; 1"),
    ("sub", "let p; { let b = 5u8; p = &raw const b; } let _q = unsafe { p.sub(1) }; 1"),
    ("offset", "let p; { let b = 5u8; p = &raw const b; } let _q = unsafe { p.offset(1) }; 1"),
];

fn check(name: &str, machine: Machine, programs: &[(&str, &str)], result: Option<u8>) {
    let mut src = HELPERS.to_owned();
    for (id, body) in programs {
        src.push_str(&format!("\n    pub fn {id}() -> u8 {{ {body} }}\n"));
    }
    let results: Vec<_> = programs.iter().map(|program| (program.0, result)).collect();
    check_byte_programs(name, machine, &src, &results);
}

#[test]
fn pointers_to_no_bytes_of_dead_memory_have_no_verdict() {
    check("empty_span", Machine::Refused, EMPTY, Some(1));
}

#[test]
fn pointers_to_bytes_of_dead_memory_are_undefined() {
    check("not_empty_span", Machine::Default, NOT_EMPTY, None);
}
