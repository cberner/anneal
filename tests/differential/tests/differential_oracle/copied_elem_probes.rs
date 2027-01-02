// Copyright 2027 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri, Lean `decide +kernel`, and opt-in `anneal-mir-eval` probes for
//! `Vec::resize`, `Vec::extend_from_slice`, and `Box::clone`, which copy the
//! bytes of elements that are `TrivialClone`.
//!
//! Capture admits these calls for every `TrivialClone` element type that it
//! knows. So each kind of such a type needs a program here that runs.

#![forbid(unsafe_code)]

use super::padding_probes::{Machine, check_byte_programs};

const DEFS: &str = "
    #[derive(Clone, Copy)]
    pub struct Rec { pub o: Option<u8>, pub a: u32 }

    #[derive(Clone, Copy)]
    pub enum Shape { Dot, Line(Option<u16>) }

    fn code(o: Option<u8>) -> u8 {
        match o { Some(x) => x, None => 100 }
    }
";

/// Each element type, two values of it, an expression that reads the element
/// at `x: &T`, and the sum of what it reads in the two values.
const TYPES: &[(&str, &str, [&str; 2], &str, u8)] = &[
    ("option", "Option<u8>", ["Some(5)", "None"], "code(*x)", 105),
    (
        "option_word",
        "Option<usize>",
        ["Some(5)", "None"],
        "match *x { Some(w) => w as u8, None => 100 }",
        105,
    ),
    (
        "option_bool",
        "Option<bool>",
        ["Some(true)", "None"],
        "match *x { Some(b) => b as u8, None => 100 }",
        101,
    ),
    (
        "option_char",
        "Option<char>",
        ["Some('!')", "None"],
        "match *x { Some(c) => c as u8, None => 100 }",
        133,
    ),
    ("pair", "(u8, Option<u8>)", ["(2, Some(3))", "(4, None)"], "x.0 + code(x.1)", 109),
    ("array", "[Option<u8>; 2]", ["[Some(1), None]", "[None, Some(2)]"], "code(x[1])", 102),
    (
        "record",
        "Rec",
        ["Rec { o: Some(6), a: 1 }", "Rec { o: None, a: 2 }"],
        "code(x.o) + x.a as u8",
        109,
    ),
    (
        "payload",
        "Shape",
        ["Shape::Line(None)", "Shape::Dot"],
        "match x { Shape::Dot => 1, Shape::Line(None) => 2, Shape::Line(Some(_)) => 3 }",
        3,
    ),
    ("word", "u32", ["8", "9"], "*x as u8", 17),
    ("unit", "()", ["()", "()"], "size_of_val(x) as u8 + 1", 2),
];

/// Each operation, which makes `v` from the values `a` and `b`, and the sum
/// that the program returns.
const OPS: &[(&str, &str, &str)] = &[
    (
        "resize",
        "let mut v = Vec::new(); v.push(a); v.resize(3, b); v.resize(2, a);",
        "read(&v[0]) + read(&v[1]) + v.len() as u8",
    ),
    (
        "extend",
        "let mut v = Vec::new(); v.push(b); v.extend_from_slice(&[a, b]);",
        "read(&v[1]) + read(&v[2]) + v.len() as u8",
    ),
    ("boxed", "let v = [Box::new(a).clone(), Box::new(b).clone()];", "read(&v[0]) + read(&v[1])"),
];

#[test]
fn trivially_cloned_elements_pass_live() {
    let mut src = DEFS.to_owned();
    let mut results = Vec::new();
    for (ty_id, ty, [a, b], read, sum) in TYPES {
        for (op, make, result) in OPS {
            let id = format!("{op}_{ty_id}");
            src.push_str(&format!(
                "
    pub fn {id}() -> u8 {{
        fn read(x: &{ty}) -> u8 {{ {read} }}
        let (a, b): ({ty}, {ty}) = ({a}, {b});
        {make}
        {result}
    }}
"
            ));
            let len = match *op {
                "resize" => 2,
                "extend" => 3,
                _ => 0,
            };
            results.push((id, Some(sum + len)));
        }
    }
    let results: Vec<_> = results.iter().map(|(id, result)| (id.as_str(), *result)).collect();
    check_byte_programs("copied_elem", Machine::Default, &src, &results);
}
