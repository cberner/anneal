// Copyright 2027 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri, Lean `decide +kernel`, and opt-in `anneal-mir-eval` probes for
//! `let _ = *p` (`Trusted.MirSemantics.placeMentionFaultV2`).
//!
//! Rust evaluates the place `*p` there but reads nothing from it. So the place
//! may be dangling or misaligned, and it may hold an invalid value. The model
//! has no verdict about such a place. Undefined behavior is only what
//! evaluating the place alone is.

#![forbid(unsafe_code)]

use super::padding_probes::{Machine, check_byte_programs};

/// The name of a function, the definition of `p`, and the place that the
/// function mentions. The function returns 1.
type Mention = (&'static str, &'static str, &'static str);

/// Mentions of places that the model can read.
const READABLE: &[Mention] = &[
    ("byte", "let b = 3u8; let p = &raw const b;", "*p"),
    ("valid_bool", "let b = 1u8; let p = &raw const b as *const bool;", "*p"),
    (
        "no_value",
        "let b = core::mem::MaybeUninit::<u8>::uninit(); let p = &raw const b as *const bool;",
        "*p",
    ),
    ("field", "let b = (1u8, 2u16); let p = &raw const b;", "(*p).1"),
    ("element", "let b = [1u8; 4]; let p = &raw const b;", "(*p)[3]"),
    ("element_of_slice", "let b = [1u8; 4]; let p: *const [u8] = &raw const b;", "(*p)[3]"),
];

/// Mentions that Rust defines, of places that the model cannot read.
const UNREADABLE: &[Mention] = &[
    ("invalid_bool", "let b = 3u8; let p = &raw const b as *const bool;", "*p"),
    ("invalid_char", "let b = 0xD800u32; let p = &raw const b as *const char;", "*p"),
    ("invalid_ordering", "let b = 3u8; let p = &raw const b as *const core::cmp::Ordering;", "*p"),
    ("invalid_element", "let b = [1u8, 3]; let p = &raw const b as *const [bool; 2];", "(*p)[1]"),
    ("null", "let p = core::ptr::null::<u8>();", "*p"),
    ("null_first_field", "let p = core::ptr::null::<(u8, u8)>();", "(*p).0"),
    ("dead", "let p; { let b = 5u8; p = &raw const b; }", "*p"),
    ("dead_first_element", "let p; { let b = [5u8; 2]; p = &raw const b; }", "(*p)[0]"),
    (
        "misaligned",
        "let b = [1u32; 2]; let p = unsafe { (&raw const b as *const u8).add(1) } as *const u32;",
        "*p",
    ),
    ("one_past_the_end", "let b = [1u8; 2]; let p = unsafe { (&raw const b[0]).add(2) };", "*p"),
    ("element_at_the_end", "let b = [1u8; 2]; let p = &raw const b as *const [u8; 4];", "(*p)[2]"),
    // Rust keeps a moved pointer, and the model does not.
    ("moved_reference", "let mut b = 1u8; let p = &mut b; let _q = p;", "*p"),
    ("moved_reference_field", "let mut b = (1u8, 2u16); let p = &mut b; let _q = p;", "(*p).1"),
    // To get here, rustc copies the moved pointer.
    (
        "moved_outer_reference",
        "let mut b = 1u8; let mut r = &mut b; let p = &mut r; let _q = p;",
        "**p",
    ),
];

/// As above, with types that only the default machine has.
const MOVED_WITHOUT_TREE: &[Mention] = &[
    (
        "moved_reference_in_memory",
        "let mut b = 1u8; let mut r = &mut b; let p = &mut r; let _s = &p; let _q = p;",
        "**p",
    ),
    ("moved_box", "let p = Box::new(1u8); let _q = p;", "*p"),
    ("moved_box_in_tuple", "let t = (Box::new(1u8), 2u8); let _q = t.0;", "*t.0"),
    ("moved_box_in_memory", "let p = Box::new(1u8); let _s = &p; let _q = p;", "*p"),
];

/// Mentions of places that are not in bounds of the allocation of `p`, and a
/// block, whose value is a read of the place.
const UNDEFINED: &[Mention] = &[
    ("block", "let b = 3u8; let p = &raw const b as *const bool;", "{ *p }"),
    ("null_second_field", "let p = core::ptr::null::<(u8, u8)>();", "(*p).1"),
    ("dead_second_element", "let p; { let b = [5u8; 2]; p = &raw const b; }", "(*p)[1]"),
    (
        "element_past_the_end",
        "let b = [1u8; 2]; let p = &raw const b as *const [u8; 4];",
        "(*p)[3]",
    ),
];

fn check(name: &str, machine: Machine, mentions: &[Mention], result: Option<u8>) {
    let mut src = String::new();
    for (id, pointer, place) in mentions {
        src.push_str(&format!(
            "pub fn {id}() -> u8 {{ {pointer} unsafe {{ let _ = {place}; }} 1 }}\n"
        ));
    }
    let results: Vec<_> = mentions.iter().map(|mention| (mention.0, result)).collect();
    check_byte_programs(name, machine, &src, &results);
}

#[test]
fn a_mention_of_a_readable_place_does_nothing() {
    check("mention_readable", Machine::Default, READABLE, Some(1));
}

#[test]
fn a_mention_of_an_unreadable_place_has_no_verdict() {
    check("mention_unreadable", Machine::Refused, UNREADABLE, Some(1));
    check("mention_moved", Machine::Refused, MOVED_WITHOUT_TREE, Some(1));
}

#[test]
fn a_mention_of_a_place_out_of_bounds_is_undefined() {
    check("mention_undefined", Machine::Default, UNDEFINED, None);
}

#[test]
fn mentions_under_tree_borrows() {
    check("mention_readable_tb", Machine::TreeBorrows, READABLE, Some(1));
    check("mention_unreadable_tb", Machine::TreeBorrowsRefused, UNREADABLE, Some(1));
    check("mention_undefined_tb", Machine::TreeBorrows, UNDEFINED, None);
}
