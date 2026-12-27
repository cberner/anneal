// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri, Lean `decide +kernel`, and opt-in `anneal-mir-eval` probes for
//! the padding of the elements of a `Vec`.
//!
//! A program can read padding through a transmuted reference if it has a value.
//! It keeps its value where the library copies the bytes of an element: if it
//! moves the element from one place in a buffer to another (except in
//! `reverse`), and if it clones the element of a buffer and the type is
//! `TrivialClone`. `vec![x; n]` makes it zero for some types of a zero `x`.
//! Everywhere else the padding has no value, and reading it is undefined
//! behavior.

#![forbid(unsafe_code)]

use super::padding_probes::{Machine, check_byte_programs};

const DEFS: &str = "
    use core::mem::MaybeUninit;

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Copied { pub a: u32, pub b: u8 }

    #[derive(Clone)]
    #[repr(C)]
    pub struct OneByOne { pub a: u32, pub b: u8 }

    /// Not `TrivialClone`, because it has a type parameter.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Generic<T> { pub a: T, pub b: u8 }

    #[derive(Clone)]
    pub struct Marker;

    /// The sixth byte at `x`, which is padding in every type below.
    fn padding<T>(x: &T) -> u8 {
        unsafe { core::mem::transmute::<&T, &[u8; 8]>(x)[5] }
    }
";

/// Each program's name, element type of the slice `s`, body, and result, or
/// `None` for undefined behavior. The sixth byte of the first element of `s` is
/// `6`, and that of the second is `10`.
const PROGRAMS: &[(&str, &str, &str, Option<u8>)] = &[
    ("to_vec", "Copied", "padding(&s.to_vec()[0])", Some(6)),
    ("to_vec_one_by_one", "OneByOne", "padding(&s.to_vec()[0])", None),
    ("to_vec_union", "MaybeUninit<Copied>", "padding(&s.to_vec()[0])", Some(6)),
    ("to_vec_generic", "Generic<u32>", "padding(&s.to_vec()[0])", None),
    ("from_slice", "(u32, u8)", "padding(&Vec::from(s)[1])", Some(10)),
    ("clone_vec", "Copied", "padding(&s.to_vec().clone()[1])", Some(10)),
    ("clone_nested", "Copied", "padding(&vec![s.to_vec(); 2][0][0])", Some(6)),
    (
        // `vec![x; 1]` makes the padding of `x` zero, and the clone of that
        // `Vec` drops it, because the array is not `TrivialClone`.
        "clone_nested_one_by_one",
        "Copied",
        "let none: [Marker; 0] = []; padding(&vec![vec![(none, 0u32, 0u8); 1]; 2][0][0])",
        None,
    ),
    ("clone_elements", "Copied", "padding(&vec![s[0]; 2][0])", None),
    ("clone_unions", "MaybeUninit<Copied>", "padding(&vec![s[0]; 2][0])", None),
    ("zero_tuples", "Copied", "padding(&vec![(0u32, 0u8); 2][1])", Some(0)),
    ("zero_options", "Copied", "padding(&vec![None::<u32>; 2][1])", Some(0)),
    ("zero_arrays", "Copied", "padding(&vec![[(0u32, 0u8); 16]; 1][0][3])", Some(0)),
    ("zero_long_arrays", "Copied", "padding(&vec![[(0u32, 0u8); 17]; 1][0][3])", None),
    ("zero_structs", "Copied", "padding(&vec![Copied { a: 0, b: 0 }; 2][1])", None),
    (
        "zero_long_tuples",
        "Copied",
        "padding(&vec![(0u32, 0u8, (), (), (), (), (), (), ()); 2][1])",
        None,
    ),
    ("nonzero_tuples", "Copied", "padding(&vec![(0u32, 1u8); 2][1])", None),
    ("insert", "Copied", "let mut v = s.to_vec(); v.insert(0, s[1]); padding(&v[0])", None),
    (
        "insert_moves",
        "Copied",
        "let mut v = s.to_vec(); v.insert(0, s[1]); padding(&v[1])",
        Some(6),
    ),
    (
        "insert_union",
        "MaybeUninit<Copied>",
        "let mut v = s.to_vec(); v.insert(0, s[1]); padding(&v[0])",
        None,
    ),
    (
        "insert_moves_unions",
        "MaybeUninit<Copied>",
        "let mut v = s.to_vec(); v.insert(0, s[1]); padding(&v[1])",
        Some(6),
    ),
    ("remove", "Copied", "padding(&s.to_vec().remove(0))", None),
    ("remove_union", "MaybeUninit<Copied>", "padding(&s.to_vec().remove(0))", None),
    ("remove_moves", "Copied", "let mut v = s.to_vec(); v.remove(0); padding(&v[0])", Some(10)),
    (
        "swap_remove_moves",
        "Copied",
        "let mut v = s.to_vec(); v.swap_remove(0); padding(&v[0])",
        Some(10),
    ),
    (
        "extend",
        "Copied",
        "let mut v: Vec<Copied> = Vec::new(); v.extend(&s.to_vec()); padding(&v[1])",
        Some(10),
    ),
    (
        "extend_slice",
        "Copied",
        "let mut v: Vec<Copied> = Vec::new(); v.extend(s); padding(&v[1])",
        Some(10),
    ),
    ("swap", "Copied", "let mut v = s.to_vec(); v.swap(0, 1); padding(&v[0])", Some(10)),
    ("reverse", "Copied", "let mut v = s.to_vec(); v.reverse(); padding(&v[0])", None),
    (
        // For the bounds checks, rustc reads the length of `t` through a
        // `*const [Vec<Copied>]`.
        "index_vecs",
        "Copied",
        "let mut a = [s.to_vec(), s.to_vec()]; let t: &mut [Vec<Copied>] = &mut a;
         t[1].remove(0); padding(&t[1][0])",
        Some(10),
    ),
];

#[test]
fn padding_of_vec_elements_passes_live() {
    let mut src = DEFS.to_owned();
    for (id, elem, body, _) in PROGRAMS {
        src.push_str(&format!(
            "
    pub fn {id}() -> u8 {{
        let words = [[1u32, 0x0807_0605], [2, 0x0c0b_0a09]];
        let s: &[{elem}] =
            unsafe {{ core::mem::transmute::<&[[u32; 2]; 2], &[{elem}; 2]>(&words) }};
        {body}
    }}
"
        ));
    }
    let results: Vec<_> = PROGRAMS.iter().map(|program| (program.0, program.3)).collect();
    check_byte_programs("vec_padding", Machine::Default, &src, &results);
}
