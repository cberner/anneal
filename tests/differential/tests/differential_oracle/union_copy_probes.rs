// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri, Lean `decide +kernel`, and opt-in `anneal-mir-eval` probes for
//! typed copies of unions (`Trusted.MirSemantics.copyUnionBytesV2`).
//!
//! A typed copy of a union keeps the bytes that some field can have data in.
//! The other bytes of the copy have no value, and reading one of them is
//! undefined behavior. A write to a part of a union changes only the bytes of
//! that part. Each program copies 8 bytes that all have a value at the type of
//! a union or of a type that contains one, or it writes to a part of a union.
//! Then it reads one byte of the result.

#![forbid(unsafe_code)]

use super::padding_probes::{Machine, Program, check_programs};

/// `copied!` makes a typed copy of the bytes of `$words` at the 8-byte type
/// `$ty`.
const BY_REFERENCE: &str = "
    macro_rules! copied {
        ($words:ident as $ty:ty) => {
            *unsafe { transmute::<&[u32; 2], &$ty>(&$words) }
        };
    }
";

/// The same through a raw pointer, because the model has no rule for a
/// transmute between references under Tree Borrows.
const BY_POINTER: &str = "
    macro_rules! copied {
        ($words:ident as $ty:ty) => {
            unsafe { *(&$words as *const _ as *const $ty) }
        };
    }
";

const DEFINITIONS: &str = "
    /// Byte 1 is padding.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Half { pub a: u8, pub b: u16 }

    /// `words` covers the padding of `padded`.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union Covered { pub padded: Padded, pub words: [u32; 2] }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union Nested { pub narrow: Narrow, pub byte: u8 }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Holder { pub word: u32, pub half: MaybeUninit<Half> }

    /// `words` covers the padding of `holder`.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union Message { pub holder: Holder, pub words: [u32; 2] }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union Start { pub byte: u8, pub padded: Padded }

    #[derive(Clone, Copy)]
    #[repr(C, u32)]
    pub enum Payload { Half(MaybeUninit<Half>), Empty }

    /// The tag is byte 0, and bytes 1 to 3 are padding. Bytes 6 and 7 are data
    /// of `Long` only.
    #[derive(Clone, Copy)]
    #[repr(C, u8)]
    pub enum Variants { Short(u16), Long(u32) }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union OfEnum { pub variants: Variants, pub byte: u8 }

    /// The tag is byte 0.
    #[derive(Clone, Copy)]
    #[repr(u8)]
    pub enum Tagged { Data(u8, u16), Empty }

    /// `raw` and `tagged` cover the padding of `half`.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union Slot { pub half: MaybeUninit<Half>, pub raw: [u8; 4], pub tagged: Tagged }

    #[derive(Clone, Copy)]
    pub enum Void {}

    /// This type has no value, but its fields have data in bytes 0 to 4.
    #[derive(Clone, Copy)]
    pub enum NoValue { A(u8, u32, Void) }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union OfNoValue { pub no_value: NoValue, pub byte: u8 }

    #[inline(never)]
    fn same(narrow: Narrow) -> Narrow { narrow }

    /// The tag of `Payload::Half` and the bytes `5` to `8`.
    const HALF: [u32; 2] = [0, 0x0807_0605];

    /// The tag of `Variants::Short` and the bytes `2` to `8`.
    const SHORT: [u32; 2] = [0x0403_0200, 0x0807_0605];
";

const PROGRAMS: &[Program] = &[
    // The example of undefined behavior in the documentation of `MaybeUninit`
    // (`library/core/src/mem/maybe_uninit.rs:319-329`).
    (
        "unsound_identity",
        "let copy: MaybeUninit<Padded> = unsafe { transmute(WORDS) };
         let back: [u32; 2] = unsafe { transmute(copy) };
         back[1] as u8",
        None,
    ),
    (
        "sound_identity",
        "let copy: MaybeUninit<[u16; 4]> = unsafe { transmute(WORDS) };
         let back: [u32; 2] = unsafe { transmute(copy) };
         back[1] as u8",
        Some(5),
    ),
    ("copy", "let copy = copied!(WORDS as MaybeUninit<Padded>); byte!(copy[2])", None),
    ("copy_data", "let copy = copied!(WORDS as MaybeUninit<Padded>); byte!(copy[4])", Some(5)),
    ("narrow", "let copy = copied!(WORDS as Narrow); byte!(copy[5])", None),
    ("narrow_data", "let copy = copied!(WORDS as Narrow); byte!(copy[4])", Some(5)),
    ("call", "let copy = same(copied!(WORDS as Narrow)); byte!(copy[5])", None),
    ("call_data", "let copy = same(copied!(WORDS as Narrow)); byte!(copy[4])", Some(5)),
    ("in_struct", "let copy = copied!(WORDS as Holder); byte!(copy[5])", None),
    ("in_struct_data", "let copy = copied!(WORDS as Holder); byte!(copy[6])", Some(7)),
    ("in_array", "let copy = copied!(WORDS as [MaybeUninit<Half>; 2]); byte!(copy[5])", None),
    (
        "in_array_data",
        "let copy = copied!(WORDS as [MaybeUninit<Half>; 2]); byte!(copy[4])",
        Some(5),
    ),
    ("in_payload", "let copy = copied!(HALF as Payload); byte!(copy[5])", None),
    ("in_payload_data", "let copy = copied!(HALF as Payload); byte!(copy[6])", Some(7)),
    ("enum_padding", "let copy = copied!(SHORT as OfEnum); byte!(copy[1])", None),
    ("enum_tag", "let copy = copied!(SHORT as OfEnum); byte!(copy[0])", Some(0)),
    // A copy of the union keeps the bytes of every variant, and a copy of the
    // enum only those of its variant.
    ("enum_other_variant", "let copy = copied!(SHORT as OfEnum); byte!(copy[6])", Some(7)),
    ("enum_alone", "let copy = copied!(SHORT as Variants); byte!(copy[6])", None),
    ("enum_alone_data", "let copy = copied!(SHORT as Variants); byte!(copy[5])", Some(6)),
    ("no_value", "let copy = copied!(WORDS as OfNoValue); byte!(copy[6])", None),
    ("no_value_data", "let copy = copied!(WORDS as OfNoValue); byte!(copy[4])", Some(5)),
    ("nested", "let copy = copied!(WORDS as Nested); byte!(copy[5])", None),
    ("nested_data", "let copy = copied!(WORDS as Nested); byte!(copy[4])", Some(5)),
    // Without padding, a copy keeps every byte.
    ("covered", "let copy = copied!(WORDS as Covered); byte!(copy[2])", Some(3)),
    ("buffer", "let copy = copied!(WORDS as MaybeUninit<[u8; 8]>); byte!(copy[5])", Some(6)),
    ("zeroed", "let zero = MaybeUninit::<Padded>::zeroed(); byte!(zero[2])", None),
    ("zeroed_data", "let zero = MaybeUninit::<Padded>::zeroed(); byte!(zero[4])", Some(0)),
    ("new", "let new = MaybeUninit::new(Padded { a: 1, b: 2 }); byte!(new[2])", None),
    ("new_data", "let new = MaybeUninit::new(Padded { a: 1, b: 2 }); byte!(new[4])", Some(2)),
    // The other bytes of a field can be read if a copy dropped one of them.
    ("part", "let slot = Slot { half: MaybeUninit::zeroed() }; unsafe { slot.raw[2] }", Some(0)),
    (
        "part_padding",
        "let slot = Slot { half: MaybeUninit::zeroed() }; unsafe { slot.raw[1] }",
        None,
    ),
    (
        "variant",
        "let slot = Slot { half: MaybeUninit::zeroed() };
         match unsafe { slot.tagged } {
             Tagged::Data(_, word) => word as u8,
             Tagged::Empty => 9,
         }",
        None,
    ),
    (
        "variant_part",
        "let slot = Slot { half: MaybeUninit::zeroed() };
         unsafe { match slot.tagged { Tagged::Data(_, word) => word as u8, Tagged::Empty => 9 } }",
        Some(0),
    ),
    // A write to a field, or to a part of one, keeps the other bytes. They need
    // not have a value.
    ("write", "let mut copy = copied!(WORDS as Narrow); copy.word = 9; byte!(copy[4])", Some(5)),
    (
        "part_write",
        "let mut copy = Message { words: WORDS }; copy.holder.word = 9; byte!(copy[5])",
        Some(6),
    ),
    (
        "part_write_after_start",
        "let mut copy = Start { byte: 1 }; copy.padded.b = 0x0807_0605; byte!(copy[4])",
        Some(5),
    ),
    (
        "part_write_read",
        "let mut start = Start { byte: 1 };
         start.padded.b = 0x0807_0605;
         unsafe { start.padded.b as u8 }",
        Some(5),
    ),
    (
        "whole_write",
        "let mut copy = Covered { words: WORDS };
         copy.padded = Padded { a: 1, b: 2 };
         byte!(copy[2])",
        None,
    ),
    (
        "whole_write_data",
        "let mut copy = Covered { words: WORDS };
         copy.padded = Padded { a: 1, b: 2 };
         byte!(copy[4])",
        Some(2),
    ),
];

#[test]
fn copies_of_unions_have_no_values_in_padding() {
    let definitions = format!("{DEFINITIONS}{BY_REFERENCE}");
    check_programs("union_copy", Machine::Default, &definitions, PROGRAMS);
}

#[test]
fn copies_of_unions_have_no_values_in_padding_under_tree_borrows() {
    let definitions = format!("{DEFINITIONS}{BY_POINTER}");
    check_programs("union_copy_tb", Machine::TreeBorrows, &definitions, PROGRAMS);
}
