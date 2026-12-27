// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri, Lean `decide +kernel`, and opt-in `anneal-mir-eval` probes for
//! reads of a place inside a field of a union
//! (`Trusted.MirSemantics.readUnionPartV2`).
//!
//! Rust reads only the bytes of the place. So the read can be defined when the
//! field as a whole has no valid value, because another part of it has none. A
//! `match` on an enum in a union reads the tag and the fields that it binds,
//! and a mention of a place reads nothing. Each program makes a union in which
//! only some bytes have a value, and reads a place in it.

#![forbid(unsafe_code)]

use super::padding_probes::{Machine, check_byte_programs};

const DEFINITIONS: &str = "
    use core::mem::MaybeUninit;

    /// Byte 1 is padding.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Half { pub a: u8, pub b: u16 }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Pair { pub bytes: [u8; 2], pub word: u16 }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Flagged { pub flag: bool, pub byte: u8 }

    /// The tag is byte 0.
    #[derive(Clone, Copy)]
    #[repr(u8)]
    pub enum Tagged { Data(u8, u16), Empty }

    /// The tag is the byte of `flag`, and `Empty` is one of its niches.
    #[derive(Clone, Copy)]
    pub enum Niche { Data(Flagged), Empty }

    /// This enum has no tag.
    #[derive(Clone, Copy)]
    pub enum Single { Data(Half) }

    /// This enum has a tag, although it has one variant only.
    #[derive(Clone, Copy)]
    #[repr(u8)]
    pub enum Alone { Data(u8) = 1 }

    #[derive(Clone, Copy)]
    pub enum Void {}

    /// This enum has no value.
    #[derive(Clone, Copy)]
    pub enum Never { Data(u8, Void) }

    #[derive(Clone, Copy)]
    pub union OneVariant { pub raw: [u8; 2], pub alone: Alone, pub never: Never }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union Inner { pub raw: [u8; 4], pub word: u16 }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union Slot {
        pub start: u8,
        pub half: MaybeUninit<Half>,
        pub raw: [u8; 4],
        pub pair: Pair,
        pub flagged: Flagged,
        pub flags: [Flagged; 2],
        pub tagged: Tagged,
        pub niche: Niche,
        pub single: Single,
        pub inner: Inner,
    }

    /// The enum is at byte 4.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Later { pub head: [u8; 4], pub tagged: Tagged }

    /// `word` is at byte 3 and `last` at byte 5, which are not aligned.
    #[derive(Clone, Copy)]
    #[repr(C, packed)]
    pub struct Packed { pub head: [u8; 3], pub word: u16, pub last: u16 }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union Wide {
        pub halves: [Half; 2],
        pub later: Later,
        pub tags: [Tagged; 2],
        pub packed: Packed,
    }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Holder { pub byte: u8, pub slot: Slot }

    /// The fields of `slot` are not aligned.
    #[derive(Clone, Copy)]
    #[repr(C, packed)]
    pub struct PackedHolder { pub byte: u8, pub slot: Slot }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub enum Choice { Slot(u8, Slot), Empty }

    #[inline(never)]
    fn same(index: usize) -> usize { index }

    /// A union in which byte 0 has the value `a`, byte 1 has none, and bytes 2
    /// and 3 have the values 2 and 3.
    macro_rules! slot {
        ($a:literal) => { Slot { half: MaybeUninit::new(Half { a: $a, b: 0x0302 }) } };
    }

    /// The same, followed by four bytes in which byte 0 has the value `b`, byte
    /// 1 has none, and bytes 2 and 3 have the values 4 and 5.
    macro_rules! wide {
        ($a:literal, $b:literal) => {
            Wide { halves: [Half { a: $a, b: 0x0302 }, Half { a: $b, b: 0x0504 }] }
        };
    }
";

/// The name of a function, its body, and the `u8` that it returns, or `None` if
/// it has undefined behavior.
const PROGRAMS: &[(&str, &str, Option<u8>)] = &[
    ("first", "let slot = Slot { start: 7 }; slot.raw[0]", Some(7)),
    ("first_other", "let slot = Slot { start: 7 }; slot.raw[1]", None),
    ("element", "let slot = slot!(1); slot.raw[2]", Some(2)),
    ("element_uninit", "let slot = slot!(1); slot.raw[1]", None),
    ("index", "let slot = slot!(1); slot.raw[same(3)]", Some(3)),
    ("index_uninit", "let slot = slot!(1); slot.raw[same(1)]", None),
    ("from_end", "let slot = slot!(1); let [.., last] = slot.raw; last", Some(3)),
    ("subslice", "let slot = slot!(1); let [_, _, tail @ ..] = slot.raw; tail[1]", Some(3)),
    // This reads three bytes, and one of them has no value.
    ("subslice_uninit", "let slot = slot!(1); let [_, tail @ ..] = slot.raw; tail[1]", None),
    ("field", "let slot = slot!(1); slot.pair.word as u8", Some(2)),
    ("field_element", "let slot = slot!(1); slot.pair.bytes[0]", Some(1)),
    ("field_uninit", "let slot = slot!(1); slot.pair.bytes[1]", None),
    // Byte 0 is not valid for `flag`.
    ("other_invalid", "let slot = slot!(2); slot.flags[1].byte", Some(3)),
    ("inner", "let slot = slot!(1); slot.inner.raw[2]", Some(2)),
    ("inner_uninit", "let slot = slot!(1); slot.inner.raw[1]", None),
    ("in_struct", "let holder = Holder { byte: 9, slot: slot!(1) }; holder.slot.raw[2]", Some(2)),
    (
        "in_struct_uninit",
        "let holder = Holder { byte: 9, slot: slot!(1) }; holder.slot.raw[1]",
        None,
    ),
    ("in_array", "let slots = [slot!(1), slot!(4)]; slots[1].raw[0]", Some(4)),
    ("in_tuple", "let pair = (9u8, slot!(1)); pair.1.raw[2]", Some(2)),
    (
        "in_variant",
        "match Choice::Slot(9, slot!(1)) {
             Choice::Slot(_, Slot { raw: [_, _, byte, _] }) => byte,
             Choice::Empty => 9,
         }",
        Some(2),
    ),
    (
        "tagged",
        "let slot = slot!(0);
         match slot.tagged { Tagged::Data(_, word) => word as u8, Tagged::Empty => 9 }",
        Some(2),
    ),
    (
        "tagged_uninit",
        "let slot = slot!(0);
         match slot.tagged { Tagged::Data(byte, _) => byte, Tagged::Empty => 9 }",
        None,
    ),
    (
        "tagged_other",
        "let slot = slot!(1);
         match slot.tagged { Tagged::Data(byte, _) => byte, Tagged::Empty => 9 }",
        Some(9),
    ),
    (
        "tag_alone",
        "let slot = Slot { start: 1 }; matches!(slot.tagged, Tagged::Empty) as u8",
        Some(1),
    ),
    (
        "tag_invalid",
        "let slot = Slot { start: 2 }; matches!(slot.tagged, Tagged::Empty) as u8",
        None,
    ),
    (
        "niche",
        "let slot = Slot { start: 1 };
         match slot.niche { Niche::Data(Flagged { flag, .. }) => flag as u8, Niche::Empty => 9 }",
        Some(1),
    ),
    (
        "niche_alone",
        "let slot = Slot { start: 2 }; matches!(slot.niche, Niche::Empty) as u8",
        Some(1),
    ),
    (
        "single",
        "let slot = slot!(1); match slot.single { Single::Data(Half { b, .. }) => b as u8 }",
        Some(2),
    ),
    // The tag is byte 4 of the union, and byte 0 is another valid tag.
    (
        "later",
        "let wide = wide!(1, 0);
         match wide.later.tagged { Tagged::Data(_, word) => word as u8, Tagged::Empty => 9 }",
        Some(4),
    ),
    (
        "later_other",
        "let wide = wide!(0, 1);
         match wide.later.tagged { Tagged::Data(_, word) => word as u8, Tagged::Empty => 9 }",
        Some(9),
    ),
    (
        "later_invalid",
        "let wide = wide!(0, 2);
         match wide.later.tagged { Tagged::Data(_, word) => word as u8, Tagged::Empty => 9 }",
        None,
    ),
    (
        "later_element",
        "let wide = wide!(1, 0);
         match wide.tags[1] { Tagged::Data(_, word) => word as u8, Tagged::Empty => 9 }",
        Some(4),
    ),
    (
        "mention",
        "let slot = Slot { start: 2 }; let _ = slot.flagged; let _ = slot.raw[3]; 7",
        Some(7),
    ),
    ("in_memory", "let slot = slot!(1); let slot = &raw const slot; (*slot).raw[2]", Some(2)),
    ("in_memory_uninit", "let slot = slot!(1); let slot = &raw const slot; (*slot).raw[1]", None),
    (
        "tagged_in_memory",
        "let slot = slot!(0);
         let slot = &raw const slot;
         match (*slot).tagged { Tagged::Data(_, word) => word as u8, Tagged::Empty => 9 }",
        Some(2),
    ),
    (
        "tagged_in_memory_uninit",
        "let slot = slot!(0);
         let slot = &raw const slot;
         match (*slot).tagged { Tagged::Data(byte, _) => byte, Tagged::Empty => 9 }",
        None,
    ),
    (
        "later_in_memory",
        "let wide = wide!(1, 0);
         let wide = &raw const wide;
         match (*wide).later.tagged { Tagged::Data(_, word) => word as u8, Tagged::Empty => 9 }",
        Some(4),
    ),
    (
        "tagged_after_borrow",
        "let slot = slot!(0);
         let _borrow = &raw const slot;
         match slot.tagged { Tagged::Data(_, word) => word as u8, Tagged::Empty => 9 }",
        Some(2),
    ),
    (
        "in_packed",
        "let holder = PackedHolder { byte: 9, slot: slot!(1) }; holder.slot.pair.word as u8",
        Some(2),
    ),
    // `REFUSED_PROGRAMS` has the same programs with a tag of 7, and one that
    // reads `value.never`. So the model refuses these for the tag or the value,
    // and not for a type.
    (
        "right_tag",
        "let value = OneVariant { raw: [1, 5] }; let Alone::Data(byte) = value.alone; byte",
        Some(5),
    ),
    (
        "right_tag_in_memory",
        "let value = OneVariant { raw: [1, 5] };
         let value = &raw const value;
         let Alone::Data(byte) = (*value).alone;
         byte",
        Some(5),
    ),
    (
        "beside_no_value",
        "let value = OneVariant { raw: [5, 0] }; let _ = value.never; value.raw[0]",
        Some(5),
    ),
];

/// Programs with a place that its type does not align, which `anneal-mir-eval`
/// refuses.
const PACKED_PROGRAMS: &[(&str, &str, Option<u8>)] = &[
    ("packed", "let wide = wide!(1, 7); wide.packed.word as u8", Some(3)),
    ("packed_uninit", "let wide = wide!(1, 7); wide.packed.last as u8", None),
    (
        "packed_in_memory",
        "let wide = wide!(1, 7); let wide = &raw const wide; (*wide).packed.word as u8",
        Some(3),
    ),
    (
        "packed_write",
        "let mut wide = wide!(1, 7);
         let wide = &raw mut wide;
         (*wide).packed.word = 0x0906;
         (*wide).halves[1].a",
        Some(9),
    ),
    (
        "in_packed_in_memory",
        "let holder = PackedHolder { byte: 9, slot: slot!(1) };
         let holder = &raw const holder;
         (*holder).slot.pair.word as u8",
        Some(2),
    ),
];

/// The same with an enum in a packed struct. Under Tree Borrows, the model
/// reads the tag of an enum only if the enum is aligned.
const PACKED_ENUM_PROGRAMS: &[(&str, &str, Option<u8>)] = &[(
    "in_packed_tagged",
    "let holder = PackedHolder { byte: 1, slot: slot!(0) };
     let holder = &raw const holder;
     match (*holder).slot.tagged { Tagged::Data(_, word) => word as u8, Tagged::Empty => 9 }",
    Some(2),
)];

/// Programs that Rust defines and the model refuses. A `let` with the only
/// variant of an enum reads no tag, but the model does.
const REFUSED_PROGRAMS: &[(&str, &str, Option<u8>)] = &[
    (
        "invalid_tag",
        "let value = OneVariant { raw: [7, 5] }; let Alone::Data(byte) = value.alone; byte",
        Some(5),
    ),
    (
        "invalid_tag_in_memory",
        "let value = OneVariant { raw: [7, 5] };
         let value = &raw const value;
         let Alone::Data(byte) = (*value).alone;
         byte",
        Some(5),
    ),
    (
        "no_value",
        "let value = OneVariant { raw: [5, 0] }; let Never::Data(byte, _) = value.never; byte",
        Some(5),
    ),
];

fn check(name: &str, machine: Machine, programs: &[&[(&str, &str, Option<u8>)]]) {
    let mut src = DEFINITIONS.to_owned();
    let programs = programs.concat();
    for (id, body, _) in &programs {
        src.push_str(&format!("\n    pub fn {id}() -> u8 {{ unsafe {{ {body} }} }}\n"));
    }
    let results: Vec<_> = programs.iter().map(|program| (program.0, program.2)).collect();
    check_byte_programs(name, machine, &src, &results);
}

#[test]
fn reads_of_a_place_in_a_union_read_only_its_bytes() {
    check("union_part", Machine::Default, &[PROGRAMS]);
}

#[test]
fn reads_of_a_packed_place_in_a_union_read_only_its_bytes() {
    let programs = &[PACKED_PROGRAMS, PACKED_ENUM_PROGRAMS];
    check("union_part_packed", Machine::KernelOnly, programs);
}

#[test]
fn reads_that_go_into_an_enum_without_the_right_tag_are_refused() {
    check("union_part_refused", Machine::Refused, &[REFUSED_PROGRAMS]);
}

#[test]
fn reads_of_a_place_in_a_union_read_only_its_bytes_under_tree_borrows() {
    check("union_part_tb", Machine::TreeBorrows, &[PROGRAMS, PACKED_PROGRAMS]);
}
