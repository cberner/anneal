// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri, Lean `decide +kernel`, and opt-in `anneal-mir-eval` probes for a
//! read of a field of an enum whose variant has changed since the test of its
//! tag (`Trusted.MirSemantics.projectMemoryPlaceV2`).
//!
//! For a `match`, MIR tests the tag, runs the guard, and then binds the fields.
//! Rust reads no tag in the last step. In these programs, the guard writes
//! another value to the enum. The borrow checker refuses that. But a program
//! can give a borrow a lifetime that is too long, even in safe code, and then
//! the borrow checker does not see the write. Under Tree Borrows, these
//! programs have no undefined behavior.

#![forbid(unsafe_code)]

use super::padding_probes::{Machine, check_byte_programs};

const DEFINITIONS: &str = "
    use core::{marker::PhantomData, mem::transmute};

    pub enum Two { A(u8), B(u8) }

    /// With an argument of this type, `rustc` takes `'b: 'a` for granted.
    pub struct Outlives<'a, 'b: 'a>(PhantomData<&'a ()>, PhantomData<&'b ()>);

    fn longer<'a, 'b, T>(_: Outlives<'a, 'b>, value: &'b mut T, _: &()) -> &'a mut T { value }

    /// `rustc` accepts this function by mistake (rust-lang/rust#25860).
    fn forever<T: 'static>(value: &mut T) -> &'static mut T {
        let longer: fn(Outlives<'static, 'static>, &mut T, &()) -> &'static mut T = longer;
        longer(Outlives(PhantomData, PhantomData), value, &())
    }

    fn same(value: &mut Two) -> &mut Two { value }

    /// The same with `unsafe`.
    fn forever_by_transmute(value: &mut Two) -> &'static mut Two {
        let same: fn(&mut Two) -> &mut Two = same;
        let longer: fn(&mut Two) -> &'static mut Two = unsafe { transmute(same) };
        longer(value)
    }
";

/// The name of a function, its body, and the `u8` that it returns. The guard
/// writes the other variant.
const OTHER_VARIANT: &[(&str, &str, Option<u8>)] = &[
    (
        "other_variant",
        "let mut two = Two::A(1);
         let r = forever(&mut two);
         match two { Two::A(x) if { *r = Two::B(5); true } => x, _ => 9 }",
        Some(5),
    ),
    (
        "other_variant_by_transmute",
        "let mut two = Two::A(1);
         let r = forever_by_transmute(&mut two);
         match two { Two::A(x) if { *r = Two::B(5); true } => x, _ => 9 }",
        Some(5),
    ),
    // MIR has one test of the tag for both arms.
    (
        "other_variant_for_the_next_arm",
        "let mut two = Two::A(1);
         let r = forever(&mut two);
         match two { Two::A(_) if { *r = Two::B(5); false } => 8, Two::A(x) => x, _ => 9 }",
        Some(5),
    ),
    (
        "other_variant_in_an_option",
        "let mut two = Some(Two::A(1));
         let r = forever(&mut two);
         match two { Some(Two::A(x)) if { *r = Some(Two::B(5)); true } => x, _ => 9 }",
        Some(5),
    ),
];

/// The same programs with a guard that writes the same variant.
const SAME_VARIANT: &[(&str, &str, Option<u8>)] = &[
    (
        "same_variant",
        "let mut two = Two::A(1);
         let r = forever(&mut two);
         match two { Two::A(x) if { *r = Two::A(5); true } => x, _ => 9 }",
        Some(5),
    ),
    (
        "same_variant_by_transmute",
        "let mut two = Two::A(1);
         let r = forever_by_transmute(&mut two);
         match two { Two::A(x) if { *r = Two::A(5); true } => x, _ => 9 }",
        Some(5),
    ),
    (
        "same_variant_for_the_next_arm",
        "let mut two = Two::A(1);
         let r = forever(&mut two);
         match two { Two::A(_) if { *r = Two::A(5); false } => 8, Two::A(x) => x, _ => 9 }",
        Some(5),
    ),
    (
        "same_variant_in_an_option",
        "let mut two = Some(Two::A(1));
         let r = forever(&mut two);
         match two { Some(Two::A(x)) if { *r = Some(Two::A(5)); true } => x, _ => 9 }",
        Some(5),
    ),
];

fn check(name: &str, machine: Machine, programs: &[(&str, &str, Option<u8>)]) {
    let mut src = DEFINITIONS.to_owned();
    for (id, body, _) in programs {
        src.push_str(&format!("\n    pub fn {id}() -> u8 {{ {body} }}\n"));
    }
    let results: Vec<_> = programs.iter().map(|program| (program.0, program.2)).collect();
    check_byte_programs(name, machine, &src, &results);
}

#[test]
fn a_read_of_a_variant_that_a_guard_replaced_is_refused() {
    check("changed_variant", Machine::Refused, OTHER_VARIANT);
}

#[test]
fn a_guard_can_write_the_variant_that_the_match_reads() {
    check("kept_variant", Machine::Default, SAME_VARIANT);
}
