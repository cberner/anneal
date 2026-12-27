// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The targets that a test runs on.

use anneal_mir_eval::{Program, TargetEndian, TargetLayout, with_target_layout};

use super::*;

const S390X: &str = "s390x-unknown-linux-gnu";
const POWERPC: &str = "powerpc-unknown-linux-gnu";
const X32: &str = "x86_64-unknown-linux-gnux32";
const I686: &str = "i686-unknown-linux-gnu";

/// A target for each data layout and byte order that capture admits.
pub(super) const TARGETS: &[&str] = &[X86_64, BIG_ENDIAN, S390X, ARMV7, POWERPC, X32, I686, MSP430];

/// The same for the targets with 64-bit pointers.
pub(super) const PTR64_TARGETS: &[&str] = &[X86_64, BIG_ENDIAN, S390X];

/// The same for the x86 targets.
pub(super) const X86_TARGETS: &[&str] = &[X86_64, X32, I686];

/// The same for the targets with NEON, but not for the big-endian one, which
/// numbers the lanes of a vector differently. The tests of NEON cover it.
pub(super) const NEON_TARGETS: &[&str] =
    &["aarch64-unknown-linux-gnu", "aarch64-unknown-linux-gnu_ilp32"];

/// A target of a program. Its layout is in effect while its test runs, so
/// `usize` values and pointers have its width.
#[derive(Clone, Copy)]
pub(super) struct Target {
    pub(super) name: &'static str,
    pub(super) endian: TargetEndian,
}

/// Run `test` on each target in `names`.
pub(super) fn on_targets(names: &[&'static str], test: impl Fn(Target)) {
    for name in names {
        // The output of a failed test names the target.
        println!("on {name}");
        let (layout, endian) = machine(name);
        with_target_layout(layout, || test(Target { name, endian }));
    }
}

/// The data layout and the byte order of the target `name`.
pub(super) fn machine(name: &str) -> (TargetLayout, TargetEndian) {
    let target: CaptureTarget = serde_json::from_value(json!(name)).unwrap();
    (target.layout(), target.byte_order().unwrap())
}

pub(super) fn on_each_target(test: impl Fn(Target)) {
    on_targets(TARGETS, test);
}

/// Size of `n` pointers.
pub(super) fn words(n: u64) -> u64 {
    TargetLayout::current().words(n).size
}

/// A struct of `size` words whose fields have the given offsets in words.
pub(super) fn word_struct(id: u32, size: u64, fields: &[(u64, Ty)]) -> Ty {
    let fields: Vec<_> = fields.iter().map(|(at, ty)| (words(*at), ty.clone())).collect();
    strukt(id, words(size), TargetLayout::current().pointer_align_log2, &fields)
}

impl Target {
    /// `x` with its bytes in the order in which the target stores it.
    pub(super) fn stored_u16(self, x: u16) -> [u8; 2] {
        match self.endian {
            TargetEndian::Little => x.to_le_bytes(),
            TargetEndian::Big => x.to_be_bytes(),
        }
    }

    /// The integer that the target reads from `bytes`.
    pub(super) fn read_u16(self, bytes: [u8; 2]) -> u16 {
        match self.endian {
            TargetEndian::Little => u16::from_le_bytes(bytes),
            TargetEndian::Big => u16::from_be_bytes(bytes),
        }
    }

    /// `program` as captured for this target.
    fn capture(self, mut program: Value) -> Value {
        program["target"] = json!(self.name);
        program["pointer_width_bits"] = json!(TargetLayout::current().pointer_bits);
        program
    }

    pub(super) fn load(self, program: Value) -> Program {
        let capture = self.capture(program).to_string();
        CaptureInput::from_json_str(&capture).unwrap().into_program()
    }

    /// Run the first body of `program`, compiled for this target.
    pub(super) fn run(
        self,
        program: Value,
        args: &[Val],
        mem: &[Allocation],
    ) -> (Got, Vec<Allocation>) {
        run_program(&self.capture(program), args, mem)
    }
}
