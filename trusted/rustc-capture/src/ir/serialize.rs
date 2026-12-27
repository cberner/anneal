// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use serde::ser::SerializeSeq;
use serde::{Serialize, Serializer};

use super::body::{Block, Body, X86Requirement};
use super::ref_sources::check_ref_sources;
use super::terminators::{CoreCallOp, UnwindAction};
use super::rvalues::{AliasingMode, Operand};
use super::target_layout::TargetLayout;
use super::terminators::{CallVia, Terminator, VTableDesc, check_call_via_callee};
use super::types::{Mutability, Ty, check_rec_tys};

/// Every entry reaching a byte Arc must exclude writable peers all
/// the way down. A raw pointer or mutable reference could alias
/// ArcInner through a sibling call. Propagate both properties to callers
/// over resolved program indices. A common pure leaf does not connect two
/// independent entry points. For indirect calls include every possible
/// target under the ABI and arity checks in evalCallIndirectTb, even if
/// the function pointer arrives from the caller.
fn check_byte_arc_calls(bodies: &[Body], vtables: &[VTableDesc]) -> Result<(), String> {
    let mut arcs = vec![false; bodies.len()];
    for (id, body) in bodies.iter().enumerate() {
        let mut dormant = false;
        body.for_each_body_ty(&mut |ty| {
            dormant |= ty.has_inactive_payload();
            ty.for_each_nested(&mut |t| arcs[id] |= t.is_byte_arc());
        });
        // Also check types mentioned in operands, projected places
        // and constants, not just the list of local declarations.
        if dormant && (body.is_external || body.is_unsafe
            || !super::body::byte_arc_constructor(&body.local_tys, body.arg_count, &body.blocks))
        {
            return Err("inactive variant storage outside a move constructor".into());
        }
    }
    if !arcs.contains(&true) {
        return Ok(());
    }
    let mut writes = vec![false; bodies.len()];
    let mut callers = vec![Vec::new(); bodies.len()];
    for (id, body) in bodies.iter().enumerate() {
        writes[id] = body.is_external;
        // A terminal copy constructs fresh storage. A bound query
        // reads a borrowed owner and never transfers a vector.
        // All other types still contribute to the transitive check.
        let fresh = super::body::byte_arc_copy(&body.local_tys, body.arg_count, &body.blocks);
        let query = super::body::byte_arc_bound_types(&body.local_tys);
        body.for_each_body_ty(&mut |ty| {
            writes[id] |= !(ty.byte_arc_peer_ok()
                || fresh && ty.is_byte_vec()
                || query && ty.byte_arc_bound_peer());
        });
        for block in &body.blocks {
            match &block.terminator {
                Terminator::CallVia { via: CallVia::ChainNext { inserted }, callee, .. } => {
                    callers[*callee].push(id);
                    callers[*inserted].push(id);
                }
                Terminator::Call { callee, .. }
                | Terminator::CallNe { eq_callee: callee, .. }
                | Terminator::CallVia { callee, .. } => callers[*callee].push(id),
                Terminator::CallIndirect { abi, args, .. } => {
                    for (callee, target) in bodies.iter().enumerate() {
                        if target.abi == *abi && target.arg_count == args.len() {
                            callers[callee].push(id);
                        }
                    }
                }
                Terminator::VtableCall { trait_id, slot_idx, .. } => {
                    for vt in vtables.iter().filter(|vt| vt.trait_id == *trait_id) {
                        for entry in vt.methods.iter().filter(|m| m.slot_idx == *slot_idx) {
                            callers[entry.callee].push(id);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    // Only a directly selected root can update a strong count. No
    // possibly compatible direct or indirect caller may reach this
    // special case with additional live aliases.
    for (id, body) in bodies.iter().enumerate() {
        if !callers[id].is_empty()
            && super::body::byte_arc_copy(&body.local_tys, body.arg_count, &body.blocks)
        {
            return Err("Arc<[u8]> fresh byte copy requires a standalone entry".into());
        }
        if !callers[id].is_empty() && body.local_tys.iter().any(Ty::has_inactive_payload) {
            return Err("a variant move constructor requires a standalone entry".into());
        }
        if !callers[id].is_empty() && super::body::byte_arc_bound_types(&body.local_tys) {
            return Err("borrowed page bounds require a standalone entry".into());
        }
        if !callers[id].is_empty() && body.blocks.iter().any(|b| matches!(b.terminator,
            Terminator::CoreCall { op: CoreCallOp::ArcCloneBytes, .. }))
        {
            return Err("Arc<[u8]> wrapper clone requires a standalone entry".into());
        }
    }
    for flags in [&mut arcs, &mut writes] {
        let mut pending: Vec<_> = (0..bodies.len()).filter(|&id| flags[id]).collect();
        while let Some(id) = pending.pop() {
            for &caller in &callers[id] {
                if !flags[caller] {
                    flags[caller] = true;
                    pending.push(caller);
                }
            }
        }
    }
    if let Some(id) = (0..bodies.len()).find(|&id| arcs[id] && writes[id]) {
        return Err(format!(
            "body `{}` combines Arc<[u8]> with a potentially writable or raw alias in its call graph",
            bodies[id].identity
        ));
    }
    Ok(())
}

fn ends_in_bool(block: &Block, local: u32, value: bool) -> bool {
    use super::rvalues::{Rvalue, Statement};
    use super::types::ConstLit;
    matches!(block.statements.last(), Some(Statement::Assign {
        local: dest,
        value: Rvalue::Use {
            operand: Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits } },
            ..
        },
    }) if *dest == local && *bits == u128::from(value))
}

// Whether every edge into `arm` is the branch for `!cfg` of a switch on a
// local that was just assigned the literal `cfg`. In a block expression,
// rustc can materialize the macro's constant true result in a separate
// block. That block is ignored if it requires a literal false to branch
// as true. A detector call is dead behind a literal true.
pub(super) fn dead_cfg_arm(blocks: &[Block], arm: usize, cfg: bool) -> bool {
    let Ok(id) = u32::try_from(arm) else { return false };
    if id == 0 || !blocks.iter().any(|bb| reaches(&bb.terminator, id)) {
        return false;
    }
    blocks.iter().all(|pred| {
        if !reaches(&pred.terminator, id) {
            return true;
        }
        matches!(&pred.terminator, Terminator::SwitchInt {
            operand: Operand::Move { local } | Operand::Copy { local }, targets, otherwise
        } if matches!(&targets[..], [(0, no)] if no != otherwise
                && *(if cfg { no } else { otherwise }) == id)
            && ends_in_bool(pred, *local, cfg))
    })
}

impl Body {
    pub(crate) fn calls_feature_stub(&self, feature_stubs: &BTreeSet<usize>) -> bool {
        self.blocks.iter().enumerate().any(|(idx, block)| {
            matches!(block.terminator, Terminator::Call { callee, .. }
                if feature_stubs.contains(&callee))
                // A disabled cfg!(target_feature) can leave the call in MIR.
                // All incoming edges must take a literal false as true.
                && !dead_cfg_arm(&self.blocks, idx, false)
        })
    }
}

// A backend can be reached only on the true edge of the detector's bool
// switch. Check *every* incoming edge, including unwind and back edges.
// The macro also tests cfg!(target_feature) first. In a baseline build
// rustc emits a literal false before a second switch to the same backend.
// "When the feature is known to be enabled at compile time"
// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/arch/x86.rs#L25-L26
fn guarded_backend(body: &Body, target: usize, feature: X86Requirement) -> bool {
    use super::rvalues::Statement;
    let Ok(target) = u32::try_from(target) else { return false };
    if target == 0 {
        return false;
    }
    body.blocks.iter().enumerate().all(|(idx, pred)| {
        if !reaches(&pred.terminator, target) {
            return true;
        }
        let Terminator::SwitchInt { operand, targets, otherwise } = &pred.terminator else {
            return false;
        };
        let (Operand::Move { local } | Operand::Copy { local }) = operand else {
            return false;
        };
        if *otherwise != target || !matches!(&targets[..], [(0, no)] if *no != target) {
            return false;
        }
        if ends_in_bool(pred, *local, false) {
            return true;
        }
        let Ok(idx) = u32::try_from(idx) else { return false };
        let unchanged = pred.statements.iter().all(|stmt| {
            matches!(stmt, Statement::StorageDead { local: dead } if dead != local)
        });
        idx != 0 && unchanged && body.blocks.iter().enumerate().all(|(i, source)| {
            !reaches(&source.terminator, idx)
            || (matches!(source.terminator, Terminator::Goto { .. })
                && dead_cfg_arm(&body.blocks, i, false))
            || matches!(&source.terminator,
                Terminator::CoreCall {
                    op: CoreCallOp::X86Detect { avx512f },
                    args, dst, target: Some(next), unwind
                } if *next == idx && args.is_empty()
                    && dst.local == *local && dst.projection.is_empty()
                    && !matches!(unwind, UnwindAction::Cleanup { .. })
                    && *avx512f == (feature == X86Requirement::Avx512f))
        })
    })
}

pub(super) fn reaches(term: &Terminator, dest: u32) -> bool {
    let cleanup = |u: &UnwindAction| matches!(u, UnwindAction::Cleanup { block } if *block == dest);
    match term {
        Terminator::Goto { block } => *block == dest,
        Terminator::SwitchInt { targets, otherwise, .. } =>
            *otherwise == dest || targets.iter().any(|(_, b)| *b == dest),
        Terminator::Assert { target, unwind, .. } | Terminator::Drop { target, unwind, .. } =>
            *target == dest || cleanup(unwind),
        Terminator::CoreCall { target, unwind, .. }
        | Terminator::Call { target, unwind, .. }
        | Terminator::CallNe { target, unwind, .. }
        | Terminator::CallVia { target, unwind, .. }
        | Terminator::VtableCall { target, unwind, .. }
        | Terminator::CallIndirect { target, unwind, .. }
        | Terminator::SysrootCall { target, unwind, .. }
        | Terminator::OsSync { target, unwind, .. } =>
            *target == Some(dest) || cleanup(unwind),
        Terminator::Ret | Terminator::Unreachable | Terminator::UnwindResume => false,
        Terminator::Unsupported => true,
    }
}

pub(super) fn serialize_u128_decimal<S: Serializer>(val: &u128, serializer: S) -> Result<S::Ok, S::Error> {
    serializer.serialize_str(&val.to_string())
}

pub(super) fn serialize_u128_slice_decimal<S: Serializer>(
    vals: &[u128],
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let mut seq = serializer.serialize_seq(Some(vals.len()))?;
    for val in vals {
        seq.serialize_element(&val.to_string())?;
    }
    seq.end()
}

pub(super) fn serialize_switch_targets_decimal<S: Serializer>(
    targets: &[(u128, u32)],
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let mut seq = serializer.serialize_seq(Some(targets.len()))?;
    for (val, block) in targets {
        seq.serialize_element(&(val.to_string(), *block))?;
    }
    seq.end()
}

pub(super) fn serialize_boxed_ty<S: Serializer>(val: &Ty, serializer: S) -> Result<S::Ok, S::Error> {
    let v = serde_json::to_value(val).map_err(serde::ser::Error::custom)?;
    v.serialize(serializer)
}

pub(super) fn serialize_ty_slice<S: Serializer>(vals: &[Ty], serializer: S) -> Result<S::Ok, S::Error> {
    let mut seq = serializer.serialize_seq(Some(vals.len()))?;
    for val in vals {
        let v = serde_json::to_value(val).map_err(serde::ser::Error::custom)?;
        seq.serialize_element(&v)?;
    }
    seq.end()
}

/// Compilation crate type explicitly authorized for capture.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CrateType {
    #[default]
    Lib,
    Bin,
}

impl CrateType {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Lib => "lib",
            Self::Bin => "bin",
        }
    }
}

/// Panic unwinding strategy explicitly configured for capture.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PanicStrategy {
    #[default]
    Unwind,
    Abort,
}

impl PanicStrategy {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Unwind => "unwind",
            Self::Abort => "abort",
        }
    }
}

/// Closed set of Rust targets that capture admits.
///
/// Each variant maps to one `Trusted.MirAst.CaptureTarget` constructor, whose
/// documentation compares the data layout, ABI, and target features of the
/// targets. `capture::driver::check_session_target` checks the compiler
/// session against [`Self::arch`], [`Self::os`], [`Self::env`] and
/// [`Self::data_layout`], so this name always describes the code that was
/// captured.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CaptureTarget {
    X86_64UnknownLinuxGnu,
    Aarch64UnknownLinuxGnu,
    X86_64UnknownLinuxMusl,
    X86_64PcWindowsMsvc,
    Riscv64gcUnknownLinuxGnu,
    X86_64AppleDarwin,
    Aarch64LinuxAndroid,
    Aarch64AppleDarwin,
    Aarch64PcWindowsMsvc,
    Aarch64BeUnknownLinuxGnu,
    Aarch64UnknownNoneSoftfloat,
    Armv7UnknownLinuxGnueabihf,
    S390xUnknownLinuxGnu,
    PowerpcUnknownLinuxGnu,
    Thumbv6mNoneEabi,
    Wasm32UnknownUnknown,
    Msp430NoneElf,
    I686UnknownLinuxGnu,
    X86_64UnknownLinuxGnux32,
    Aarch64UnknownLinuxGnuIlp32,
}

impl CaptureTarget {
    pub const ALL: [Self; 20] = [
        Self::X86_64UnknownLinuxGnu,
        Self::Aarch64UnknownLinuxGnu,
        Self::X86_64UnknownLinuxMusl,
        Self::X86_64PcWindowsMsvc,
        Self::Riscv64gcUnknownLinuxGnu,
        Self::X86_64AppleDarwin,
        Self::Aarch64LinuxAndroid,
        Self::Aarch64AppleDarwin,
        Self::Aarch64PcWindowsMsvc,
        Self::Aarch64BeUnknownLinuxGnu,
        Self::Aarch64UnknownNoneSoftfloat,
        Self::Armv7UnknownLinuxGnueabihf,
        Self::S390xUnknownLinuxGnu,
        Self::PowerpcUnknownLinuxGnu,
        Self::Thumbv6mNoneEabi,
        Self::Wasm32UnknownUnknown,
        Self::Msp430NoneElf,
        Self::I686UnknownLinuxGnu,
        Self::X86_64UnknownLinuxGnux32,
        Self::Aarch64UnknownLinuxGnuIlp32,
    ];

    /// The `rustc` target triple.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64UnknownLinuxGnu => "x86_64-unknown-linux-gnu",
            Self::Aarch64UnknownLinuxGnu => "aarch64-unknown-linux-gnu",
            Self::X86_64UnknownLinuxMusl => "x86_64-unknown-linux-musl",
            Self::X86_64PcWindowsMsvc => "x86_64-pc-windows-msvc",
            Self::Riscv64gcUnknownLinuxGnu => "riscv64gc-unknown-linux-gnu",
            Self::X86_64AppleDarwin => "x86_64-apple-darwin",
            Self::Aarch64LinuxAndroid => "aarch64-linux-android",
            Self::Aarch64AppleDarwin => "aarch64-apple-darwin",
            Self::Aarch64PcWindowsMsvc => "aarch64-pc-windows-msvc",
            Self::Aarch64BeUnknownLinuxGnu => "aarch64_be-unknown-linux-gnu",
            Self::Aarch64UnknownNoneSoftfloat => "aarch64-unknown-none-softfloat",
            Self::Armv7UnknownLinuxGnueabihf => "armv7-unknown-linux-gnueabihf",
            Self::S390xUnknownLinuxGnu => "s390x-unknown-linux-gnu",
            Self::PowerpcUnknownLinuxGnu => "powerpc-unknown-linux-gnu",
            Self::Thumbv6mNoneEabi => "thumbv6m-none-eabi",
            Self::Wasm32UnknownUnknown => "wasm32-unknown-unknown",
            Self::Msp430NoneElf => "msp430-none-elf",
            Self::I686UnknownLinuxGnu => "i686-unknown-linux-gnu",
            Self::X86_64UnknownLinuxGnux32 => "x86_64-unknown-linux-gnux32",
            Self::Aarch64UnknownLinuxGnuIlp32 => "aarch64-unknown-linux-gnu_ilp32",
        }
    }

    /// The admitted target with exactly this triple, if any.
    pub fn parse(triple: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|target| target.as_str() == triple)
    }

    /// The `Trusted.MirAst.CaptureTarget` constructor.
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            Self::X86_64UnknownLinuxGnu => "x86_64UnknownLinuxGnu",
            Self::Aarch64UnknownLinuxGnu => "aarch64UnknownLinuxGnu",
            Self::X86_64UnknownLinuxMusl => "x86_64UnknownLinuxMusl",
            Self::X86_64PcWindowsMsvc => "x86_64PcWindowsMsvc",
            Self::Riscv64gcUnknownLinuxGnu => "riscv64gcUnknownLinuxGnu",
            Self::X86_64AppleDarwin => "x86_64AppleDarwin",
            Self::Aarch64LinuxAndroid => "aarch64LinuxAndroid",
            Self::Aarch64AppleDarwin => "aarch64AppleDarwin",
            Self::Aarch64PcWindowsMsvc => "aarch64PcWindowsMsvc",
            Self::Aarch64BeUnknownLinuxGnu => "aarch64BeUnknownLinuxGnu",
            Self::Aarch64UnknownNoneSoftfloat => "aarch64UnknownNoneSoftfloat",
            Self::Armv7UnknownLinuxGnueabihf => "armv7UnknownLinuxGnueabihf",
            Self::S390xUnknownLinuxGnu => "s390xUnknownLinuxGnu",
            Self::PowerpcUnknownLinuxGnu => "powerpcUnknownLinuxGnu",
            Self::Thumbv6mNoneEabi => "thumbv6mNoneEabi",
            Self::Wasm32UnknownUnknown => "wasm32UnknownUnknown",
            Self::Msp430NoneElf => "msp430NoneElf",
            Self::I686UnknownLinuxGnu => "i686UnknownLinuxGnu",
            Self::X86_64UnknownLinuxGnux32 => "x86_64UnknownLinuxGnux32",
            Self::Aarch64UnknownLinuxGnuIlp32 => "aarch64UnknownLinuxGnuIlp32",
        }
    }

    /// The instances that describe the machine of this target where the default
    /// ones at the end of `Trusted.MirSemantics.Boundary` do not.
    pub const fn lean_instances(self) -> &'static [&'static str] {
        match self {
            Self::X86_64UnknownLinuxGnu => &[],
            Self::Aarch64UnknownLinuxGnu => &[],
            Self::X86_64UnknownLinuxMusl => &[],
            Self::X86_64PcWindowsMsvc => &[],
            Self::Riscv64gcUnknownLinuxGnu => &[],
            Self::X86_64AppleDarwin => &[],
            Self::Aarch64LinuxAndroid => &[],
            Self::Aarch64AppleDarwin => &[],
            Self::Aarch64PcWindowsMsvc => &[],
            Self::Aarch64BeUnknownLinuxGnu => &["Trusted.MirSemantics.bigEndian"],
            Self::Aarch64UnknownNoneSoftfloat => &[],
            Self::Armv7UnknownLinuxGnueabihf => &["Trusted.MirAst.arm32Layout"],
            Self::S390xUnknownLinuxGnu => {
                &["Trusted.MirSemantics.bigEndian", "Trusted.MirAst.s390xLayout"]
            }
            Self::PowerpcUnknownLinuxGnu => {
                &["Trusted.MirSemantics.bigEndian", "Trusted.MirAst.arm32Layout"]
            }
            Self::Thumbv6mNoneEabi => &["Trusted.MirAst.arm32Layout"],
            Self::Wasm32UnknownUnknown => &["Trusted.MirAst.ilp32Layout"],
            Self::Msp430NoneElf => &["Trusted.MirAst.msp430Layout"],
            Self::I686UnknownLinuxGnu => &["Trusted.MirAst.i686Layout"],
            Self::X86_64UnknownLinuxGnux32 => &["Trusted.MirAst.ilp32Layout"],
            Self::Aarch64UnknownLinuxGnuIlp32 => &["Trusted.MirAst.ilp32Layout"],
        }
    }

    /// The value of `cfg(target_arch)`.
    pub const fn arch(self) -> &'static str {
        match self {
            Self::X86_64UnknownLinuxGnu => "x86_64",
            Self::Aarch64UnknownLinuxGnu => "aarch64",
            Self::X86_64UnknownLinuxMusl => "x86_64",
            Self::X86_64PcWindowsMsvc => "x86_64",
            Self::Riscv64gcUnknownLinuxGnu => "riscv64",
            Self::X86_64AppleDarwin => "x86_64",
            Self::Aarch64LinuxAndroid => "aarch64",
            Self::Aarch64AppleDarwin => "aarch64",
            Self::Aarch64PcWindowsMsvc => "aarch64",
            Self::Aarch64BeUnknownLinuxGnu => "aarch64",
            Self::Aarch64UnknownNoneSoftfloat => "aarch64",
            Self::Armv7UnknownLinuxGnueabihf => "arm",
            Self::S390xUnknownLinuxGnu => "s390x",
            Self::PowerpcUnknownLinuxGnu => "powerpc",
            Self::Thumbv6mNoneEabi => "arm",
            Self::Wasm32UnknownUnknown => "wasm32",
            Self::Msp430NoneElf => "msp430",
            Self::I686UnknownLinuxGnu => "x86",
            Self::X86_64UnknownLinuxGnux32 => "x86_64",
            Self::Aarch64UnknownLinuxGnuIlp32 => "aarch64",
        }
    }

    /// The value of `cfg(target_os)`.
    pub const fn os(self) -> &'static str {
        match self {
            Self::X86_64UnknownLinuxGnu => "linux",
            Self::Aarch64UnknownLinuxGnu => "linux",
            Self::X86_64UnknownLinuxMusl => "linux",
            Self::X86_64PcWindowsMsvc => "windows",
            Self::Riscv64gcUnknownLinuxGnu => "linux",
            Self::X86_64AppleDarwin => "macos",
            Self::Aarch64LinuxAndroid => "android",
            Self::Aarch64AppleDarwin => "macos",
            Self::Aarch64PcWindowsMsvc => "windows",
            Self::Aarch64BeUnknownLinuxGnu => "linux",
            Self::Aarch64UnknownNoneSoftfloat => "none",
            Self::Armv7UnknownLinuxGnueabihf => "linux",
            Self::S390xUnknownLinuxGnu => "linux",
            Self::PowerpcUnknownLinuxGnu => "linux",
            Self::Thumbv6mNoneEabi => "none",
            Self::Wasm32UnknownUnknown => "unknown",
            Self::Msp430NoneElf => "none",
            Self::I686UnknownLinuxGnu => "linux",
            Self::X86_64UnknownLinuxGnux32 => "linux",
            Self::Aarch64UnknownLinuxGnuIlp32 => "linux",
        }
    }

    /// The value of `cfg(target_env)`, or `""` when the target sets none.
    pub const fn env(self) -> &'static str {
        match self {
            Self::X86_64UnknownLinuxGnu => "gnu",
            Self::Aarch64UnknownLinuxGnu => "gnu",
            Self::X86_64UnknownLinuxMusl => "musl",
            Self::X86_64PcWindowsMsvc => "msvc",
            Self::Riscv64gcUnknownLinuxGnu => "gnu",
            Self::X86_64AppleDarwin => "",
            Self::Aarch64LinuxAndroid => "",
            Self::Aarch64AppleDarwin => "",
            Self::Aarch64PcWindowsMsvc => "msvc",
            Self::Aarch64BeUnknownLinuxGnu => "gnu",
            Self::Aarch64UnknownNoneSoftfloat => "",
            Self::Armv7UnknownLinuxGnueabihf => "gnu",
            Self::S390xUnknownLinuxGnu => "gnu",
            Self::PowerpcUnknownLinuxGnu => "gnu",
            Self::Thumbv6mNoneEabi => "",
            Self::Wasm32UnknownUnknown => "",
            Self::Msp430NoneElf => "",
            Self::I686UnknownLinuxGnu => "gnu",
            Self::X86_64UnknownLinuxGnux32 => "gnu",
            Self::Aarch64UnknownLinuxGnuIlp32 => "gnu",
        }
    }

    /// The `cfg_abi` of the pinned target specification.
    pub const fn abi(self) -> &'static str {
        match self {
            Self::X86_64UnknownLinuxGnu => "",
            Self::Aarch64UnknownLinuxGnu => "",
            Self::X86_64UnknownLinuxMusl => "",
            Self::X86_64PcWindowsMsvc => "",
            Self::Riscv64gcUnknownLinuxGnu => "",
            Self::X86_64AppleDarwin => "",
            Self::Aarch64LinuxAndroid => "",
            Self::Aarch64AppleDarwin => "",
            Self::Aarch64PcWindowsMsvc => "",
            Self::Aarch64BeUnknownLinuxGnu => "",
            Self::Aarch64UnknownNoneSoftfloat => "softfloat",
            Self::Armv7UnknownLinuxGnueabihf => "eabihf",
            Self::S390xUnknownLinuxGnu => "",
            Self::PowerpcUnknownLinuxGnu => "",
            Self::Thumbv6mNoneEabi => "eabi",
            Self::Wasm32UnknownUnknown => "",
            Self::Msp430NoneElf => "",
            Self::I686UnknownLinuxGnu => "",
            Self::X86_64UnknownLinuxGnux32 => "x32",
            Self::Aarch64UnknownLinuxGnuIlp32 => "ilp32",
        }
    }

    /// The CPU features of an x86 target without any `-Ctarget-feature`, or
    /// `None` for another architecture.
    ///
    /// The compiler starts from "which of the known target features are enabled
    /// in the 'base' target machine". The specification describes that machine
    /// with `cpu` and `features`, and with the pinned LLVM those are exactly
    /// the ones listed here. The target requires them of every processor, so
    /// no capture for it records them.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/target_features.rs#L237-L238
    pub const fn x86_baseline(self) -> Option<&'static [&'static str]> {
        match self {
            // `base.cpu = "x86-64".into();`
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/x86_64_unknown_linux_gnu.rs#L7
            Self::X86_64UnknownLinuxGnu => Some(&["fxsr", "sse", "sse2", "x87"]),
            Self::Aarch64UnknownLinuxGnu => None,
            // `base.cpu = "x86-64".into();`
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/x86_64_unknown_linux_musl.rs#L7
            Self::X86_64UnknownLinuxMusl => Some(&["fxsr", "sse", "sse2", "x87"]),
            // `base.cpu = "x86-64".into();` and
            // `base.features = "+cmpxchg16b,+sse3,+lahfsahf".into();`
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/x86_64_pc_windows_msvc.rs#L5-L6
            Self::X86_64PcWindowsMsvc => {
                Some(&["cmpxchg16b", "fxsr", "lahfsahf", "sse", "sse2", "sse3", "x87"])
            }
            Self::Riscv64gcUnknownLinuxGnu => None,
            // `Self::X86_64 => "penryn",`
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/base/apple/mod.rs#L63-L67
            Self::X86_64AppleDarwin => Some(&[
                "cmpxchg16b",
                "fxsr",
                "lahfsahf",
                "sse",
                "sse2",
                "sse3",
                "sse4.1",
                "ssse3",
                "x87",
            ]),
            Self::Aarch64LinuxAndroid => None,
            Self::Aarch64AppleDarwin => None,
            Self::Aarch64PcWindowsMsvc => None,
            Self::Aarch64BeUnknownLinuxGnu => None,
            Self::Aarch64UnknownNoneSoftfloat => None,
            Self::Armv7UnknownLinuxGnueabihf => None,
            Self::S390xUnknownLinuxGnu => None,
            Self::PowerpcUnknownLinuxGnu => None,
            Self::Thumbv6mNoneEabi => None,
            Self::Wasm32UnknownUnknown => None,
            Self::Msp430NoneElf => None,
            // `base.cpu = "pentium4".into();`
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/i686_unknown_linux_gnu.rs#L20
            Self::I686UnknownLinuxGnu => Some(&["fxsr", "sse", "sse2", "x87"]),
            // `base.cpu = "x86-64".into();`
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/x86_64_unknown_linux_gnux32.rs#L7
            Self::X86_64UnknownLinuxGnux32 => Some(&["fxsr", "sse", "sse2", "x87"]),
            Self::Aarch64UnknownLinuxGnuIlp32 => None,
        }
    }

    /// Pointer width and alignments, as in
    /// `Trusted.MirAst.CaptureTarget.layoutProfile`.
    pub const fn layout(self) -> TargetLayout {
        match self {
            Self::X86_64UnknownLinuxGnu => TargetLayout::LP64,
            Self::Aarch64UnknownLinuxGnu => TargetLayout::LP64,
            Self::X86_64UnknownLinuxMusl => TargetLayout::LP64,
            Self::X86_64PcWindowsMsvc => TargetLayout::LP64,
            Self::Riscv64gcUnknownLinuxGnu => TargetLayout::LP64,
            Self::X86_64AppleDarwin => TargetLayout::LP64,
            Self::Aarch64LinuxAndroid => TargetLayout::LP64,
            Self::Aarch64AppleDarwin => TargetLayout::LP64,
            Self::Aarch64PcWindowsMsvc => TargetLayout::LP64,
            Self::Aarch64BeUnknownLinuxGnu => TargetLayout::LP64,
            Self::Aarch64UnknownNoneSoftfloat => TargetLayout::LP64,
            Self::Armv7UnknownLinuxGnueabihf => TargetLayout::ARM32,
            Self::S390xUnknownLinuxGnu => TargetLayout::S390X,
            Self::PowerpcUnknownLinuxGnu => TargetLayout::ARM32,
            Self::Thumbv6mNoneEabi => TargetLayout::ARM32,
            Self::Wasm32UnknownUnknown => TargetLayout::ILP32,
            Self::Msp430NoneElf => TargetLayout::MSP430,
            Self::I686UnknownLinuxGnu => TargetLayout::I686,
            Self::X86_64UnknownLinuxGnux32 => TargetLayout::ILP32,
            Self::Aarch64UnknownLinuxGnuIlp32 => TargetLayout::ILP32,
        }
    }

    /// The `data_layout` of the pinned target specification. The Lean model
    /// was compared with these exact strings.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/x86_64_unknown_linux_gnu.rs#L33-L34
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/aarch64_unknown_linux_gnu.rs#L15
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/x86_64_unknown_linux_musl.rs#L31-L32
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/x86_64_pc_windows_msvc.rs#L20-L21
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/riscv64gc_unknown_linux_gnu.rs#L17
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/x86_64_apple_darwin.rs#L15-L16
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/aarch64_linux_android.rs#L18
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/aarch64_apple_darwin.rs#L15-L16
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/aarch64_pc_windows_msvc.rs#L23-L25
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/aarch64_be_unknown_linux_gnu.rs#L17
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/aarch64_unknown_none_softfloat.rs#L42
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/armv7_unknown_linux_gnueabihf.rs#L18
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/s390x_unknown_linux_gnu.rs#L25
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/powerpc_unknown_linux_gnu.rs#L22
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/thumbv6m_none_eabi.rs#L15
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/wasm32_unknown_unknown.rs#L46
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/msp430_none_elf.rs#L15
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/i686_unknown_linux_gnu.rs#L35-L37
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/x86_64_unknown_linux_gnux32.rs#L26-L28
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/aarch64_unknown_linux_gnu_ilp32.rs#L15
    pub const fn data_layout(self) -> &'static str {
        match self {
            Self::X86_64UnknownLinuxGnu => {
                "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
            }
            Self::Aarch64UnknownLinuxGnu => {
                "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
            }
            Self::X86_64UnknownLinuxMusl => {
                "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
            }
            Self::X86_64PcWindowsMsvc => {
                "e-m:w-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
            }
            Self::Riscv64gcUnknownLinuxGnu => "e-m:e-p:64:64-i64:64-i128:128-n32:64-S128",
            Self::X86_64AppleDarwin => {
                "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
            }
            Self::Aarch64LinuxAndroid => {
                "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
            }
            Self::Aarch64AppleDarwin => {
                "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
            }
            Self::Aarch64PcWindowsMsvc => {
                "e-m:w-p270:32:32-p271:32:32-p272:64:64-p:64:64-i32:32-i64:64-i128:128-n32:64-S128-Fn32"
            }
            Self::Aarch64BeUnknownLinuxGnu => {
                "E-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
            }
            Self::Aarch64UnknownNoneSoftfloat => {
                "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
            }
            Self::Armv7UnknownLinuxGnueabihf => {
                "e-m:e-p:32:32-Fi8-i64:64-v128:64:128-a:0:32-n32-S64"
            }
            Self::S390xUnknownLinuxGnu => {
                "E-S64-m:e-i1:8:16-i8:8:16-i64:64-f128:64-v128:64-a:8:16-n32:64"
            }
            Self::PowerpcUnknownLinuxGnu => "E-m:e-p:32:32-Fn32-i64:64-n32",
            Self::Thumbv6mNoneEabi => "e-m:e-p:32:32-Fi8-i64:64-v128:64:128-a:0:32-n32-S64",
            Self::Wasm32UnknownUnknown => {
                "e-m:e-p:32:32-p10:8:8-p20:8:8-i64:64-i128:128-n32:64-S128-ni:1:10:20"
            }
            Self::Msp430NoneElf => "e-m:e-p:16:16-i32:16-i64:16-f32:16-f64:16-a:8-n8:16-S16",
            Self::I686UnknownLinuxGnu => {
                "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
            }
            Self::X86_64UnknownLinuxGnux32 => {
                "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
            }
            Self::Aarch64UnknownLinuxGnuIlp32 => {
                "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
            }
        }
    }
}

impl Serialize for CaptureTarget {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}

/// Single authoritative capture scope recorded on [`Program`] and matching
/// the `scope` schema of `cargo-anneal verify`.
///
/// `lean::render_for_target` inspects only the enum variant (`SelectedUnit`
/// vs `Crate`) when emitting `Trusted.MirAst.VerificationScope`, so raw
/// selector strings never enter the emitted Lean subject while remaining
/// available in `capture.json` for receipt authentication.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub struct Instantiation {
    pub path: String,
    pub args: Vec<String>,
}
/// Closed allowlist of formatting and diagnostic traits whose crate-local
/// impls may be excluded from `--scope crate` capture once proven unreachable
/// from every verified body.
///
/// Variant order matches lexicographical canonical path order so
/// `BTreeSet<ExcludedTrait>` serializes deterministically.
#[derive(
    Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Deserialize, serde::Serialize,
)]
pub enum ExcludedTrait {
    #[serde(rename = "core::error::Error")]
    Error,
    #[serde(rename = "core::fmt::Debug")]
    Debug,
    #[serde(rename = "core::fmt::Display")]
    Display,
}

impl ExcludedTrait {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Error => "core::error::Error",
            Self::Debug => "core::fmt::Debug",
            Self::Display => "core::fmt::Display",
        }
    }

    pub fn parse_canonical(raw: &str) -> Result<Self, String> {
        match raw {
            "core::error::Error" => Ok(Self::Error),
            "core::fmt::Debug" => Ok(Self::Debug),
            "core::fmt::Display" => Ok(Self::Display),
            _ => Err(format!(
                "trait `{raw}` is not in the closed --exclude-trait allowlist \
                 (allowed: core::error::Error, core::fmt::Debug, core::fmt::Display)"
            )),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Scope {
    SelectedUnit {
        roots: BTreeSet<String>,
        #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
        instantiations: BTreeSet<Instantiation>,
    },
    Crate {
        #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
        excluded_traits: BTreeSet<ExcludedTrait>,
    },
}

/// Validated captured program enforcing non-empty selected-unit targets,
/// non-empty bodies, and pairwise-distinct function identities
/// (`Trusted.MirSemantics.bodiesHaveUniqueIdentities`).
#[derive(Debug, Serialize)]
pub struct Program {
    pub(super) scope: Scope,
    pub(super) overflow_checks: bool,
    /// Feature closure of the session that compiled the captured crate. It
    /// does not describe the sysroot or an `--extern` artifact, which were
    /// built earlier. Capture does not record their features, and a constant
    /// from them keeps the value of their own build. Omitted at the target
    /// baseline so such captures keep their exact serialized bytes.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) target_feature: Option<X86Requirement>,
    pub(super) panic: PanicStrategy,
    pub(super) has_local_panic_handler: bool,
    pub(super) mir_profile_version: u32,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(super) vtables: Vec<VTableDesc>,
    pub(super) bodies: Vec<Body>,
}

fn validate_vtable_desc(vt: &VTableDesc, bodies: &[Body]) -> Result<(), String> {
    if !vt.concrete_ty.is_dyn_v2_concrete_ty() {
        return Err(format!(
            "vtable concrete receiver type {:?} is not an admissible Profile v2 dyn receiver",
            vt.concrete_ty
        ));
    }
    if vt.concrete_ty.v2_layout() != Some((vt.size, vt.align_log2)) {
        return Err(format!(
            "vtable layout ({}, {}) disagrees with concrete receiver type {:?}",
            vt.size, vt.align_log2, vt.concrete_ty
        ));
    }
    let mut seen_slots = BTreeSet::new();
    for entry in &vt.methods {
        if !seen_slots.insert(entry.slot_idx) {
            return Err(format!(
                "duplicate vtable method slot index {} on trait {}",
                entry.slot_idx, vt.trait_id
            ));
        }
        let callee_body = bodies.get(entry.callee).ok_or_else(|| {
            format!(
                "vtable method callee index {} out of bounds for {} bodies",
                entry.callee,
                bodies.len()
            )
        })?;
        if callee_body.is_external || callee_body.is_unsafe {
            return Err(format!(
                "vtable method callee {} must be non-external and safe",
                callee_body.identity
            ));
        }
        if callee_body.arg_count == 0 || callee_body.arg_count >= callee_body.local_tys.len() {
            return Err(format!(
                "vtable method callee {} has invalid argument count {}",
                callee_body.identity, callee_body.arg_count
            ));
        }
        let expected_self = Ty::Ref {
            mutability: if entry.requires_mut {
                Mutability::Mut
            } else {
                Mutability::Shared
            },
            pointee: Box::new(vt.concrete_ty.clone()),
        };
        if callee_body.local_tys.get(1) != Some(&expected_self) {
            return Err(format!(
                "vtable method callee {} self parameter {:?} disagrees with expected {expected_self:?}",
                callee_body.identity,
                callee_body.local_tys.get(1)
            ));
        }
    }
    Ok(())
}

impl Program {
    #[cfg(test)]
    pub fn try_new(scope: Scope, bodies: Vec<Body>) -> Result<Self, String> {
        Self::try_new_with_options(scope, false, PanicStrategy::Unwind, false, bodies)
    }

    #[cfg(test)]
    pub fn try_new_with_options(
        scope: Scope,
        overflow_checks: bool,
        panic: PanicStrategy,
        has_local_panic_handler: bool,
        bodies: Vec<Body>,
    ) -> Result<Self, String> {
        Self::try_new_with_options_mode_and_vtables(
            scope,
            overflow_checks,
            panic,
            has_local_panic_handler,
            None,
            AliasingMode::NoAliasingV2,
            bodies,
            Vec::new(),
        )
    }

    #[allow(dead_code)]
    pub fn try_new_with_aliasing_mode(
        scope: Scope,
        overflow_checks: bool,
        panic: PanicStrategy,
        has_local_panic_handler: bool,
        aliasing_mode: AliasingMode,
        bodies: Vec<Body>,
    ) -> Result<Self, String> {
        Self::try_new_with_options_mode_and_vtables(
            scope,
            overflow_checks,
            panic,
            has_local_panic_handler,
            None,
            aliasing_mode,
            bodies,
            Vec::new(),
        )
    }

    #[allow(dead_code)]
    pub fn try_new_with_options_and_vtables(
        scope: Scope,
        overflow_checks: bool,
        panic: PanicStrategy,
        has_local_panic_handler: bool,
        bodies: Vec<Body>,
        vtables: Vec<VTableDesc>,
    ) -> Result<Self, String> {
        Self::try_new_with_options_mode_and_vtables(
            scope,
            overflow_checks,
            panic,
            has_local_panic_handler,
            None,
            AliasingMode::NoAliasingV2,
            bodies,
            vtables,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn try_new_with_options_mode_and_vtables(
        scope: Scope,
        overflow_checks: bool,
        panic: PanicStrategy,
        has_local_panic_handler: bool,
        target_feature: Option<X86Requirement>,
        aliasing_mode: AliasingMode,
        bodies: Vec<Body>,
        vtables: Vec<VTableDesc>,
    ) -> Result<Self, String> {
        let _scope = aliasing_mode.enter();
        if let Scope::SelectedUnit { roots, instantiations } = &scope
            && roots.is_empty()
            && instantiations.is_empty()
        {
            return Err("selected-unit scope must contain at least one root or instantiation".into());
        }
        if bodies.is_empty() {
            return Err("captured program contains no executable bodies".into());
        }
        if aliasing_mode == AliasingMode::NoAliasingV2
            && let Some(body) = bodies
                .iter()
                .find(|b| b.aliasing_mode != AliasingMode::NoAliasingV2)
        {
            return Err(format!(
                "body `{}` was validated under {:?} and cannot be included in a \
                 NoAliasingV2 (mirProfileVersion = 2) program",
                body.identity, body.aliasing_mode
            ));
        }
        if aliasing_mode == AliasingMode::ConcurrentV2
            && let Some(body) = bodies
                .iter()
                .find(|b| b.aliasing_mode == AliasingMode::TreeBorrowsV3)
        {
            return Err(format!(
                "body `{}` was validated under TreeBorrowsV3 and cannot be included in a \
                 ConcurrentV2 (mirProfileVersion = 2) program",
                body.identity
            ));
        }
        // A body that was checked in the default mode may have locals whose
        // references no other model follows.
        let admits = |ty: &Ty| match aliasing_mode {
            AliasingMode::NoAliasingV2 => true,
            AliasingMode::ConcurrentV2 => ty.is_supported_v2_local(),
            AliasingMode::TreeBorrowsV3 => ty.is_supported_tb_local(),
        };
        for body in &bodies {
            if let Some(ty) =
                body.local_tys.iter().find(|ty| ty.needs_ref_holder_v2() && !admits(ty))
            {
                return Err(format!(
                    "a local of body `{}` leads to a place with references, which {aliasing_mode:?} \
                     does not follow: {ty:?}",
                    body.identity
                ));
            }
        }
        check_ref_sources(&bodies)?;
        // Only the default Profile v2 predicates check hardware requirements.
        if target_feature.is_some() && aliasing_mode != AliasingMode::NoAliasingV2 {
            return Err(format!("a build target feature is unsupported under {aliasing_mode:?}"));
        }
        let mut identities = BTreeSet::new();
        for body in &bodies {
            if !identities.insert(body.identity.as_str()) {
                return Err(format!(
                    "ambiguous captured function identity: {}",
                    body.identity
                ));
            }
        }
        check_rec_tys(
            bodies
                .iter()
                .flat_map(|b| b.local_tys.iter())
                .chain(vtables.iter().map(|vt| &vt.concrete_ty)),
        )?;
        let mut seen_vtable_keys: Vec<(u32, &Ty)> = Vec::with_capacity(vtables.len());
        for vt in &vtables {
            validate_vtable_desc(vt, &bodies)?;
            if seen_vtable_keys
                .iter()
                .any(|(tid, cty)| *tid == vt.trait_id && **cty == vt.concrete_ty)
            {
                return Err(format!(
                    "duplicate vtable entry for trait {} and concrete type {:?}",
                    vt.trait_id, vt.concrete_ty
                ));
            }
            seen_vtable_keys.push((vt.trait_id, &vt.concrete_ty));
        }
        // Stub discovery precedes selection. Recheck the resolved program
        // so an unrelated, unreachable annotation cannot silently replace
        // a caller's fields with an opaque token. External bodies have
        // signature slots only. Compare both nominal identity and layout.
        let mut declared_handles = BTreeSet::new();
        let mut used_handles = BTreeSet::new();
        let mut visible_records = BTreeSet::new();
        for body in &bodies {
            body.for_each_ty(&mut |ty| {
                ty.for_each_nested(&mut |part| {
                    if let Ty::OpaqueHandle(layout) = part {
                        used_handles.insert((layout.id(), layout.size(), layout.align_log2()));
                    } else if let Ty::Struct(sty) = part {
                        if let Some(service) = sty.service_arc_layout() {
                            used_handles.insert(service);
                        }
                        visible_records.insert(sty.layout().id());
                    }
                });
            });
            if body.is_external {
                for ty in &body.local_tys {
                    let arg = match ty {
                        Ty::Ref { pointee, .. } => &**pointee,
                        other => other,
                    };
                    if let Ty::OpaqueHandle(layout) = arg {
                        declared_handles.insert((layout.id(), layout.size(), layout.align_log2()));
                    }
                }
            }
        }
        // A single nominal handle cannot also have a concrete view,
        // even through a nested type in a different selected root.
        if used_handles.iter().any(|(id, _, _)| visible_records.contains(id)) {
            return Err("stub handle also has a concrete representation in this unit".into());
        }
        if !used_handles.is_subset(&declared_handles) {
            return Err(
                "opaque handle requires a matching external declaration in this unit".into()
            );
        }
        let vtable_trait_ids: BTreeSet<u32> = vtables
            .iter()
            .filter(|vt| vt.concrete_ty.is_inhabited_v2())
            .map(|vt| vt.trait_id)
            .collect();
        for body in &bodies {
            if body.vtables != vtables {
                return Err(format!(
                    "body {} vtables disagree with program vtables",
                    body.identity
                ));
            }
            let mut referenced_traits = BTreeSet::new();
            body.collect_dyn_trait_ids(&mut referenced_traits);
            for trait_id in referenced_traits {
                if !vtable_trait_ids.contains(&trait_id) {
                    return Err(format!(
                        "body {} references dyn trait {trait_id} with zero matching vtable descriptors",
                        body.identity
                    ));
                }
            }
            for (idx, block) in body.blocks.iter().enumerate() {
                let check = |callee: &Body| {
                    // A caller has the features of the session's build as well
                    // as its own; see `Trusted.MirSemantics.buildCoversX86`.
                    if let Some(required) = callee.target_feature
                        && !required.covered_by(body.target_feature)
                        && !required.covered_by(target_feature)
                        && !(matches!(block.terminator, Terminator::Call { .. })
                            && guarded_backend(body, idx, required))
                    {
                        return Err(format!(
                            "{} does not establish target-feature {required:?} for {}",
                            body.identity, callee.identity
                        ));
                    }
                    Ok(())
                };
                match &block.terminator {
                    Terminator::CallVia {
                        via: CallVia::ChainNext { inserted }, callee, ..
                    } => {
                        for id in [*callee, *inserted] {
                            if let Some(target) = bodies.get(id) {
                                check(target)?;
                            }
                        }
                    }
                    Terminator::Call { callee, .. }
                    | Terminator::CallNe { eq_callee: callee, .. }
                    | Terminator::CallVia { callee, .. } => {
                        if let Some(target) = bodies.get(*callee) {
                            check(target)?;
                        }
                    }
                    Terminator::CallIndirect { .. } | Terminator::VtableCall { .. } => {
                        bodies.iter().try_for_each(check)?;
                    }
                    _ => {}
                }
                if let Terminator::VtableCall {
                    trait_id,
                    slot_idx,
                    args,
                    dst,
                    ..
                } = &block.terminator
                {
                    let Some(Operand::Copy { local: recv_local } | Operand::Move { local: recv_local }) =
                        args.first()
                    else {
                        return Err("VtableCall self receiver must be a local operand".into());
                    };
                    let Ty::Ref { mutability: recv_mut, .. } = &body.local_tys[*recv_local as usize]
                    else {
                        return Err("VtableCall self receiver must be &dyn Trait".into());
                    };
                    let mut matched_vtable = false;
                    for vt in vtables.iter().filter(|vt| vt.trait_id == *trait_id) {
                        matched_vtable = true;
                        let Some(entry) = vt.methods.iter().find(|e| e.slot_idx == *slot_idx)
                        else {
                            return Err(format!(
                                "vtable for trait {} concrete type {:?} is missing method slot {}",
                                vt.trait_id, vt.concrete_ty, slot_idx
                            ));
                        };
                        let callee_body = &bodies[entry.callee];
                        if entry.requires_mut && *recv_mut != Mutability::Mut {
                            return Err(format!(
                                "VtableCall on shared &dyn Trait invokes &mut method {}",
                                callee_body.identity
                            ));
                        }
                        if args.len() != callee_body.arg_count {
                            return Err(format!(
                                "vtable call argument count {} disagrees with callee {} arity {}",
                                args.len(),
                                callee_body.identity,
                                callee_body.arg_count
                            ));
                        }
                        let dst_ty = &body.local_tys[*dst as usize];
                        if *dst_ty != callee_body.local_tys[0] {
                            return Err(format!(
                                "vtable call destination {dst_ty:?} disagrees with callee {} return type {:?}",
                                callee_body.identity,
                                callee_body.local_tys[0]
                            ));
                        }
                        for (idx, arg) in args.iter().enumerate().skip(1) {
                            let arg_ty = match arg {
                                Operand::Copy { local } | Operand::Move { local } => {
                                    &body.local_tys[*local as usize]
                                }
                                Operand::Constant { ty, .. } => ty,
                                Operand::CopyPlace { .. } | Operand::MovePlace { .. } => {
                                    return Err(format!(
                                        "vtable call argument {idx} must be unprojected"
                                    ));
                                }
                            };
                            let param_ty = &callee_body.local_tys[1 + idx];
                            if arg_ty != param_ty {
                                return Err(format!(
                                    "vtable call argument {idx} type {arg_ty:?} disagrees with callee {} parameter {param_ty:?}",
                                    callee_body.identity
                                ));
                            }
                        }
                    }
                    if !matched_vtable {
                        return Err(format!(
                            "VtableCall for trait {trait_id} in {} has zero matching vtable descriptors",
                            body.identity
                        ));
                    }
                }
                if let Terminator::CallVia {
                    via,
                    callee,
                    args,
                    dst,
                    ..
                } = &block.terminator
                {
                    let callee_body = bodies.get(*callee).ok_or_else(|| {
                        format!(
                            "call target body index {callee} out of bounds for {} bodies",
                            bodies.len()
                        )
                    })?;
                    check_call_via_callee(&body.local_tys, via, args, *dst, callee_body, &bodies)?;
                }
                for stmt in &block.statements {
                    let mut out_of_bounds = None;
                    stmt.for_each_fn_ptr_callee(&mut |callee| {
                        if callee >= bodies.len() && out_of_bounds.is_none() {
                            out_of_bounds = Some(callee);
                        }
                    });
                    if let Some(callee) = out_of_bounds {
                        return Err(format!(
                            "fn pointer callee body index {callee} out of bounds for {} bodies",
                            bodies.len()
                        ));
                    }
                }
                {
                    let mut out_of_bounds = None;
                    block.terminator.for_each_fn_ptr_callee(&mut |callee| {
                        if callee >= bodies.len() && out_of_bounds.is_none() {
                            out_of_bounds = Some(callee);
                        }
                    });
                    if let Some(callee) = out_of_bounds {
                        return Err(format!(
                            "fn pointer callee body index {callee} out of bounds for {} bodies",
                            bodies.len()
                        ));
                    }
                }
                if let Terminator::Call {
                    callee, args, dst, ..
                }
                | Terminator::CallNe {
                    eq_callee: callee,
                    args,
                    dst,
                    ..
                } = &block.terminator
                {
                    let callee_body = bodies.get(*callee).ok_or_else(|| {
                        format!(
                            "call target body index {callee} out of bounds for {} bodies",
                            bodies.len()
                        )
                    })?;
                    if args.len() != callee_body.arg_count {
                        return Err(format!(
                            "call argument count {} disagrees with callee {} arity {}",
                            args.len(),
                            callee_body.identity,
                            callee_body.arg_count
                        ));
                    }
                    let dst_ty = &body.local_tys[*dst as usize];
                    if *dst_ty != callee_body.local_tys[0] {
                        return Err(format!(
                            "call destination type {dst_ty:?} disagrees with callee {} return type {:?}",
                            callee_body.identity,
                            callee_body.local_tys[0]
                        ));
                    }
                    for (idx, arg) in args.iter().enumerate() {
                        let arg_ty = match arg {
                            Operand::Copy { local } | Operand::Move { local } => {
                                &body.local_tys[*local as usize]
                            }
                            Operand::Constant { ty, .. } => ty,
                            Operand::CopyPlace { .. } | Operand::MovePlace { .. } => {
                                return Err(format!(
                                    "call argument {idx} must be an unprojected local or constant"
                                ));
                            }
                        };
                        let param_ty = &callee_body.local_tys[1 + idx];
                        if arg_ty != param_ty {
                            return Err(format!(
                                "call argument {idx} type {arg_ty:?} disagrees with callee {} parameter type {param_ty:?}",
                                callee_body.identity
                            ));
                        }
                    }
                }
            }
        }
        if aliasing_mode == AliasingMode::TreeBorrowsV3 {
            check_byte_arc_calls(&bodies, &vtables)?;
        }
        super::library_ops::check_foreign_signatures(&bodies)?;
        // Profile v1 (`callsAdmitted`) refuses every `Call` whose callee is an
        // `unsafe fn`, while Profile v2 (`bodyCallAdmittedV2` + call-site
        // `CallSiteSafetyV2` discharge in `ProgramVerifiedV2`/`MirProfileV2`)
        // and Profile v3 (`bodyCallAdmittedTb` + `CallSiteSafetyTbWith`) admit
        // them. Route any program containing such a call to Profile v2 when
        // Tree Borrows Profile v3 is not already selected.
        let calls_unsafe_callee = bodies.iter().any(|body| {
            body.blocks.iter().any(|block| {
                matches!(
                    &block.terminator,
                    Terminator::Call { callee, .. }
                        if bodies.get(*callee).is_some_and(|c| c.is_unsafe)
                )
            })
        });
        // Profiles v1 and v3 and the concurrent machine model the layout of
        // x86_64 only (`Trusted.MirSemantics.CrateTheorem`).
        let own_layout = TargetLayout::current() != TargetLayout::LP64;
        if own_layout && aliasing_mode != AliasingMode::NoAliasingV2 {
            return Err("this aliasing mode supports only the data layout of x86_64".into());
        }
        let uses_profile_v2 = own_layout
            || !vtables.is_empty()
            || calls_unsafe_callee
            || target_feature.is_some()
            || bodies.iter().any(|body| body.profile_v2_trigger().is_some());
        let mir_profile_version = if aliasing_mode == AliasingMode::TreeBorrowsV3 {
            3
        } else if aliasing_mode == AliasingMode::ConcurrentV2 || uses_profile_v2 {
            2
        } else {
            1
        };
        Ok(Self {
            scope,
            overflow_checks,
            target_feature,
            panic,
            has_local_panic_handler,
            mir_profile_version,
            vtables,
            bodies,
        })
    }

    pub fn scope(&self) -> &Scope {
        &self.scope
    }

    pub fn overflow_checks(&self) -> bool {
        self.overflow_checks
    }

    pub fn target_feature(&self) -> Option<X86Requirement> {
        self.target_feature
    }

    pub fn panic(&self) -> PanicStrategy {
        self.panic
    }

    pub fn has_local_panic_handler(&self) -> bool {
        self.has_local_panic_handler
    }

    pub fn mir_profile_version(&self) -> u32 {
        self.mir_profile_version
    }

    pub fn vtables(&self) -> &[VTableDesc] {
        &self.vtables
    }

    pub fn bodies(&self) -> &[Body] {
        &self.bodies
    }
}

/// Linkage mode observed for `rustc_driver::run_compiler` in the live process.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DriverLinkage {
    /// `rustc_driver::run_compiler` lives in a dynamically loaded
    /// `librustc_driver-*.so` verified against the sysroot.
    DynamicDso,
    /// `rustc_driver::run_compiler` is statically linked into the capture
    /// executable itself (zero `librustc_driver-*.so` mapped).
    StaticExe,
}

/// Authenticated compiler driver identity returned by Linux residency checks
/// and recorded in the capture manifest.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DriverIdentity {
    pub linkage: DriverLinkage,
    pub driver_sha256: String,
    pub dso_digests: BTreeMap<String, String>,
}

#[derive(Debug, Serialize)]
pub struct Compiler {
    pub commit: &'static str,
    pub version: &'static str,
    pub sysroot: PathBuf,
    pub rustc_sha256: String,
    pub driver: DriverIdentity,
}

/// Standard-library crate admitted by the explicit `--stdlib-crate`
/// capability. Only `core` is modeled: it links no other crate, so all of its
/// language items are its own definitions. `alloc` and `std` additionally
/// need hashed `--extern` admission and are not representable here yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum StdlibCrate {
    Core,
}

impl StdlibCrate {
    pub const fn crate_name(self) -> &'static str {
        match self {
            Self::Core => "core",
        }
    }
}

#[derive(Debug, Serialize)]
pub struct Configuration {
    pub crate_root: PathBuf,
    pub crate_name: String,
    pub crate_type: CrateType,
    pub panic: PanicStrategy,
    pub edition: String,
    pub target: CaptureTarget,
    pub cfg: Vec<String>,
    pub env: BTreeMap<String, String>,
    pub opt_level: u8,
    pub debug_assertions: bool,
    pub overflow_checks: bool,
    /// The `--target-feature` root, equal to `program.target_feature`. The
    /// session enabled exactly the target baseline plus its closure (see
    /// `capture::check_target_feature_sets`). Like that field, it says nothing
    /// about `--extern` artifacts. Omitted at the baseline so default captures
    /// keep their exact manifest bytes.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_feature: Option<X86Requirement>,
    pub mir_preserve_ub: bool,
    pub pointer_bits: u64,
    pub endian: &'static str,
    pub declared_source_files: Vec<PathBuf>,
    /// Present only under the explicit `--stdlib-crate` capability, which
    /// admits crate-local language items and selection-only metadata
    /// emission (see `capture::check_stdlib_capability`). Omitted otherwise
    /// so default captures keep their exact manifest bytes, and so a receipt
    /// that embeds this configuration discloses every relaxation in effect.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stdlib_crate: Option<StdlibCrate>,
    /// Unstable features the operator admitted on a normal crate with
    /// `--allow-unstable-feature` (sorted). This and the following feature
    /// lists are omitted when empty, so default captures keep their exact
    /// manifest bytes.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub allowed_unstable_features: Vec<String>,
    /// Unstable features that `tcx.features()` reports the crate enabled
    /// (sorted), each a member of `allowed_unstable_features`.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub observed_unstable_features: Vec<String>,
    /// The subset of `observed_unstable_features` that `rustc` marks
    /// incomplete (sorted).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub incomplete_observed_unstable_features: Vec<String>,
    /// Language features the crate enables with `#![feature(...)]` that the
    /// pinned compiler has already stabilized (sorted). They activate no
    /// unstable behavior and do not taint.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub stabilized_features_present: Vec<String>,
    /// Canonical paths explicitly stubbed via `--assume-stub` or
    /// `#[anneal::assume_stub(reason = "...")]` (sorted and deduplicated).
    /// Omitted when empty so default captures keep their exact manifest bytes.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub assumed_stubs: Vec<String>,
    /// Library types that the captured program mentions and whose operations
    /// have trusted contracts over a stand-in for their representation
    /// ([`super::modeled_library_types`]), by public path and sorted. Omitted
    /// when empty so other captures keep their exact manifest bytes.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub modeled_library_types: Vec<&'static str>,
    /// True only when `--allow-foreign-exports` was explicitly passed to
    /// `anneal-rustc-capture` to admit non-variadic, non-unwinding foreign-ABI
    /// export definitions and emit `ffi_exports.json`. Omitted when false so
    /// default Rust-only captures keep their exact manifest bytes.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub allow_foreign_exports: bool,
    /// SHA-256 digest of each `--extern` artifact loaded by the compilation
    /// (`name -> sha256`). Omitted when empty so captures without `--extern`
    /// keep their exact manifest bytes.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub externs: BTreeMap<String, String>,
    /// True only when `--allow-pruned-native-libraries` admitted crate-local
    /// or `--extern` `#[link]` native-library directives. Omitted when false.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub pruned_native_libraries: bool,
    /// True only when `--experimental-tree-borrows` was explicitly passed to
    /// `anneal-rustc-capture` to emit MIR Profile v3
    /// (`mir_profile_version = 3`). Omitted when false so default captures
    /// keep their exact manifest bytes.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub experimental_tree_borrows: bool,
    /// True only when `--concurrent` was explicitly passed to
    /// `anneal-rustc-capture` to admit `UnsafeCell<T>`, `Atomic<T>`,
    /// `Ordering`, and confined raw pointers under Profile v2. Omitted when
    /// false so default captures keep their exact manifest bytes.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub concurrent: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct SourceFile {
    pub path: PathBuf,
    pub sha256: String,
    pub read_kind: &'static str,
}

/// Inventory every compiler definition independently of successful translation.
/// Separate required/selected flags expose unsupported unselected items without
/// implying that a selected-unit proof covers them.
#[derive(Debug, Serialize)]
pub struct CensusItem {
    pub def_id: u32,
    pub path: String,
    pub kind: String,
    pub has_body: bool,
    pub selected: bool,
    pub required: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub excluded_by: Option<ExcludedTrait>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub assumed_stub_reason: Option<String>,
    /// For a function or constant with type or const parameters in whole-crate
    /// scope, which `selected` then marks only if capture covers it completely.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub generic: Option<GenericCoverage>,
}

/// The instances through which whole-crate capture covers a definition with
/// type or const parameters. The definition has no code of its own.
#[derive(Debug, Serialize)]
pub struct GenericCoverage {
    /// The canonical paths of the instances that the program contains, in
    /// order. A constant has none, because a body that reads it holds its
    /// value.
    pub instances: Vec<String>,
    /// Whether a downstream crate may instantiate the definition with
    /// arguments that it chooses.
    pub instantiable_downstream: bool,
}

#[derive(Debug, Serialize)]
pub struct SelectedBody {
    pub def_id: u32,
    pub path: String,
    pub body_index: usize,
}

#[derive(Debug, Serialize)]
pub struct Unsupported {
    pub def_id: u32,
    pub path: String,
    pub reason: String,
}

/// Bind the proof subject to the compilation and observed input evidence.
/// JSON metadata supports host authentication and coverage checks, with
/// `program.scope` serving as the single authoritative scope for both receipt
/// authentication and `lean::render_for_target`; only the owned `program`
/// constructors and `configuration.target` are rendered into the Lean subject.
#[derive(Debug, Serialize)]
pub struct Manifest {
    pub schema_version: u32,
    pub compiler: Compiler,
    pub configuration: Configuration,
    pub source_files: Vec<SourceFile>,
    pub census: Vec<CensusItem>,
    pub selected: Vec<SelectedBody>,
    pub unsupported: Vec<Unsupported>,
    pub program: Program,
}

impl Manifest {
    /// Permute `program.bodies` into canonical callee-first shard order
    /// (`new_bodies[new_idx] = old_bodies[permutation[new_idx]]`) while
    /// remapping every `selected[i].body_index` to its new `DefId`.
    pub fn reorder_bodies(&mut self, permutation: &[usize]) -> Result<(), String> {
        let n = self.program.bodies.len();
        if permutation.len() != n {
            return Err(format!(
                "body permutation length {} disagrees with body count {n}",
                permutation.len()
            ));
        }
        let mut old_to_new = vec![None; n];
        for (new_idx, &old_idx) in permutation.iter().enumerate() {
            let Some(slot) = old_to_new.get_mut(old_idx) else {
                return Err(format!("body permutation index {old_idx} out of bounds for {n}"));
            };
            if slot.is_some() {
                return Err(format!("duplicate body index {old_idx} in permutation"));
            }
            *slot = Some(new_idx);
        }
        let mut old_opts: Vec<Option<Body>> =
            std::mem::take(&mut self.program.bodies).into_iter().map(Some).collect();
        let mut new_bodies = Vec::with_capacity(n);
        for &old_idx in permutation {
            let mut body = old_opts[old_idx]
                .take()
                .ok_or_else(|| format!("missing body at {old_idx}"))?;
            // Remap every intra-crate callee body index into the new
            // canonical callee-first body numbering so call targets stay bound
            // to the exact same `Body` after sharding. The match is exhaustive
            // so that a new terminator with a body index cannot be missed.
            for block in &mut body.blocks {
                for stmt in &mut block.statements {
                    stmt.try_visit_fn_ptr_callees_mut(&mut |callee| {
                        *callee = old_to_new
                            .get(*callee)
                            .and_then(|opt| *opt)
                            .ok_or_else(|| {
                                format!("fn pointer callee index {} out of bounds", *callee)
                            })?;
                        Ok::<(), String>(())
                    })?;
                }
                block.terminator.try_visit_fn_ptr_callees_mut(&mut |callee| {
                    *callee = old_to_new.get(*callee).and_then(|opt| *opt).ok_or_else(|| {
                        format!("fn pointer callee index {} out of bounds", *callee)
                    })?;
                    Ok::<(), String>(())
                })?;
                if let Terminator::CallVia { via: CallVia::ChainNext { inserted }, .. } =
                    &mut block.terminator
                {
                    *inserted =
                        old_to_new.get(*inserted).and_then(|opt| *opt).ok_or_else(|| {
                            format!("chain callback index {} out of bounds", *inserted)
                        })?;
                }
                let callee = match &mut block.terminator {
                    Terminator::Call { callee, .. }
                    | Terminator::CallNe { eq_callee: callee, .. }
                    | Terminator::CallVia { callee, .. } => callee,
                    Terminator::Goto { .. }
                    | Terminator::SwitchInt { .. }
                    | Terminator::Assert { .. }
                    | Terminator::CoreCall { .. }
                    | Terminator::SysrootCall { .. }
                    | Terminator::VtableCall { .. }
                    | Terminator::CallIndirect { .. }
                    | Terminator::OsSync { .. }
                    | Terminator::Drop { .. }
                    | Terminator::Ret
                    | Terminator::UnwindResume
                    | Terminator::Unreachable
                    | Terminator::Unsupported => continue,
                };
                *callee = old_to_new
                    .get(*callee)
                    .and_then(|opt| *opt)
                    .ok_or_else(|| format!("call callee index {} out of bounds", *callee))?;
            }
            for vt in &mut body.vtables {
                for entry in &mut vt.methods {
                    entry.callee = old_to_new
                        .get(entry.callee)
                        .and_then(|opt| *opt)
                        .ok_or_else(|| {
                            format!("vtable callee index {} out of bounds", entry.callee)
                        })?;
                }
            }
            new_bodies.push(body);
        }
        let aliasing_mode = if self.program.mir_profile_version == 3 {
            AliasingMode::TreeBorrowsV3
        } else if self.configuration.concurrent {
            AliasingMode::ConcurrentV2
        } else {
            AliasingMode::NoAliasingV2
        };
        let mut new_vtables = std::mem::take(&mut self.program.vtables);
        for vt in &mut new_vtables {
            for entry in &mut vt.methods {
                entry.callee = old_to_new
                    .get(entry.callee)
                    .and_then(|opt| *opt)
                    .ok_or_else(|| format!("vtable callee index {} out of bounds", entry.callee))?;
            }
        }
        self.program = Program::try_new_with_options_mode_and_vtables(
            self.program.scope.clone(),
            self.program.overflow_checks,
            self.program.panic,
            self.program.has_local_panic_handler,
            self.program.target_feature,
            aliasing_mode,
            new_bodies,
            new_vtables,
        )?;
        for sel in &mut self.selected {
            sel.body_index = old_to_new
                .get(sel.body_index)
                .and_then(|opt| *opt)
                .ok_or_else(|| format!("selected body_index {} out of bounds", sel.body_index))?;
        }
        Ok(())
    }
}
