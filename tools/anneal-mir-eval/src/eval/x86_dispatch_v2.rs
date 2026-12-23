// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The CPU features that a body has where it makes a call, mirroring
//! `Trusted.MirSemantics.X86Dispatch`.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    vec::Vec,
};

use crate::ir::{
    Body, ConstLit, CoreCallOp, Operand, Program, Rvalue, Statement, Terminator, Ty, UnwindAction,
    X86Features,
};

/// The features that every CPU has on which `body` runs
/// (`Trusted.MirSemantics.x86Available`): those of the target, those that the
/// build enables and those that the body itself requires, with all that they
/// imply.
fn available(program: &Program, body: &Body) -> X86Features {
    let target = program.target.x86_baseline();
    target
        .iter()
        .chain(program.target_feature)
        .chain(body.target_feature.unwrap_or_default().iter())
        .collect::<X86Features>()
        .closure()
}

/// `Trusted.MirSemantics.buildCoversX86`.
pub(super) fn build_covers_x86(
    program: &Program,
    body: &Body,
    required: Option<X86Features>,
) -> bool {
    let available = available(program, body);
    required.unwrap_or_default().closure().iter().all(|feature| available.contains(feature))
}

/// `Trusted.MirSemantics.x86CallCovered` for a direct call from block `block`.
/// Only the detectors for features that the callee needs count.
pub(super) fn call_covered(
    program: &Program,
    body: &Body,
    block: usize,
    required: Option<X86Features>,
) -> bool {
    let available = available(program, body);
    let needed = required.unwrap_or_default().closure();
    needed.iter().all(|feature| {
        let detectors = needed.iter().filter(|d| d.reports(feature)).collect();
        available.contains(feature)
            || reach_without(detectors, body).is_some_and(|b| !b.contains(&(block as u32)))
    })
}

/// The locals known to hold `false`, and those that the body borrows.
#[derive(Clone)]
struct FalseLocals<'a> {
    locals: BTreeSet<u32>,
    borrowed: &'a BTreeSet<u32>,
}

impl FalseLocals<'_> {
    /// `Trusted.MirSemantics.writeFalse`.
    fn write(&mut self, local: u32, is_false: bool) {
        self.locals.remove(&local);
        if is_false {
            self.locals.insert(local);
        }
    }

    /// `Trusted.MirSemantics.notBorrowed`: a write through a pointer can change
    /// every borrowed local.
    fn forget_borrowed(&mut self) {
        self.locals.retain(|local| !self.borrowed.contains(local));
    }

    /// `Trusted.MirSemantics.writeUnknown`.
    fn write_unknown(&mut self, local: u32, is_whole: bool) {
        self.write(local, false);
        if !is_whole {
            self.forget_borrowed();
        }
    }

    /// `Trusted.MirSemantics.readsFalse`.
    fn reads_false(&self, operand: &Operand) -> bool {
        match operand {
            Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits } } => *bits == 0,
            _ => matches!(operand.as_place(), Some((local, [], _)) if self.locals.contains(&local)),
        }
    }

    /// `Trusted.MirSemantics.falseAfter`.
    fn step(&mut self, statement: &Statement) {
        if let Some((local, projection, value)) = statement.as_assign() {
            let is_false =
                matches!(value, Rvalue::Use { operand, .. } if self.reads_false(operand));
            self.write_unknown(local, projection.is_empty());
            if projection.is_empty() && is_false {
                self.write(local, true);
            }
        } else if let Statement::SetDiscriminant { place, .. } = statement {
            self.write_unknown(place.local, place.projection.is_empty());
        } else if let Statement::IntrinsicCopyNonoverlapping { .. } = statement {
            self.forget_borrowed();
        }
    }
}

/// `Trusted.MirSemantics.borrowedLocals`.
fn borrowed_locals(body: &Body) -> BTreeSet<u32> {
    let statements = body.blocks.iter().flat_map(|bb| &bb.statements);
    statements
        .filter_map(|statement| match statement.as_assign()?.2 {
            Rvalue::Ref { place, .. }
            | Rvalue::AddressOf { place, .. }
            | Rvalue::FakeAddressOf { place } => Some(place.local),
            _ => None,
        })
        .collect()
}

/// `Trusted.MirSemantics.edgesWithout`.
fn edges_without<'a>(
    detectors: X86Features,
    known: FalseLocals<'a>,
    terminator: &Terminator,
) -> Vec<(u32, FalseLocals<'a>)> {
    let edges = |next: Option<u32>, returned, unwind: &UnwindAction, unwound| {
        let cleanup = match unwind {
            UnwindAction::Cleanup { block } => Some((*block, unwound)),
            _ => None,
        };
        next.map(|block| (block, returned)).into_iter().chain(cleanup).collect()
    };
    let call = |dst: u32, next: Option<u32>, unwind: &UnwindAction| {
        let mut known = known.clone();
        known.write(dst, false);
        known.forget_borrowed();
        edges(next, known.clone(), unwind, known)
    };
    match terminator {
        Terminator::Goto { block } => [(*block, known)].into(),
        Terminator::SwitchInt { operand, targets, otherwise } => match targets[..] {
            [(0, no)] if known.reads_false(operand) => [(no, known)].into(),
            _ => {
                let blocks = targets.iter().map(|(_, block)| *block).chain([*otherwise]);
                blocks.map(|block| (block, known.clone())).collect()
            }
        },
        Terminator::Assert { target, unwind, .. } => {
            edges(Some(*target), known.clone(), unwind, known)
        }
        Terminator::Drop { target, unwind, .. } => {
            let mut known = known;
            known.forget_borrowed();
            edges(Some(*target), known.clone(), unwind, known)
        }
        Terminator::CoreCall {
            op: CoreCallOp::X86Detect { feature }, dst, target, unwind, ..
        } => {
            let mut unwound = known;
            unwound.write_unknown(dst.local, dst.projection.is_empty());
            let mut returned = unwound.clone();
            if dst.projection.is_empty() && detectors.contains(*feature) {
                returned.write(dst.local, true);
            }
            edges(*target, returned, unwind, unwound)
        }
        Terminator::CoreCall { dst, target, unwind, .. }
        | Terminator::OsSync { dst, target, unwind, .. } => call(dst.local, *target, unwind),
        Terminator::Call { dst_local, target, unwind, .. }
        | Terminator::CallNe { dst_local, target, unwind, .. }
        | Terminator::CallVia { dst_local, target, unwind, .. }
        | Terminator::VtableCall { dst_local, target, unwind, .. }
        | Terminator::CallIndirect { dst_local, target, unwind, .. }
        | Terminator::SysrootCall { dst_local, target, unwind, .. } => {
            call(*dst_local, *target, unwind)
        }
        Terminator::Ret
        | Terminator::Unreachable
        | Terminator::UnwindResume
        | Terminator::Unsupported => Vec::new(),
    }
}

/// The blocks of `body` that control can enter if all `detectors` answer
/// `false` (`Trusted.MirSemantics.reachWithout`), or `None` if one of them does
/// not exist.
fn reach_without(detectors: X86Features, body: &Body) -> Option<BTreeSet<u32>> {
    let borrowed = borrowed_locals(body);
    let mut seen: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    let entry = FalseLocals { locals: BTreeSet::new(), borrowed: &borrowed };
    let mut pending = Vec::from([(0, entry)]);
    while let Some((block, mut known)) = pending.pop() {
        if let Some(before) = seen.get(&block) {
            if before.is_subset(&known.locals) {
                continue;
            }
            known.locals = &known.locals & before;
        }
        seen.insert(block, known.locals.clone());
        let bb = body.blocks.get(block as usize)?;
        bb.statements.iter().for_each(|statement| known.step(statement));
        pending.extend(edges_without(detectors, known, &bb.terminator));
    }
    Some(seen.into_keys().collect())
}
