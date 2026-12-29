// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! How often one run can ask whether the CPU has a feature such as AVX-512F.
//!
//! A claim in Lean gives each detector one answer. The standard library does
//! not promise that, and on macOS two answers can differ. The thread that asks
//! first computes the answer and stores it for the program, and a second thread
//! that asks at the same time replaces it with its own:
//! "self.0.store(value | Cache::INITIALIZED_BIT, Ordering::Relaxed);".
//! `Trusted.MirSemantics.onX86Machine` says why the two threads can disagree.
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/cache.rs#L95-L101

use super::{
    body::Body,
    serialize::reaches,
    terminators::{CoreCallOp, Terminator},
    x86::X86Feature,
};

/// Return a body whose run can ask twice for a feature whose detector can
/// change its answer ([`X86Feature::depends_on_thread`]), if there is one.
/// Different features do not matter to each other, because a claim holds for
/// every combination of answers.
pub(crate) fn asks_twice(bodies: &[Body]) -> Option<(&Body, X86Feature)> {
    let mut features = X86Feature::ALL.iter().copied().filter(|f| f.depends_on_thread());
    features.find_map(|feature| Some((asks_for_twice(bodies, feature)?, feature)))
}

/// Return a body whose run can ask the detector for `feature` twice, if there
/// is one.
///
/// A block can ask if it ends in a call of the detector or of a body with a
/// block that can ask. A call through a pointer or a vtable counts as a call
/// of every body. No other terminator runs a body of the program.
///
/// The body returned has two such blocks where one can execute after the
/// other, one that can execute again, or a single iterator operation that
/// can call its predicate or mapper more than once. Otherwise each frame
/// can ask at most once, either directly or through one nested call.
fn asks_for_twice(bodies: &[Body], feature: X86Feature) -> Option<&Body> {
    // Whether each body can ask. The search starts from `false` everywhere, and
    // each round only adds bodies, so it ends.
    let mut asking = vec![false; bodies.len()];
    let can_ask = |term: &Terminator, asking: &[bool]| match term {
        Terminator::CoreCall { op, .. } => *op == CoreCallOp::X86Detect { feature },
        Terminator::CallVia { via: super::CallVia::ChainNext { inserted }, callee, .. } => {
            [callee, inserted].into_iter().any(|id| asking.get(*id) != Some(&false))
        }
        Terminator::Call { callee, .. }
        | Terminator::CallNe { eq_callee: callee, .. }
        | Terminator::CallVia { callee, .. } => asking.get(*callee) != Some(&false),
        Terminator::VtableCall { .. } | Terminator::CallIndirect { .. } => asking.contains(&true),
        Terminator::Goto { .. }
        | Terminator::SwitchInt { .. }
        | Terminator::Assert { .. }
        | Terminator::SysrootCall { .. }
        | Terminator::OsSync { .. }
        | Terminator::Drop { .. }
        | Terminator::Ret
        | Terminator::Unreachable
        | Terminator::UnwindResume
        | Terminator::Unsupported => false,
    };
    loop {
        let next: Vec<bool> = bodies
            .iter()
            .map(|body| body.blocks.iter().any(|block| can_ask(&block.terminator, &asking)))
            .collect();
        if next == asking {
            break;
        }
        asking = next;
    }
    bodies.iter().find(|body| {
        let asks = |block: &usize| can_ask(&body.blocks[*block].terminator, &asking);
        (0..body.blocks.len()).filter(asks).any(|first| {
            // One terminator can traverse the entire iterator. ChainNext,
            // by contrast, runs at most one of the two mappers per step.
            if let Terminator::CallVia { via, .. } = &body.blocks[first].terminator {
                use super::CallVia::*;
                match via {
                    WindowsAll
                    | MappedSum
                    | PrefixCount
                    | CollectMap
                    | ExtendMap
                    | PathCollect { .. } => {
                        return true;
                    }
                    BoolThen
                    | BoundMap
                    | ResultAndThen
                    | ResultInspectErr
                    | OptionInsertWith
                    | OptionMap
                    | OptionMapOr
                    | OptionNoneOr
                    | MapNext
                    | ChainNext { .. }
                    | RefPartialEq { .. }
                    | BoxClone { .. }
                    | PartialOrd { .. } => {}
                }
            }
            let mut later = vec![false; body.blocks.len()];
            let mut pending = vec![first];
            while let Some(from) = pending.pop() {
                for (to, seen) in later.iter_mut().enumerate() {
                    let edge = |to| reaches(&body.blocks[from].terminator, to);
                    if !*seen && u32::try_from(to).is_ok_and(edge) {
                        *seen = true;
                        pending.push(to);
                    }
                }
            }
            (0..later.len()).any(|block| later[block] && asks(&block))
        })
    })
}
