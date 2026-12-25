// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The variants that a library body reads fields of.
//!
//! In the model, a field of another variant than the value has is undefined
//! behavior in a local (`projectValFieldV2` in
//! `Trusted.MirSemantics.Step.PlacesV2`) and unsupported in memory
//! (`projectMemoryPlaceAuxV2`), although Miri only computes its place. For the
//! MIR that `rustc` builds from a `match`, the two agree, because it names a
//! field only after a test of the variant. An optimized body need not do that.
//! `EarlyOtherwiseBranch` compares the variants of two enums and then tests one
//! of them for both:
//!
//! > let discriminant_x = std::mem::discriminant(x);
//! > let discriminant_y = std::mem::discriminant(y);
//! > if discriminant_x == discriminant_y {
//! >     match x {
//! >         Some(_) => 0,
//! >         None => 2,
//! >     }
//! > } else {
//! >     1
//! > }
//!
//! So a body that names a field of a variant earlier, or without a test, could
//! have undefined behavior in the model alone. [`check`] refuses it. The bodies
//! of the functions that capture runs at the pinned version pass.
//!
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/early_otherwise_branch.rs#L24-L33

use rustc_abi::VariantIdx;
use rustc_data_structures::fx::FxHashMap;
use rustc_index::bit_set::DenseBitSet;
use rustc_middle::{
    mir::{
        self,
        visit::{PlaceContext, Visitor},
    },
    ty::{self, TyCtxt, TypingEnv},
};

use super::{Result, in_place::may_overlap};

/// Refuse `body` unless it names a field of a variant only where every path
/// has set the enum to this variant or tested it for this variant.
// RUSTC-WORKAROUND(#176): the sysroot has library MIR only after the
// optimization passes.
pub(super) fn check<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
) -> Result<()> {
    let mut borrowed = DenseBitSet::new_empty(body.local_decls.len());
    Borrows(&mut borrowed).visit_body(body);
    let cx = Cx { tcx, typing_env, body, borrowed };
    let mut at_start: Vec<Option<Facts<'tcx>>> = vec![None; body.basic_blocks.len()];
    at_start[mir::START_BLOCK.as_usize()] = Some(Facts::default());
    let mut pending = vec![mir::START_BLOCK];
    while let Some(bb) = pending.pop() {
        let Some(mut facts) = at_start[bb.as_usize()].clone() else { continue };
        for (next, facts) in cx.run_block(bb, &mut facts, &mut |_, _| {})? {
            let known = &mut at_start[next.as_usize()];
            let joined = match known {
                Some(old) => old.join(&facts),
                None => facts,
            };
            if known.as_ref() != Some(&joined) {
                *known = Some(joined);
                pending.push(next);
            }
        }
    }
    // The facts only shrink on the way, so read them once they are final.
    let mut found = None;
    for (bb, facts) in body.basic_blocks.indices().zip(&at_start) {
        let Some(facts) = facts else { continue };
        cx.run_block(bb, &mut facts.clone(), &mut |facts, place| {
            for (i, elem) in place.projection.iter().enumerate() {
                if let mir::ProjectionElem::Downcast(_, variant) = elem
                    && cx.variant(facts, place, i) != Some(variant)
                {
                    found.get_or_insert(format!(
                        "its MIR names a field of a variant that it has not tested ({place:?} in \
                         {bb:?})"
                    ));
                }
            }
        })?;
    }
    found.map_or(Ok(()), Err)
}

/// What is known at one point of the body.
#[derive(Clone, Debug, Default, PartialEq)]
struct Facts<'tcx> {
    /// Places that hold an enum of this variant.
    variants: FxHashMap<mir::Place<'tcx>, VariantIdx>,
    /// Locals that hold the discriminant of a place, or a test of it.
    tests: FxHashMap<mir::Local, Test<'tcx>>,
}

/// A value that depends on the variant of an enum only.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Test<'tcx> {
    /// The discriminant of the enum in a place.
    Discriminant(mir::Place<'tcx>),
    /// Whether (`is`) or not the discriminant of the enum in `place` is
    /// `value`.
    Is { place: mir::Place<'tcx>, value: u128, is: bool },
}

impl<'tcx> Test<'tcx> {
    fn place(self) -> mir::Place<'tcx> {
        match self {
            Self::Discriminant(place) | Self::Is { place, .. } => place,
        }
    }

    fn not(self) -> Option<Self> {
        match self {
            Self::Discriminant(_) => None,
            Self::Is { place, value, is } => Some(Self::Is { place, value, is: !is }),
        }
    }
}

impl<'tcx> Facts<'tcx> {
    fn join(&self, other: &Self) -> Self {
        let mut joined = self.clone();
        joined.variants.retain(|place, variant| other.variants.get(place) == Some(variant));
        joined.tests.retain(|local, test| other.tests.get(local) == Some(test));
        joined
    }

    /// Note the variant of a place. An index can change without a write to the
    /// place, so an element that one selects stays unknown.
    fn learn(&mut self, place: mir::Place<'tcx>, variant: VariantIdx) {
        if place.projection.iter().all(|elem| !matches!(elem, mir::ProjectionElem::Index(_))) {
            self.variants.insert(place, variant);
        }
    }

    /// The test whose result `operand` holds.
    fn test(&self, operand: &mir::Operand<'tcx>) -> Option<Test<'tcx>> {
        self.tests.get(&operand.place()?.as_local()?).copied()
    }

    /// Forget each place that `changed` selects.
    fn forget(&mut self, changed: impl Fn(mir::Place<'tcx>) -> bool) {
        self.variants.retain(|&place, _| !changed(place));
        self.tests.retain(|&local, test| !changed(local.into()) && !changed(test.place()));
    }
}

/// The locals that a body borrows.
struct Borrows<'a>(&'a mut DenseBitSet<mir::Local>);

impl<'tcx> Visitor<'tcx> for Borrows<'_> {
    fn visit_place(&mut self, place: &mir::Place<'tcx>, cx: PlaceContext, _: mir::Location) {
        if (cx.is_borrow() || cx.is_address_of() || cx.is_drop()) && !place.is_indirect() {
            self.0.insert(place.local);
        }
    }
}

struct Cx<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &'a mir::Body<'tcx>,
    borrowed: DenseBitSet<mir::Local>,
}

/// Passes each place that a statement or terminator names to `see`.
struct Places<'a, 'tcx>(&'a mut dyn FnMut(&mir::Place<'tcx>));

impl<'tcx> Visitor<'tcx> for Places<'_, 'tcx> {
    fn visit_place(&mut self, place: &mir::Place<'tcx>, cx: PlaceContext, _: mir::Location) {
        if cx.is_use() {
            (self.0)(place);
        }
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The variant of the enum that the first `len` elements of `place` select,
    /// if `facts` say it or a value of the type can have no other.
    fn variant(
        &self,
        facts: &Facts<'tcx>,
        place: &mir::Place<'tcx>,
        len: usize,
    ) -> Option<VariantIdx> {
        let projection = self.tcx.mk_place_elems(&place.projection[..len]);
        let place = mir::Place { local: place.local, projection };
        facts.variants.get(&place).copied().or_else(|| self.only_variant(place, |_| true))
    }

    /// The variant of the enum in `place`, if only one has a discriminant that
    /// `matches`, or only one of those has values.
    fn only_variant(
        &self,
        place: mir::Place<'tcx>,
        matches: impl Fn(u128) -> bool,
    ) -> Option<VariantIdx> {
        let ty::Adt(adt, args) = *place.ty(self.body, self.tcx).ty.kind() else { return None };
        if !adt.is_enum() {
            return None;
        }
        let discriminants = adt.discriminants(self.tcx);
        let mut possible: Vec<_> =
            discriminants.filter(|(_, discr)| matches(discr.val)).map(|(v, _)| v).collect();
        if possible.len() > 1 {
            possible.retain(|&variant| {
                adt.variant(variant)
                    .inhabited_predicate(self.tcx, adt)
                    .instantiate(self.tcx, args)
                    .apply_ignore_module(self.tcx, self.typing_env)
            });
        }
        let [variant] = possible[..] else { return None };
        Some(variant)
    }

    /// Forget what a write to `place` can change.
    fn write(&self, facts: &mut Facts<'tcx>, place: mir::Place<'tcx>) {
        // A write through a pointer, or to a place that a pointer may lead to.
        let shared = place.is_indirect() || self.borrowed.contains(place.local);
        facts.forget(|other| {
            may_overlap(self.tcx, self.body, place, other) || shared && self.behind_a_pointer(other)
        });
    }

    fn behind_a_pointer(&self, place: mir::Place<'tcx>) -> bool {
        place.is_indirect() || self.borrowed.contains(place.local)
    }

    /// Follow the statements and the terminator of `bb` from `facts`, and
    /// return the facts on each edge that leaves it. `see` gets each place with
    /// the facts at its use.
    fn run_block(
        &self,
        bb: mir::BasicBlock,
        facts: &mut Facts<'tcx>,
        see: &mut dyn FnMut(&Facts<'tcx>, &mir::Place<'tcx>),
    ) -> Result<Vec<(mir::BasicBlock, Facts<'tcx>)>> {
        let block = &self.body.basic_blocks[bb];
        for (statement_index, stmt) in block.statements.iter().enumerate() {
            let location = mir::Location { block: bb, statement_index };
            Places(&mut |place| see(facts, place)).visit_statement(stmt, location);
            match &stmt.kind {
                mir::StatementKind::Assign(assign) => {
                    let (place, value) = &**assign;
                    let (variants, test) = self.value_facts(facts, *place, value);
                    self.write(facts, *place);
                    for (place, variant) in variants {
                        facts.learn(place, variant);
                    }
                    if let (Some(local), Some(test)) = (place.as_local(), test) {
                        facts.tests.insert(local, test);
                    }
                }
                mir::StatementKind::SetDiscriminant { place, variant_index } => {
                    self.write(facts, **place);
                    facts.learn(**place, *variant_index);
                }
                mir::StatementKind::StorageLive(local) | mir::StatementKind::StorageDead(local) => {
                    facts.forget(|place| place.local == *local);
                }
                mir::StatementKind::Intrinsic(intrinsic) => match &**intrinsic {
                    // It has undefined behavior if the operand is false.
                    mir::NonDivergingIntrinsic::Assume(operand) => {
                        *facts = self.taken(facts, facts.test(operand), |value| value == 1);
                    }
                    mir::NonDivergingIntrinsic::CopyNonOverlapping(_) => {
                        facts.forget(|place| self.behind_a_pointer(place));
                    }
                },
                _ => {}
            }
        }
        let term = block.terminator.as_ref().ok_or("missing terminator")?;
        Places(&mut |place| see(facts, place)).visit_terminator(term, self.body.terminator_loc(bb));
        if let mir::TerminatorKind::SwitchInt { discr, targets } = &term.kind {
            let test = facts.test(discr);
            let listed: Vec<u128> = targets.iter().map(|(value, _)| value).collect();
            let mut edges: Vec<_> = targets
                .iter()
                .map(|(value, next)| (next, self.taken(facts, test, |v| v == value)))
                .collect();
            let otherwise = self.taken(facts, test, |v| !listed.contains(&v));
            edges.push((targets.otherwise(), otherwise));
            return Ok(edges);
        }
        // A call can write through any pointer, and so can the `drop` of a
        // type.
        match &term.kind {
            mir::TerminatorKind::Call { destination: place, .. }
            | mir::TerminatorKind::Drop { place, .. } => {
                facts.forget(|other| self.behind_a_pointer(other));
                self.write(facts, *place);
            }
            _ => {}
        }
        Ok(term.successors().map(|next| (next, facts.clone())).collect())
    }

    /// `facts` with what is known if the value that `test` describes satisfies
    /// `matches`.
    fn taken(
        &self,
        facts: &Facts<'tcx>,
        test: Option<Test<'tcx>>,
        matches: impl Fn(u128) -> bool,
    ) -> Facts<'tcx> {
        let mut facts = facts.clone();
        let (place, variant) = match test {
            None => return facts,
            Some(Test::Discriminant(place)) => (place, self.only_variant(place, matches)),
            Some(Test::Is { place, value, is }) => {
                let discr_matches = |discr| matches(u128::from((discr == value) == is));
                (place, self.only_variant(place, discr_matches))
            }
        };
        if let Some(variant) = variant {
            facts.learn(place, variant);
        }
        facts
    }

    /// What an assignment of `value` to `place` makes known about `place`.
    fn value_facts(
        &self,
        facts: &Facts<'tcx>,
        place: mir::Place<'tcx>,
        value: &mir::Rvalue<'tcx>,
    ) -> (Vec<(mir::Place<'tcx>, VariantIdx)>, Option<Test<'tcx>>) {
        match value {
            mir::Rvalue::Aggregate(kind, _) => match **kind {
                mir::AggregateKind::Adt(def, variant, ..) if self.tcx.adt_def(def).is_enum() => {
                    (vec![(place, variant)], None)
                }
                _ => (Vec::new(), None),
            },
            mir::Rvalue::Use(operand, _) => {
                let Some(source) = operand.place() else { return (Vec::new(), None) };
                let moved = facts.variants.iter().filter_map(|(known, &variant)| {
                    let rest = known.projection.strip_prefix(&source.projection[..])?;
                    (known.local == source.local)
                        .then(|| (place.project_deeper(rest, self.tcx), variant))
                });
                (moved.collect(), facts.test(operand))
            }
            mir::Rvalue::Discriminant(source) => (Vec::new(), Some(Test::Discriminant(*source))),
            mir::Rvalue::BinaryOp(op @ (mir::BinOp::Eq | mir::BinOp::Ne), sides) => {
                let (a, b) = &**sides;
                let is = *op == mir::BinOp::Eq;
                let compared = [(a, b), (b, a)].into_iter().find_map(|(tested, other)| {
                    let Test::Discriminant(place) = facts.test(tested)? else { return None };
                    let value = other.constant()?.const_.try_to_scalar_int()?;
                    Some(Test::Is { place, value: value.to_bits(value.size()), is })
                });
                (Vec::new(), compared)
            }
            mir::Rvalue::UnaryOp(mir::UnOp::Not, operand) => {
                (Vec::new(), facts.test(operand).and_then(Test::not))
            }
            _ => (Vec::new(), None),
        }
    }
}
