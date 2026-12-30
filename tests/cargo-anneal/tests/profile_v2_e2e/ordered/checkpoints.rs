// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Divide long redb calls into independent kernel comparisons.
//!
//! The closed tests give the interpreter a stopping point and a budget
//! for each kernel comparison. Check the complete machine state, observed
//! returns and accumulated writes at every boundary. The final segment
//! must reach the return within the original call budget.
//! Lean computes each proposed state from the previous checkpoint.
//! The kernel checks equality with the interpreter before reuse.

/// A bounded search for a block, or an exact number of transitions
/// through the middle of a loop. Both require forward progress.
enum Stop {
    At(usize, usize, usize),
    After(usize),
}
use Stop::{After, At};

const SPLIT: &[Stop] = &[
    // Gather the rows, then build both pages and copy the separator.
    At(137, 168, 1850),
    // Bound reduction within each of the two long copy loops.
    After(899),
    At(137, 181, 950),
    At(137, 201, 1830),
    At(170, 49, 1450),
    After(799),
    At(170, 75, 780),
    At(170, 84, 1650),
    // Retire the old leaf and locate the new slot on the right.
    At(137, 259, 1260),
    At(137, 268, 800),
];

const MERGE: &[Stop] = &[
    // Follow the right child, then retain the removed value and
    // release its page before returning to the parent.
    At(179, 8, 1150),
    At(180, 8, 1350),
    After(949),
    At(197, 54, 1300),
    At(179, 18, 740),
    // Read the left sibling and feed both groups to one builder.
    At(196, 0, 65),
    At(196, 81, 1370),
    At(196, 134, 1080),
    At(196, 139, 2150),
    At(196, 158, 1460),
    // Write the new leaf, then release the sibling and parent.
    At(54, 11, 670),
    At(54, 12, 270),
    After(899),
    At(196, 160, 860),
    At(196, 195, 1440),
];

pub(super) fn compile(mut emit: impl FnMut(&str, &str, &str)) {
    for (case, ledger, receiver, stops) in
        [("SplitEdit", "TraceAdding", 14, SPLIT), ("MergeEdit", "TraceCutting", 11, MERGE)]
    {
        emit(
            "checkpoint",
            &format!("{case}Cut0"),
            &format!(
                "prelude
import {ledger}
import CutPrepare
import CutPath

namespace {case}
open CallPause

private def hint := redb_checkpoint (CutState.pack
  ((Update.Descent.Client.locate task method init).map Prod.fst))
noncomputable def s0 := CutState.unpack input hint
abbrev log0 := Update.Descent.Client.Journal.start

theorem positioned :
    Update.Descent.Client.locate task method init = some (s0, {receiver}) := by
  redb_kernel_refl

theorem located : origin task method init = some s0 :=
  Update.Descent.Client.original positioned

theorem depth : test.e.depth s0 = 3 := by redb_kernel_refl

end {case}
"
            ),
        );
        let mut spent = 0_usize;
        for (i, stop) in stops.iter().enumerate() {
            // collectUntil spends its last unit on the stop test.
            let (cut, steps) = match *stop {
                At(body, pc, n) => (format!("CutState.checkpoint {body} {pc} {n}"), n),
                After(n) => ("CutState.onBudget".to_owned(), n + 1),
            };
            assert!(steps > 1);
            let j = i + 1;
            spent += steps;
            let proof = if i == 0 { "jump".to_owned() } else { format!("span{i}.next jump") };
            emit(
                "checkpoint",
                &format!("{case}Cut{j}"),
                &format!(
                    "prelude
import {case}Cut{i}

namespace {case}
open CallPause

private def hint := redb_checkpoint (CutState.pack
  ((collectUntil test 3 watch ({cut})
    {steps} s{i} log{i}).map Prod.fst))
noncomputable def s{j} := CutState.unpack input hint
noncomputable def log{j} := checkpoint {j} s{j}

private theorem jump : Prefix test 3 watch {steps} s{i} s{j} log{i} log{j} := by
  apply prefixOf (stop := {cut})
  redb_kernel_refl

theorem span{j} : Prefix test 3 watch {spent} s0 s{j} log0 log{j} :=
  {proof}

end {case}
"
                ),
            );
        }

        let n = stops.len();
        emit(
            "checkpoint",
            &format!("{case}Return"),
            &format!(
                "prelude
import {case}Cut{n}

namespace {case}
open CallPause

private def hint := redb_checkpoint (CutState.pack
  ((finish test 3 watch (budget - {spent}) s{n} log{n} (linked task s0)).map Prod.fst))
noncomputable def child := CutState.unpack input hint

private theorem done :
    finish test 3 watch (budget - {spent}) s{n} log{n} (linked task s0) =
      some (child, journal) := by
  redb_kernel_refl

theorem observed : Observed task watch s0 child log0 journal :=
  (Prefix.finished (w := task) span{n} depth rfl done).1

theorem pathValid : Valid task (fun _ => some child) s0 :=
  (Prefix.finished (w := task) span{n} depth rfl done).2

end {case}
"
            ),
        );
    }
}

// Tree Borrows carries the complete tag trees through every step.
// Divide each actual call into short comparisons. The variable
// layout does more work in the leaf builder. Each comparison also
// checks which external calls were necessary in that prefix.
type Segment = (usize, &'static [usize]);

const WORDS: &[Segment] = &[(221, &[]), (209, &[59, 64]), (270, &[]), (220, &[]), (230, &[57])];
const SLICES: &[Segment] = &[
    (211, &[]),
    (219, &[59, 64]),
    (270, &[]),
    (220, &[]),
    (215, &[]),
    (155, &[57]),
    (140, &[]),
    (170, &[56]),
];

// Check both lookups with the original key. The first services acquire
// the page and its two views. Save the callback loan at each pause
// within Option::map. Use shorter segments in value_range, where
// reading the leaf offsets expands the tag trees. Stop after the
// escaping clone and before releasing the temporary handles.
const LOOKUP: &[Segment] = &[
    (210, &[225, 21, 12, 40, 40]),
    (220, &[]),
    (150, &[]),
    (54, &[]),
    (58, &[]),
    (67, &[]),
    (42, &[]),
    (41, &[]),
    (40, &[]),
    (61, &[90]),
];

pub(super) fn tagged(mut emit: impl FnMut(&str, &str, &str)) {
    // For insertion the first checkpoint stops at the worker's call
    // to build. Keep both the raw steps and the checker path until
    // the given checkpoint inside the builder. A lookup needs only
    // the raw steps and the complete service log.
    for (case, fixed, segments, builder, rest) in [
        ("Word", true, WORDS, Some(3), &[56, 15, 17][..]),
        ("Slice", false, SLICES, Some(4), &[15, 17][..]),
        ("Word", true, LOOKUP, None, &[14, 13, 226][..]),
        ("Slice", false, LOOKUP, None, &[14, 13, 226][..]),
    ] {
        let (module, root, first) = if builder.is_some() {
            ("Tagged", "FirstInsert.Tagged", "TaggedBuilding")
        } else {
            ("Lookup", "ReadAfterEdit.Borrowed", "TaggedRead")
        };
        let mut prior = first.to_owned();
        let mut spent = 0;
        let mut paid = Vec::new();
        for (i, &(steps, ids)) in segments.iter().enumerate() {
            spent += steps;
            paid.extend_from_slice(ids);
            let building = i > 0 && builder.is_some_and(|end| i <= end);
            let goal = if building {
                // collectUntil spends one more unit per stopping test.
                let used = spent - segments[0].0 + i;
                format!("Building {fixed} state0 {spent} {used} {paid:?}")
            } else {
                format!("Through {fixed} {spent} {paid:?}")
            };
            let (take, proof) = if i == 0 {
                (format!("(start {fixed}).bind (cut {fixed} {steps} {ids:?})"), "began".to_owned())
            } else {
                let j = i - 1;
                let cut = if building {
                    format!("segment (test {fixed})")
                } else {
                    format!("cut {fixed}")
                };
                let part = if j == 0 && builder.is_some() {
                    ".beginBuild"
                } else if Some(j) == builder {
                    ".raw"
                } else {
                    ""
                };
                (
                    format!("{cut} {steps} {ids:?} state{j}"),
                    format!("span{j}{part}.next {steps} {ids:?}"),
                )
            };
            let origin = if i == 0 && builder.is_some() {
                format!(
                    "
theorem positioned : enterLeaf {fixed} = some state0 := by
  redb_kernel_refl
"
                )
            } else {
                String::new()
            };
            let name = format!("{module}{case}{i}");
            emit(
                "checkpoint",
                &name,
                &format!(
                    "prelude
import {prior}

namespace {root}.{case}

private def hint := redb_checkpoint (CutState.tagged
  ({take}))
noncomputable def state{i} := CutState.unpackTb (input {fixed}) hint

theorem span{i} : {goal} state{i} := by
  refine {proof} ?_
  redb_kernel_refl
{origin}
end {root}.{case}
"
                ),
            );
            prior = name;
            if Some(i) == builder {
                let remaining = 3600 - (spent - segments[0].0 + i);
                checked_builder(&mut emit, case, fixed, i, remaining);
            }
        }

        let last = segments.len() - 1;
        let remaining = 3600 - spent;
        let (extra, handler, calls, out) = if builder.is_some() {
            (
                format!("import Tagged{case}Proof\n"),
                "resume",
                "calls",
                format!("firstReturn {fixed}"),
            )
        } else {
            (
                String::new(),
                "handler",
                "hit",
                format!("⟨result {fixed}, (input {fixed}).callerMem⟩"),
            )
        };
        emit(
            "checkpoint",
            &format!("{module}{case}End"),
            &format!(
                "prelude
import {prior}
{extra}
namespace {root}.{case}

theorem recorded : EmptyEdit.record (machine {fixed}) ({handler} {fixed})
    (input {fixed}) {calls} = some ({out}) := by
  refine span{last}.complete {remaining} {rest:?} rfl rfl ?_
  redb_kernel_refl

end {root}.{case}
"
            ),
        );
    }
}

// Follow the builder back to the worker. Prove the controller check
// by consuming the prefix and the suffix of this very same path.
fn checked_builder(
    mut emit: impl FnMut(&str, &str, &str),
    case: &str,
    fixed: bool,
    i: usize,
    remaining: usize,
) {
    emit(
        "checkpoint",
        &format!("Tagged{case}Built"),
        &format!(
            "prelude
import Tagged{case}{i}

namespace FirstInsert.Tagged.{case}

private def hint := redb_checkpoint (CutState.tagged
  ((leave {fixed} {remaining} state0 state{i}).map Prod.fst))
noncomputable def result := CutState.unpackTb (input {fixed}) hint

theorem reached : leave {fixed} {remaining} state0 state{i} = some (result, ()) := by
  redb_kernel_refl

end FirstInsert.Tagged.{case}
"
        ),
    );
    emit(
        "checkpoint",
        &format!("Tagged{case}Resume"),
        &format!(
            "prelude
import Tagged{case}Built

namespace FirstInsert.Tagged.{case}

theorem afterLeaf : resumed {fixed} result = some (proposed {fixed} result) := by
  redb_kernel_refl

end FirstInsert.Tagged.{case}
"
        ),
    );
    // Use the projected blocks as proposals only. Each equality checks
    // the entire next block, starting from the previous checkpoint.
    let mut prior = "Resume";
    let mut source = "result";
    for (name, run, point, proof, block) in [
        ("Memory", "afterBuild", "leafPoint", "built", "beforeView"),
        ("View", "viewing", "viewPoint", "seen", "beforeRead"),
        ("Read", "reading", "pagePoint", "got", "beforePage"),
    ] {
        emit(
            "checkpoint",
            &format!("Tagged{case}{name}"),
            &format!(
                "prelude
import Tagged{case}{prior}

namespace FirstInsert.Tagged.{case}

private def hint := redb_checkpoint (CutState.tagged
  (({run} {fixed} {source}).map fun b => b.2.state))
noncomputable def {point} := CutState.unpackTb (input {fixed}) hint

theorem {proof} : {run} {fixed} {source} = some ({block} {fixed} {point}) := by
  redb_kernel_refl

end FirstInsert.Tagged.{case}
"
            ),
        );
        prior = name;
        source = point;
    }
    emit(
        "checkpoint",
        &format!("Tagged{case}Return"),
        &format!(
            "prelude
import Tagged{case}Read

namespace FirstInsert.Tagged.{case}

private def hint := redb_checkpoint (CutState.tagged
  ((workerExit {fixed} pagePoint).map EditCheck.Reply.exit))
noncomputable def returned := CutState.unpackTb (input {fixed}) hint

theorem worker : workerExit {fixed} pagePoint = some (answer returned) := by
  redb_kernel_refl

end FirstInsert.Tagged.{case}
"
        ),
    );
    emit(
        "checkpoint",
        &format!("Tagged{case}Proof"),
        &format!(
            "prelude
import Tagged{case}Return

namespace FirstInsert.Tagged.{case}

theorem verified : (task {fixed}).check (method {fixed}) (init {fixed}) = true := by
  refine span{i}.returned positioned ?_ {remaining} rfl reached afterLeaf built seen got worker ?_
  · redb_kernel_refl
  · redb_kernel_refl

end FirstInsert.Tagged.{case}
"
        ),
    );
}
