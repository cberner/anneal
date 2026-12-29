-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterAbort
import CancellationProof

namespace MVCC.WriterAbort
open Writers

theorem completedCleanup : completed = some [.saves] := rfl

theorem retires (created : Created) : retire created = some created := by
  induction created with
  | nil => rfl
  | cons s rest ih =>
    change (retire rest).map (s :: ·) = _
    rw [ih]
    rfl

theorem drains (pages : List Nat) : drain pages = some pages := by
  induction pages with
  | nil => rfl
  | cons p ps ih =>
    change (drain ps).map (fun tail => [p] ++ tail) = _
    rw [ih]
    rfl

def actions (old io : Bool) (resize : Option Bool) : List Op :=
  if io then [.mark, .close, .saves]
  else [.mark, .close, .saves, .pages] ++
    (if resize.isSome && !resize.getD false then [.layout] else []) ++
    (if old || resize.getD false then [] else [.clear])

theorem undoes (old io : Bool) (resize : Option Bool) :
    undo old io resize = some (actions old io resize) := by
  cases resize with
  | none => cases old <;> cases io <;> rfl
  | some failed => cases failed <;> cases old <;> cases io <;> rfl

def schedule (inner : List Op) (r : Cancellation.Input) : List Op :=
  match r.cause, r.io with
  | .implicitDrop, true => [.close, .saves]
  | _, _ => inner ++ [.saves]

theorem enters (leak : Leak) (r : Cancellation.Input) (inner : List Op) :
    (outer leak r).map (List.flatMap (expand inner [.saves])) =
      some (schedule inner r) := by
  cases r with
  | mk cause io resize =>
    dsimp only [outer]
    cases cause with
    | explicitAbort => cases io <;> rfl
    | poisoned =>
      cases io || resize.getD false <;> cases leak <;> rfl
    | implicitDrop =>
      cases io with
      | true => rfl
      | false =>
        cases resize.getD false <;> rfl

theorem effects (old : Bool) (created : Created) (pages : List Nat)
    (r : Cancellation.Input) :
    execute (start old created pages) (schedule (actions old r.io r.resize) r) =
      some (after old created pages r) := by
  cases r with
  | mk cause io resize =>
    cases cause <;> cases io <;> cases old <;> cases resize with
    | none =>
      simp only [schedule, actions, start, after, Cancellation.Input.expected,
        Option.isSome, Option.getD, mustRepair, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.false_or, Bool.true_or,
        ite_false, ite_true, List.cons_append, List.nil_append, execute, perform,
        retires, drains, Option.bind_some, Option.map_some, List.append_nil]
    | some failed =>
      cases failed <;>
        simp only [schedule, actions, start, after, Cancellation.Input.expected,
          Option.isSome, Option.getD, mustRepair, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.false_or, Bool.true_or,
          ite_false, ite_true, List.cons_append, List.nil_append, execute, perform,
          retires, drains, Option.bind_some, Option.map_some, List.append_nil]

theorem canceled (leak : Leak) (old : Bool) (created : Created) (pages : List Nat)
    (r : Cancellation.Input) :
    run leak old created pages r = some (after old created pages r) := by
  have action := enters leak r (actions old r.io r.resize)
  unfold run
  simp only [undoes, completedCleanup, Option.bind_some]
  cases e : outer leak r with
  | none => rw [e] at action; cases action
  | some log =>
    rw [e, Option.map_some] at action
    rw [Option.bind_some, Option.some.inj action]
    exact effects _ _ _ _

theorem law : Law := by
  refine ⟨completedCleanup, retires, drains, ?_⟩
  intro M db w created r
  have a := (Cancellation.law M db w r).2.1
  let ⟨_, header, _, xs, ret, result⟩ := a
  have same := result.symm.trans (Cancellation.result db.leak db.repair w.allocated r)
  have pages : xs = (Cancellation.report db.repair w.allocated r).pages :=
    congrArg Cancellation.Report.pages (Option.some.inj same)
  refine ⟨canceled _ _ _ _ _, header, rfl, rfl, ?_, ?_⟩
  · rw [ret, pages]
    cases r with
    | mk cause io resize => cases io <;> rfl
  · rw [Cancellation.result]
    cases r with
    | mk cause io resize => cases io <;> rfl

end MVCC.WriterAbort
