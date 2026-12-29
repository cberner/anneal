-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnFrameSpec

namespace Update.Machine.ReturnBlocks
open Trusted.MirAst Spec Dispatch

private theorem ran {α β : Type} {x : Option α} {f : α → Option β}
    {y : β} (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

-- Once the mutable child returns, every projected transfer stays in
-- this suffix. Check all switch destinations, including the default.
def staysPast (target floor : Nat) : TerminatorKind → Bool
  | .goto j | .coreCall _ _ _ (some j) _ => decide (floor ≤ j)
  | .switchInt _ table =>
    decide (floor ≤ table.otherwise) &&
      table.branches.all fun arm => decide (floor ≤ arm.2)
  | .call name _ _ (some j) _ => decide (name ≠ target ∧ floor ≤ j)
  | .unreachable | .return_ => true
  | _ => false

-- Seen advances through jumps and calls. The close rule consumes
-- a return. Other exits cannot extend or close such a prefix.
def Route (op : TerminatorKind) : Dispatch.Exit → Prop
  | .done _ => op = .return_
  | .jump j => ∀ name floor, staysPast name floor op = true → floor ≤ j
  | .invoke id _ dst j =>
    ∃ ops, op = .call id ops ⟨dst, []⟩ (some j) .unreachable
  | _ => True

theorem callPast {op id xs dst j} (call : Route op (.invoke id xs dst j))
    {name floor} (good : staysPast name floor op = true) :
    id ≠ name ∧ floor ≤ j := by
  obtain ⟨_, rfl⟩ := call
  exact of_decide_eq_true good

private theorem arm {i fallback floor} {arms : List (BitVec 128 × Nat)}
    (last : floor ≤ fallback)
    (ok : arms.all (fun x => decide (floor ≤ x.2)) = true) :
    floor ≤ findTarget i fallback arms := by
  induction arms with
  | nil => exact last
  | cons a rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    rw [findTarget]
    split
    · exact of_decide_eq_true ok.1
    · exact ih ok.2

-- Check the library fragment used in the two wrappers. A successful
-- library operation resumes its caller, even when it produces a
-- Result. The caller's own return must come from its terminator.
private def continues (j : Nat) : Block → Prop
  | some (_, out) => out = .jump j
  | none => True

private theorem arrayNext (s : Regs) (dst j : Nat) (xs : List Data) :
    continues j ((Dispatch.core dst j .arrayAsSlice xs).run s) := by
  rcases xs with _ | ⟨v, more⟩ <;> try exact True.intro
  cases v <;> try exact True.intro
  cases more <;> first | exact True.intro | rfl

private theorem sliceNext (s : Regs) (dst j : Nat) (xs : List Data) :
    continues j ((Dispatch.core dst j .sliceAsRefBytes xs).run s) := by
  rcases xs with _ | ⟨v, more⟩ <;> try exact True.intro
  cases v <;> try exact True.intro
  cases more <;> first | exact True.intro | rfl

private theorem arcNext (s : Regs) (dst j : Nat) (xs : List Data) :
    continues j ((Dispatch.core dst j .arcServiceRef xs).run s) := by
  rcases xs with _ | ⟨v, more⟩ <;> try exact True.intro
  cases v <;> try exact True.intro
  rename_i args
  rcases args with _ | ⟨_, _ | _⟩ <;> cases more <;>
    first | exact True.intro | rfl

private theorem resultNext (s : Regs) (dst j : Nat) (a b : MirTy)
    (xs : List Data) :
    continues j ((Dispatch.core dst j (.tryBranchResult a b) xs).run s) := by
  rcases xs with _ | ⟨v, more⟩ <;> try exact True.intro
  cases v <;> try exact True.intro
  rename_i tag args
  rcases tag with _ | _ | tag <;> try exact True.intro
  all_goals
    rcases args with _ | ⟨_, _ | _⟩ <;> cases more <;>
      first | exact True.intro | rfl

private theorem residualNext (s : Regs) (dst j : Nat) (a b : MirTy)
    (xs : List Data) :
    continues j ((Dispatch.core dst j (.fromResidualResult a b) xs).run s) := by
  rcases xs with _ | ⟨v, more⟩ <;> try exact True.intro
  cases v <;> try exact True.intro
  rename_i tag args
  rcases tag with _ | _ | tag <;> try exact True.intro
  all_goals
    rcases args with _ | ⟨_, _ | _⟩ <;> cases more <;>
      first | exact True.intro | rfl

private theorem switchRoute {s t : Regs} {out : Dispatch.Exit} {x tab}
    (h : Dispatch.finish s (.switchInt x tab) = some (t, out)) :
    Route (.switchInt x tab) out := by
  change (Transfer.run s (.value x _) = _) at h
  rw [Transfer.run] at h
  obtain ⟨_, _, bad⟩ := ran h
  split at bad <;> cases bad
  · intro name floor good
    have ok := Bool.and_eq_true _ _ |>.mp good
    exact arm (of_decide_eq_true ok.1) ok.2
  · exact True.intro

private theorem callRoute {s t : Regs} {out : Dispatch.Exit} {id ops dst pc}
    (h : Dispatch.finish s (.call id ops ⟨dst, []⟩ (some pc) .unreachable) =
      some (t, out)) :
    Route (.call id ops ⟨dst, []⟩ (some pc) .unreachable) out := by
  change (Transfer.run s (.args ops _) = _) at h
  rw [Transfer.run] at h
  obtain ⟨_, _, next⟩ := ran h
  split at next
  · rw [Transfer.run] at next
    obtain ⟨_, _, left⟩ := ran next
    split at left
    · rw [Transfer.run] at left
      obtain ⟨_, _, right⟩ := ran left
      split at right
      · split at right <;> cases right
        exact True.intro
      · cases right
    · cases left
  · rw [Transfer.run] at next
    obtain ⟨_, _, sent⟩ := ran next
    cases sent
    exact ⟨ops, rfl⟩

-- Keep the Boolean classifier and the proof of its meaning together.
-- An unhandled instruction cannot silently extend the checked set.
private def Valid (op : TerminatorKind) :=
  ∀ {s t : Regs} {out}, Dispatch.finish s op = some (t, out) → Route op out

private abbrev Test (op : TerminatorKind) := {ok : Bool // ok = true → Valid op}

private def accept {op : TerminatorKind} (h : Valid op) : Test op :=
  ⟨true, fun _ => h⟩

private def coreCall (fn : CoreCallOp) (args : List Operand) (dst j : Nat)
    (next : ∀ s i pc xs, continues pc ((Dispatch.core i pc fn xs).run s))
    (exactCall : Dispatch.transfer (.coreCall fn args ⟨dst, []⟩ (some j)
      .unreachable) = .args args (Dispatch.core dst j fn)) :
    Test (.coreCall fn args ⟨dst, []⟩ (some j) .unreachable) := by
  apply accept
  intro s t v done
  unfold Dispatch.finish at done
  rw [exactCall, Transfer.run] at done
  obtain ⟨xs, _, result⟩ := ran done
  have resumes := next s dst j xs
  rw [result] at resumes
  change v = .jump j at resumes
  cases resumes
  intro name floor good
  exact of_decide_eq_true good

private def check : (op : TerminatorKind) → Test op
  | .return_ => accept (by
    intro _ _ _ h
    change (Transfer.run _ (.need 0 _) = _) at h
    rw [Transfer.run] at h
    obtain ⟨_, _, done⟩ := ran h
    cases done
    rfl)
  | .unreachable => accept (by intro _ _ _ h; cases h)
  | .goto _ => accept (by
    intro _ _ _ h
    cases h
    intro name floor good
    exact of_decide_eq_true good)
  | .switchInt .. => accept (by
    intro _ _ _ h
    exact switchRoute h)
  | .call _ _ ⟨_, []⟩ (some _) .unreachable => accept (by
    intro _ _ _ h
    exact callRoute h)
  | .coreCall .arrayAsSlice args ⟨dst, []⟩ (some j) .unreachable =>
    coreCall .arrayAsSlice args dst j arrayNext rfl
  | .coreCall .sliceAsRefBytes args ⟨dst, []⟩ (some j) .unreachable =>
    coreCall .sliceAsRefBytes args dst j sliceNext rfl
  | .coreCall .arcServiceRef args ⟨dst, []⟩ (some j) .unreachable =>
    coreCall .arcServiceRef args dst j arcNext rfl
  | .coreCall (.tryBranchResult a b) args ⟨dst, []⟩ (some j) .unreachable =>
    coreCall (.tryBranchResult a b) args dst j
      (fun s i pc => resultNext s i pc a b) rfl
  | .coreCall (.fromResidualResult a b) args ⟨dst, []⟩ (some j) .unreachable =>
    coreCall (.fromResidualResult a b) args dst j
      (fun s i pc => residualNext s i pc a b) rfl
  | _ => ⟨false, by intro h; cases h⟩

def wrapperOp (op : TerminatorKind) := (check op).val

theorem follows {body : Body} {pc} {s t : Regs} {out} {bb : BasicBlock}
    (pos : body.basicBlocks[pc]? = some bb)
    (ok : wrapperOp bb.terminator = true)
    (step : Dispatch.step body pc s = some (t, out)) :
    Route bb.terminator out := by
  unfold Dispatch.step at step
  obtain ⟨_, atPc, block⟩ := ran step
  cases Option.some.inj (atPc.symm.trans pos)
  obtain ⟨_, _, endAt⟩ := ran block
  exact (check bb.terminator).property ok endAt

end Update.Machine.ReturnBlocks
