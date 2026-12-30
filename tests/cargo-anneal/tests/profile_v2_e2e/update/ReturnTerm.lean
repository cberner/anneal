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

-- A projected jump cannot select a call or return. Record its
-- raw target, including the selector for a conditional transfer.
inductive Jump (t : Regs) : TerminatorKind → Nat → Prop where
  | direct {j} : Jump t (.goto j) j
  | destroy {p j} : Jump t (.drop p j .unreachable) j
  | library {fn args dst j} :
    Jump t (.coreCall fn args dst (some j) .unreachable) j
  | guard {d expected msg j} :
    Jump t (.assert d expected msg j .unreachable) j
  | branch {d tab i} : operand t d = some (.word i) →
    Jump t (.switchInt d tab) (target tab i)

-- Seen advances through jumps and calls. The close rule consumes
-- a return. Other exits cannot extend or close such a prefix.
def Route (t : Regs) (op : TerminatorKind) : Dispatch.Exit → Prop
  | .done _ => op = .return_
  | .jump j => Jump t op j ∧ ∀ name floor, staysPast name floor op = true → floor ≤ j
  | .invoke id _ dst j =>
    ∃ ops, op = .call id ops ⟨dst, []⟩ (some j) .unreachable
  | _ => True

theorem callPast {t op id xs dst j} (call : Route t op (.invoke id xs dst j))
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
    Route t (.switchInt x tab) out := by
  change (Transfer.run s (.value x _) = _) at h
  rw [Transfer.run] at h
  obtain ⟨_, value, bad⟩ := ran h
  split at bad <;> cases bad
  · refine ⟨.branch value, ?_⟩
    intro name floor good
    have ok := Bool.and_eq_true _ _ |>.mp good
    exact arm (of_decide_eq_true ok.1) ok.2
  · exact True.intro

private theorem callRoute {s t : Regs} {out : Dispatch.Exit} {id ops dst pc}
    (h : Dispatch.finish s (.call id ops ⟨dst, []⟩ (some pc) .unreachable) =
      some (t, out)) :
    Route t (.call id ops ⟨dst, []⟩ (some pc) .unreachable) out := by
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
  ∀ {s t : Regs} {out}, Dispatch.finish s op = some (t, out) → Route t op out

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
  refine ⟨.library, ?_⟩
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
    refine ⟨.direct, ?_⟩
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
    Route t bb.terminator out := by
  unfold Dispatch.step at step
  obtain ⟨_, atPc, block⟩ := ran step
  cases Option.some.inj (atPc.symm.trans pos)
  obtain ⟨_, _, endAt⟩ := ran block
  exact (check bb.terminator).property ok endAt

-- M2 numbers its own entry operations. Check the raw transfer at
-- every worker block once, including unreachable parts of this run.
-- A switch may consume only a whole local. Compare the ordered
-- cases, including duplicates, and the default.
namespace WorkerRoute

private def input : Operand → Direct.Arg → Bool
  | .copy ⟨r, []⟩, .copy ⟨n, []⟩
  | .move ⟨r, []⟩, .move ⟨n, []⟩ => Nat.beq r n
  | _, _ => false

private def casesOf (tab : SwitchTargets) :=
  tab.branches.map fun arm => (arm.1.toNat, arm.2)

private def library : Direct.Target → Bool
  | .branch | .isSome | .isNone | .tracking | .len => true
  | _ => false

def accepts (raw : TerminatorKind) : Direct.End → Bool
  | .jump j => match raw with
    | .goto k => Nat.beq j k
    | _ => false
  | .check _ _ j => match raw with
    | .assert _ _ _ k .unreachable => Nat.beq j k
    | _ => false
  | .switch arg arms last => match raw with
    | .switchInt d tab => input d arg && decide (arms = casesOf tab) &&
      Nat.beq last tab.otherwise
    | _ => false
  | .call f _ _ j =>
    if library f then match raw with
      | .coreCall _ _ _ (some k) .unreachable => Nat.beq j k
      | _ => false
    else true
  | _ => true

private theorem reads {d arg} (s : Regs) (ok : input d arg = true) :
    operand s d = Direct.argument s arg := by
  rcases d with ⟨⟨r, _ | _⟩⟩ | ⟨⟨r, _ | _⟩⟩ | _ <;> try cases ok
  all_goals
    rcases arg with _ | _ | ⟨⟨n, _ | _⟩⟩ | ⟨⟨n, _ | _⟩⟩ <;> try cases ok
    cases Nat.beq_eq.mp ok
    simp only [operand, atPlace, Direct.argument, Direct.load]
    cases s r <;> rfl

private theorem selected (tab : SwitchTargets) (i : Nat) :
    Direct.choose i tab.otherwise (casesOf tab) = target tab i := by
  unfold target casesOf
  induction tab.branches with
  | nil => rfl
  | cons a rest ih =>
    cases a
    rw [List.map_cons, Direct.choose, findTarget, ih]

-- In the projected machine only a successful core operation
-- can turn a call into a jump. Callback and finisher steps keep
-- their call operands and need a separate observation.
def targetOf : Direct.Transfer → Option Nat
  | .jump j | .check _ j => some j
  | _ => none

private def result (f : Direct.Target) (j : Nat) :
    Option (Regs × Direct.Transfer) → Prop
  | some (_, .jump k) => library f = true ∧ j = k
  | some (_, .check ..) => False
  | _ => True

private theorem inlineJump (s : Regs) (dst j : Nat) (f : Direct.Target) (xs : List Data) :
    result f j (Direct.call s dst j f xs) := by
  cases f <;> try exact True.intro
  all_goals
    rcases xs with _ | ⟨v, tail⟩ <;> try exact True.intro
    cases v <;> try exact True.intro
  case len => cases tail <;> first | exact True.intro | exact ⟨rfl, rfl⟩
  case tracking =>
    rename_i tag
    rcases tag with _ | _ | _ | _ | _ | _ | _ | _ <;> cases tail <;>
      first | exact True.intro | exact ⟨rfl, rfl⟩
  all_goals
    rename_i tag fields
    rcases tag with _ | _ | _ <;> try exact True.intro
    all_goals rcases fields with _ | ⟨_, _ | _⟩ <;> cases tail <;>
      first | exact True.intro | exact ⟨rfl, rfl⟩

theorem jump {raw : TerminatorKind} {op : Direct.End} {s t j out}
    (ok : accepts raw op = true) (step : Direct.exit s op = some (t, out))
    (edge : targetOf out = some j) : Jump t raw j := by
  cases op with
  | dead => cases step
  | jump k =>
    cases step
    cases edge
    cases raw <;> try cases ok
    cases Nat.beq_eq.mp ok; exact .direct
  | switch arg arms last =>
    cases raw <;> try cases ok
    · rename_i d tab
      change (input d arg && decide (arms = casesOf tab) &&
        Nat.beq last tab.otherwise) = true at ok
      simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at ok
      obtain ⟨⟨same, rfl⟩, rfl⟩ := ok
      rw [Direct.exit] at step
      obtain ⟨_, value, act⟩ := ran step
      split at act <;> cases act
      cases edge
      rw [selected]
      exact .branch ((reads _ same).trans value)
  | call f xs dst k =>
    rw [Direct.exit] at step
    obtain ⟨args, _, act⟩ := ran step
    have info := inlineJump s dst k f args
    rw [act] at info
    cases out <;> cases edge
    · obtain ⟨core, rfl⟩ := info
      unfold accepts at ok
      dsimp only at ok
      rw [ite_eq_left core] at ok
      cases raw <;> try cases ok
      rename_i target unwind
      cases target <;> cases unwind <;> try cases ok
      cases Nat.beq_eq.mp ok; exact .library
    · cases info
  | drop =>
    rw [Direct.exit] at step
    obtain ⟨_, _, act⟩ := ran step
    cases act
    cases edge
  | check =>
    rw [Direct.exit] at step
    obtain ⟨_, _, act⟩ := ran step
    split at act <;> cases act
    cases edge
    cases raw <;> try cases ok
    rename_i unwind
    cases unwind <;> try cases ok
    cases Nat.beq_eq.mp ok
    exact .guard
  | return_ =>
    rw [Direct.exit] at step
    obtain ⟨_, _, rest⟩ := ran step
    obtain ⟨_, _, act⟩ := ran rest
    cases act
    cases edge

end WorkerRoute

end Update.Machine.ReturnBlocks
