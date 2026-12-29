-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameStackSpec
import FrameRun
import EntryGate

namespace Update.Frame
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog Direct

-- A Saved cut at position zero retains exactly the live registers.
-- Restore the omitted registers while replaying the entire suffix.
private theorem resumeAt {b pc s goal slots es xs y}
    (path : Before b goal 0 slots pc s es)
    (next : Determines b goal (pack slots) xs y) :
    Determines b pc s (events es ++ xs) y := by
  apply forward path
  intro i r stop
  obtain ⟨rfl, _, t, _, taken, saved⟩ := stop
  change some r = some t at taken
  cases Option.some.inj taken
  rw [← saved] at next
  exact untrim next

private theorem exactReturn {b x v} (run : Start.serves x b v) :
    ∀ y, Executes ⟨b, x⟩ y ↔ y = v := by
  obtain ⟨acts, inputs, all⟩ := run
  have existsRun := (all v).mpr rfl
  intro y
  constructor
  · rintro ⟨other, supplies, got⟩
    exact unique got existsRun (supplies.trans inputs.symm)
  · rintro rfl
    exact ⟨_, inputs, existsRun⟩

theorem complete {byte a right es x v}
    (finish : Start.serves x (Direct.Path.insert byte) v)
    (full : Determines (Direct.Path.insert byte) 0 (Dispatch.init (Source.call a right))
      (events es ++ x.inputs) v) :
    Complete byte a right es x := by
  intro y
  exact (exactReturn (x := (launch byte a right es x).start) full y).trans
    (exactReturn finish y).symm

variable {byte : Bool} {t : Tip} {x : Start} {v : Data}

abbrev AtTip (byte : Bool) (t : Tip) (pc : Nat) (xs : List Input) (y : Data) :=
  Determines (Direct.Path.insert byte) pc (AtLeaf.init t.a t.x) xs y

abbrev AtEntry (byte : Bool) (t : Tip) (xs : List Input) (y : Data) :=
  Determines (Direct.Path.insert byte) 0 (Dispatch.init (t.a.call t.right)) xs y

private theorem openTip {xs pc}
    (path : Direct.Path.Leaf byte t.a t.x.i t.found t.right)
    (choose : (t.found = false → LeafCall.large t.a → pc = 14) ∧
      (t.ordinary → pc = 49))
    (finish : AtTip byte t pc xs v) :
    AtEntry byte t (events (opening byte t) ++ xs) v := by
  obtain ⟨i, gate, seen⟩ := path
  have same : pc = i := by
    rcases gate with ⟨miss, large, rfl⟩ | ⟨ordinary, rfl⟩
    · exact choose.1 miss large
    · apply choose.2
      intro miss
      rcases ordinary with hit | small
      · rw [hit] at miss
        contradiction
      · exact small
  subst pc
  exact resumeAt seen finish

private theorem allowed {xs pc}
    (path : Direct.Path.Leaf byte t.a t.x.i t.found t.right)
    (ordinary : t.ordinary) (permit : AtLeaf.Allowed byte t.a t.x pc)
    (finish : AtTip byte t pc xs v) :
    AtEntry byte t (events (opening byte t) ++ (events (permission byte t) ++ xs)) v :=
  openTip (pc := 49) path
    ⟨fun miss early => False.elim (ordinary miss early), fun _ => rfl⟩
    (resumeAt permit.2 finish)

theorem ordinaryEntry
    (path : Direct.Path.Leaf byte t.a t.x.i t.found t.right)
    (ordinary : t.ordinary) (permit : AtLeaf.Allowed byte t.a t.x x.pc)
    (pos : x.pc = 54 ∨ x.pc = 89) (regs : x.regs = AtLeaf.init t.a t.x)
    (finish : x.serves (Direct.Path.insert byte) v) : LeafEntry byte t x := by
  refine ⟨fun _ => permit.1, complete finish ?_⟩
  have distinct : x.pc ≠ 14 := by rcases pos with h | h <;> rw [h] <;> decide
  simp only [probes, ite_eq_right distinct, ite_eq_left pos, List.append_nil, events,
    List.map_append, List.append_assoc]
  apply allowed path ordinary permit
  unfold AtTip
  rw [← regs]
  exact finish

theorem earlyEntry
    (path : Direct.Path.Leaf byte t.a t.x.i t.found t.right)
    (miss : t.found = false) (early : LeafCall.large t.a)
    (pos : x.pc = 14) (regs : x.regs = AtLeaf.init t.a t.x)
    (finish : x.serves (Direct.Path.insert byte) v) : LeafEntry byte t x := by
  refine ⟨fun no => False.elim (no pos), complete finish ?_⟩
  simp only [probes, ite_eq_left pos, List.append_nil]
  apply openTip (pc := x.pc) path
    ⟨fun _ _ => pos, fun h => False.elim (h miss early)⟩
  unfold AtTip
  rw [← regs]
  exact finish

theorem buildEntry
    (path : Direct.Path.Leaf byte t.a t.x.i t.found t.right)
    (ordinary : t.ordinary) (permit : AtLeaf.Allowed byte t.a t.x 89)
    (next : AtLeaf.Proceed byte t.a t.x t.kv) (edge : AtLeaf.Edge byte t.a t.x x.pc)
    (pos : x.pc = 142 ∨ x.pc = 168) (regs : x.regs = AtLeaf.init t.a t.x)
    (finish : x.serves (Direct.Path.insert byte) v) : LeafEntry byte t x := by
  refine ⟨fun _ => permit.1, complete finish ?_⟩
  have late : x.pc ≠ 14 ∧ ¬(x.pc = 54 ∨ x.pc = 89) := by
    rcases pos with h | h <;> rw [h] <;> decide
  simp only [probes, ite_eq_right late.1, ite_eq_right late.2, events, List.map_append,
    List.append_assoc]
  apply allowed path ordinary permit
  have last : AtTip byte t x.pc x.inputs v := by
    unfold AtTip
    rw [← regs]
    exact finish
  exact resumeAt next (resumeAt edge last)

-- Use the full tuple returned by the child in the dispatch prefix.
-- No part of the tuple, including either guard, is chosen again.
private theorem target {byte l r more x} (plan : Parent byte l r more x) :
    Direct.Path.gate l r x.pc ∧ x.regs = Rise.start l r := by
  cases plan with
  | same empty eq =>
    unfold Direct.Path.gate
    rw [empty]
    exact ⟨.inl ⟨eq, rfl⟩, rfl⟩
  | patch empty ne | clone _ empty ne =>
    unfold Direct.Path.gate
    rw [empty]
    exact ⟨.inr ⟨ne, rfl⟩, rfl⟩
  | single k y g child | both k y g _ child =>
    cases r with
    | mk left sibling inserted old =>
      change sibling = some (k, y) at child
      subst sibling
      exact ⟨rfl, rfl⟩

private theorem gateUnique {l r i j} (a : Direct.Path.gate l r i)
    (b : Direct.Path.gate l r j) : i = j := by
  unfold Direct.Path.gate at a b
  split at a <;> rename_i h <;> rw [h] at b
  · exact a.trans b.symm
  · rcases a with ⟨yes, rfl⟩ | ⟨no, rfl⟩
    · rcases b with ⟨_, rfl⟩ | ⟨neg, _⟩
      · rfl
      · exact False.elim (neg yes)
    · rcases b with ⟨pos, _⟩ | ⟨_, rfl⟩
      · exact False.elim (no pos)
      · rfl

theorem parentEntry {l r more} (seen : Lift.Visited l) (plan : Parent byte l r more x)
    (finish : x.serves (Direct.Path.insert byte) v) :
    Complete byte l.parent l.right (Direct.Path.route byte l r) x := by
  obtain ⟨pc, gate, path⟩ := Direct.Path.follow byte l r seen
  obtain ⟨atGate, regs⟩ := target plan
  have eq := gateUnique gate atGate
  subst pc
  apply complete finish
  apply resumeAt path
  change Determines _ _ (Rise.start l r) _ _
  rw [← regs]
  exact finish

end Update.Frame
