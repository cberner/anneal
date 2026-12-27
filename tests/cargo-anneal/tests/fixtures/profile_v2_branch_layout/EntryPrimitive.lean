-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPrimitiveSpec

namespace Direct.Primitive
open Spec TreeFlow PageLog TreeEdit

variable {α β : Type} {ok : α → Prop}

def Ensures (a : Action α) (good : α → Prop) :=
  ∀ post, a post → ∃ x, Returns a x ∧ good x ∧ post x

theorem Ensures.result {a : Action α} (fact : Ensures a ok) (run : Success a) :
    ∃ x, Returns a x ∧ ok x := by
  obtain ⟨x, returned, good, _⟩ := fact _ run
  exact ⟨x, returned, good⟩

theorem gives {x : α} (good : ok x) : Ensures (give x) ok := by
  intro post h
  exact ⟨x, fun _ => Iff.rfl, good, h⟩

theorem needs {p : Prop} {a : Action α} (step : p → Ensures a ok) :
    Ensures (need p a) ok := by
  intro post h
  obtain ⟨x, ret, good, done⟩ := step h.1 post h.2
  exact ⟨x, fun q => ⟨fun m => (ret q).mp m.2, fun m => ⟨h.1, (ret q).mpr m⟩⟩,
    good, done⟩

theorem selects {p : Prop} {a b : Action α} (yes : p → Ensures a ok)
    (no : ¬p → Ensures b ok) : Ensures (select p a b) ok := by
  intro post h
  cases h with
  | inl left =>
    obtain ⟨x, ret, good, done⟩ := yes left.1 post left.2
    refine ⟨x, ?_, good, done⟩
    intro q
    constructor
    · intro m
      cases m with
      | inl u => exact (ret q).mp u.2
      | inr u => exact False.elim (u.1 left.1)
    · exact fun m => .inl ⟨left.1, (ret q).mpr m⟩
  | inr right =>
    obtain ⟨x, ret, good, done⟩ := no right.1 post right.2
    refine ⟨x, ?_, good, done⟩
    intro q
    constructor
    · intro m
      cases m with
      | inl u => exact False.elim (right.1 u.1)
      | inr u => exact (ret q).mp u.2
    · exact fun m => .inr ⟨right.1, (ret q).mpr m⟩

theorem thenGives {a : Action β} {f : β → Action α} {valid : β → Prop}
    (first : Ensures a valid) (second : ∀ y, valid y → Ensures (f y) ok) :
    Ensures (nextWith a f) ok := by
  intro post run
  obtain ⟨y, ret, good, tail⟩ := first (fun y => f y post) run
  obtain ⟨x, last, done, passed⟩ := second y good post tail
  exact ⟨x, fun q => (ret (fun z => f z q)).trans (last q), done, passed⟩

theorem fetches {input : Option β} {f : β → Action α}
    (step : ∀ y, input = some y → Ensures (f y) ok) :
    Ensures (fetch input f) ok := by
  cases input with
  | none => exact fun _ h => False.elim h
  | some x => exact step x rfl

theorem leaf {d : Directory} {p xs} (h : leafAt d p = some xs) :
    d p = some (.leaf xs) := by
  unfold leafAt at h
  cases e : d p with
  | none => rw [e] at h; cases h
  | some node =>
    rw [e] at h
    cases node <;> cases h
    rfl

theorem branch {d : Directory} {p b} (h : branchAt d p = some b) :
    d p = some (.branch b.1 b.2) := by
  unfold branchAt at h
  cases e : d p with
  | none => rw [e] at h; cases h
  | some node =>
    rw [e] at h
    cases node <;> cases h
    rfl

theorem between (pick : Separator) (l r : List Entry) :
    Ensures (boundary pick l r) (Boundary pick l r) := by
  apply fetches
  intro a ha
  apply fetches
  intro b hb
  apply gives
  intro x y hx hy
  cases Option.some.inj (ha.symm.trans hx)
  cases Option.some.inj (hb.symm.trans hy)
  rfl

theorem search (f : Feed) (d : Directory) (s : Store) (c : Config)
    (h : Nat) (p : Page) (k : Bytes) : Ensures (miss f d s c h p k)
      (fun t => t.Open d s false ∧ t.p = p ∧ Sought f k false t) := by
  induction h generalizing p with
  | zero =>
    rw [miss]
    apply fetches
    intro page saved
    apply fetches
    intro xs entry
    apply fetches
    intro pos answer
    apply needs
    intro valid
    apply gives
    refine ⟨⟨leaf entry, saved, valid.2, ?_⟩, rfl, ?_⟩
    · intro eq
      cases eq
    · exact valid.1 ▸ answer
  | succ n ih =>
    rw [miss]
    apply fetches
    intro page saved
    apply fetches
    intro b entry
    apply fetches
    intro pos answer
    apply fetches
    intro q idx
    apply thenGives (ih q)
    intro child result
    apply gives
    exact ⟨⟨branch entry, saved, result.2.1.symm ▸ idx, result.1,
      fun eq => by cases eq⟩, rfl, ⟨pos.2, answer⟩, result.2.2⟩

theorem ofMiss : MissLaw := by
  intro f d s c h p k
  exact (search f d s c h p k).result

end Direct.Primitive
