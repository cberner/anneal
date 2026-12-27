-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Ownership
import OwnershipProof
import AllocationProof
import PagesProof
import Init.Data.List.Pairwise

namespace MVCC
namespace Ledger
variable {l : Ledger} {hash : Nat → Nat} {p q : Nat}

theorem clean (epoch : Nat) (hash : Nat → Nat) :
    (empty epoch).Accurate hash := by
  refine ⟨.nil, ?_⟩
  intro _ mem
  cases mem

theorem Accurate.add (h : l.Accurate hash) (fresh : p ∉ l.members) :
    (l.insert hash p).Accurate hash := by
  refine ⟨List.nodup_cons.mpr ⟨fresh, h.1⟩, ?_⟩
  intro q mem
  dsimp only [insert]
  cases mem with
  | head => exact ite_eq_left rfl
  | tail _ old =>
    cases Nat.decEq (hash q) (hash p) with
    | isTrue eq => exact ite_eq_left eq
    | isFalse ne => exact (ite_eq_right ne).trans (h.2 _ old)

theorem remaining (h : q ∈ (l.remove p).members) :
    q ∈ l.members ∧ q ≠ p := by
  let ⟨old, ne⟩ := List.mem_filter.mp h
  exact ⟨old, bne_iff_ne.mp ne⟩

theorem Accurate.erase (h : l.Accurate hash) (p : Nat) :
    (l.remove p).Accurate hash := by
  refine ⟨List.Pairwise.filter _ h.1, ?_⟩
  intro q mem
  exact h.2 q (remaining mem).1

theorem test (l : Ledger) (hash : Nat → Nat) (p : Nat) :
    l.uncommitted hash p =
      some (if l.bits (hash p) then l.members.contains p else false) := by
  unfold uncommitted
  cases l.bits (hash p) <;> rfl

theorem Accurate.lookup (h : l.Accurate hash) (p : Nat) :
    l.uncommitted hash p = some (l.members.contains p) := by
  rw [test]
  cases e : l.bits (hash p) with
  | true => rfl
  | false =>
    cases m : l.members.contains p with
    | false => rfl
    | true =>
      have eq := h.2 p (List.contains_iff_mem.mp m)
      rw [e] at eq
      cases eq

theorem disposition (l : Ledger) (p : Nat) :
    l.retire p =
      some (if l.members.contains p then Fate.freed else Fate.deferred) := by
  unfold retire
  cases l.members.contains p <;> rfl

end Ledger

namespace Cow
open Pages
variable {c : Scope} {h i j : Heap} {p : Nat}

theorem start (c : Scope) (s : Store) (phys : Physical c.size s)
    (cover : Covered c.links s c.roots) : Safe c (begin c s) := by
  refine ⟨phys, cover, rfl, Ledger.clean _ _, ?_⟩
  intro _ mem
  cases mem

theorem Safe.owns (ok : Safe c h) (p : Nat) :
    Own c h p ↔ p ∈ h.ledger.members := by
  unfold Own
  rw [ok.accurate.lookup, Option.some.injEq, List.contains_iff_mem]

theorem Safe.exclusive (ok : Safe c h) (test : Own c h p) :
    Exclusive c h p := by
  have mem := (ok.owns _).mp test
  let ⟨live, off⟩ := ok.privatePages p mem
  exact ⟨ok.epoch, mem, live, ok.physical.clear ok.covered live off,
    fun _ other ne => ok.physical.2.2 _ _ live other (Ne.symm ne)⟩

theorem Safe.immediate (ok : Safe c h) (p : Nat) :
    h.ledger.retire p = some .freed ↔ Own c h p := by
  unfold Own
  rw [Ledger.disposition, ok.accurate.lookup]
  cases h.ledger.members.contains p <;> simp

theorem Safe.protectedPage (ok : Safe c h)
    (reach : Reach c.links h.store c.roots p) :
    h.ledger.uncommitted c.hash p = some false ∧
    h.ledger.retire p = some .deferred := by
  rw [ok.accurate.lookup, Ledger.disposition]
  cases e : h.ledger.members.contains p with
  | false => exact ⟨rfl, rfl⟩
  | true =>
    have owned := List.contains_iff_mem.mp e
    exact False.elim ((ok.privatePages p owned).2 reach)

theorem Safe.permission (ok : Safe c h) : Permission c h :=
  ⟨ok.physical.grants, fun p =>
    ⟨ok.owns _, ok.exclusive, ok.immediate p, ok.protectedPage⟩⟩

theorem Safe.allocate (ok : Safe c h) (fresh : Fresh h.store p)
    {raw} (shape : Shape c.size p raw) :
    Safe c (reserve c h p raw) ∧
    Frame c.links c.roots h.store (reserve c h p raw).store := by
  have dead : ¬Live h.store p := fun live => (fresh _ live).ne rfl
  have off : ¬Reach c.links h.store c.roots p :=
    fun reach => dead (ok.covered _ reach)
  have frame := putFrame (some raw) off
  have new : p ∉ h.ledger.members := fun mem => dead (ok.privatePages _ mem).1
  refine ⟨⟨ok.physical.insert fresh shape, frame.covered ok.covered,
    ok.epoch, ok.accurate.add new, ?_⟩, frame⟩
  intro q mem
  cases mem with
  | head => exact ⟨⟨raw, atPut _ _ _⟩, fun r => off (frame.back r)⟩
  | tail _ old =>
    let ⟨live, away⟩ := ok.privatePages q old
    exact ⟨liveAway live _ (Ne.symm (fresh _ live).ne),
      fun r => away (frame.back r)⟩

theorem Safe.write (ok : Safe c h) (test : Own c h p)
    {raw} (sized : capacity c.size p = raw.length) :
    Safe c (overwrite h p raw) ∧
    Frame c.links c.roots h.store (overwrite h p raw).store := by
  let ⟨live, off⟩ := ok.privatePages _ ((ok.owns p).mp test)
  have frame := putFrame (some raw) off
  refine ⟨⟨ok.physical.write live sized, frame.covered ok.covered, ok.epoch,
    ok.accurate, ?_⟩, frame⟩
  intro q mem
  let ⟨prev, away⟩ := ok.privatePages q mem
  refine ⟨?_, fun r => away (frame.back r)⟩
  cases Nat.decEq q p with
  | isFalse ne => exact liveAway prev _ ne
  | isTrue eq =>
    subst q
    exact ⟨raw, atPut _ _ _⟩

theorem Safe.free (ok : Safe c h) (test : h.ledger.retire p = some .freed) :
    Safe c (release h p) ∧ Frame c.links c.roots h.store (release h p).store := by
  have own := (ok.immediate p).mp test
  have off := (ok.privatePages _ ((ok.owns p).mp own)).2
  have frame := putFrame none off
  refine ⟨⟨ok.physical.free _, frame.covered ok.covered, ok.epoch,
    ok.accurate.erase _, ?_⟩, frame⟩
  intro q mem
  let ⟨old, ne⟩ := Ledger.remaining mem
  let ⟨live, away⟩ := ok.privatePages q old
  exact ⟨liveAway live _ ne, fun r => away (frame.back r)⟩

theorem Safe.step (ok : Safe c h) (step : Step c h j) :
    Safe c j ∧ Frame c.links c.roots h.store j.store := by
  cases step with
  | allocate p raw fresh shape => exact ok.allocate fresh shape
  | write p raw test sized => exact ok.write test sized
  | free p test => exact ok.free test
  | defer => exact ⟨ok, Frame.refl _ _ _⟩
  | transfer p present new system =>
    refine ⟨⟨ok.physical, ok.covered, ok.epoch, ok.accurate.add new, ?_⟩,
      Frame.refl _ _ _⟩
    intro q mem
    cases mem with
    | head => exact ⟨present, system⟩
    | tail _ old => exact ok.privatePages _ old
  | drain =>
    refine ⟨⟨ok.physical, ok.covered, ok.epoch, ⟨.nil, ?_⟩, ?_⟩,
      Frame.refl _ _ _⟩
    · intro _ mem
      cases mem
    · intro _ mem
      cases mem

theorem Safe.run (ok : Safe c h) (run : Run c h j) :
    Safe c j ∧ Frame c.links c.roots h.store j.store := by
  induction run with
  | nil => exact ⟨ok, Frame.refl _ _ _⟩
  | snoc _ step ih =>
    have after := ih.1.step step
    exact ⟨after.1, ih.2.trans after.2⟩

theorem law : Law := by
  refine ⟨start, ?_⟩
  intro c h ok
  refine ⟨ok.permission, ?_⟩
  intro j run
  have result := ok.run run
  exact ⟨result.1, result.2.preserves ok.covered⟩

end Cow
end MVCC
