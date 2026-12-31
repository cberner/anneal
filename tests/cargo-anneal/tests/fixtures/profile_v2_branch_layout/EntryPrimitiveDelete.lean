-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPrimitiveDeleteSpec
import EntryPrimitiveRepair
import Init.Data.List.Lemmas
import Init.Data.List.Pairwise

namespace Direct.Primitive
open Spec TreeFlow TreeEdit PageLog TreeFlow.Grow TreeFlow.Repair
open TreeFlow.RemovePath

private def Selected (f : Feed) (pick : Separator) (d : Directory) (s : Store)
    (c : Config) (k : Bytes) (allow : Bool) (p : Page)
    (z : Job × Cuts.Path × Nat) :=
  let j := z.1
  let w := z.2.1
  w.Allowed pick j d s ∧ j.a.c = c ∧ (w.up j).t.p = p ∧
  j.single = true ∧ j.allow = allow ∧ j.own = f.owns j.a.p ∧
  (∃ i value, j.a.ids = [i] ∧ j.xs[i]? = some (k, value)) ∧
  Sought f k true (w.up j).t

-- Every ancestor gets one return, also on sibling repair. Reading a
-- sibling does not push a second subtree onto the work stack.
private theorem removed (f : Feed) (pick : Separator) (d : Directory) (s : Store)
    (c : Config) (k : Bytes) (allow : Bool) (h : Nat) (p : Page) :
    Ensures (pull f pick d s c k allow h p) (fun z =>
      (z.2.1.up z.1).hs.length = h ∧ Selected f pick d s c k allow p z) := by
  induction h generalizing p with
  | zero =>
    rw [pull]
    apply fetches
    intro page saved
    apply fetches
    intro xs entry
    apply fetches
    intro pos answer
    apply fetches
    intro row index
    apply needs
    intro hit
    have legal : LeafErase.Legal xs.length [pos.1] := by
      refine ⟨.cons (by intro i mem; cases mem) .nil, ?_⟩
      intro i mem
      rw [List.mem_singleton.mp mem]
      exact (List.getElem?_eq_some_iff.mp index).1
    have found : xs[pos.1]? = some (k, row.2) := by
      rw [← hit.2]
      exact index
    unfold nextWith firstCut
    apply needs
    intro space
    apply gives
    refine ⟨rfl, ⟨leaf entry, saved, ?_, legal, fun _ => ⟨pos.1, rfl⟩, space⟩,
      rfl, rfl, rfl, rfl, rfl, ⟨pos.1, row.2, rfl, found⟩, ?_⟩
    · intro eq
      cases eq
    · exact hit.1 ▸ answer
  | succ n ih =>
    rw [pull]
    apply fetches
    intro page saved
    apply fetches
    intro b entry
    apply fetches
    intro pos answer
    apply fetches
    intro q idx
    apply thenGives (ih q)
    intro z valid
    apply needs
    intro topology
    let w : Parent := ⟨⟨c, p, page, b.1, b.2⟩, pos.1⟩
    let v := z.2.1.up z.1
    apply thenGives (repaired f pick d s (final d v.rs) w q z.2.2 v.r)
    intro r ready
    apply gives
    obtain ⟨depth, path, cfg, root, single, same, own, found, reads⟩ := valid
    have frame : Frame w d s v.t.p v.ids :=
      ⟨branch entry, saved, root.symm ▸ idx, topology.1, topology.2.1, topology.2.2⟩
    refine ⟨?_, ⟨cfg.symm, frame, path, root.symm ▸ ready⟩,
      cfg, rfl, single, same, own, found, ⟨pos.2, answer⟩, reads⟩
    change (v.hs ++ [_]).length = n + 1
    rw [List.length_append, List.length_singleton]
    exact congrArg Nat.succ depth

private theorem lowered (f : Feed) (c : Config) (e : Directory)
    (p : Page) (n : Nat) (r : Reply) :
    Ensures (lowerRoot f c e p n r) (fun g => Cuts.Space c e g r) := by
  cases r with
  | leaf j =>
    apply needs
    intro room
    exact gives ⟨rfl, room⟩
  | branch b =>
    apply needs
    exact fun room => gives room
  | empty | tree | child => exact gives trivial

-- Expose the continuation rule as well as bare success so a
-- client can check the actual invocation in that continuation.
theorem deleteEnsures (f : Feed) (pick : Separator) (d : Directory) (s : Store)
    (c : Config) (h : Nat) (p : Page) (k : Bytes) (allow : Bool) :
    Ensures (delete f pick d s c h p k allow) (fun z =>
      let j := z.1
      let w := z.2.1
      (w.up j).hs.length = h ∧
      w.Allowed pick j d s ∧ Cuts.Space c (final d (w.up j).rs) z.2.2 (w.up j).r ∧
      j.a.c = c ∧ (w.up j).t.p = p ∧ j.single = true ∧ j.allow = allow ∧
      j.own = f.owns j.a.p ∧
      (∃ i value, j.a.ids = [i] ∧ j.xs[i]? = some (k, value)) ∧
      Sought f k true (w.up j).t) := by
  apply thenGives (removed f pick d s c k allow h p)
  intro z valid
  let u := z.2.1.up z.1
  apply thenGives (lowered f c (final d u.rs) p z.2.2 u.r)
  intro g room
  exact gives ⟨valid.1, valid.2.1, room, valid.2.2⟩

theorem ofDelete : DeleteLaw := by
  intro f pick d s c h p k allow success
  have run := deleteEnsures f pick d s c h p k allow
  obtain ⟨⟨j, w, g⟩, returned, valid⟩ := run.result success
  exact ⟨j, w, g, returned, valid.2⟩

end Direct.Primitive
