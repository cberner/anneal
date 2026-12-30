-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MoveStoreClient
import MoveGrantsProof
import MoveRetireProof

namespace MVCC.MoveStore
open PublicMap TableBytes

theorem unchanged (p q : Spec.Page) (m : Reloc.Memory) (cell : Reloc.Cell)
    (same : cell.bytes = (m p).bytes) :
    Reloc.store (Reloc.put m p cell) q = Reloc.store m q := by
  rw [Reloc.store, Reloc.put]
  by_cases eq : q.region = p.region ∧ q.index = p.index ∧ q.order = p.order
  · rw [ite_eq_left eq]
    have one : p = q := by
      obtain ⟨a, b, c⟩ := eq
      cases p
      cases q
      cases a
      cases b
      cases c
      rfl
    subst p
    exact same
  · rw [ite_eq_right eq]
    rfl

theorem written {s : Store} {m : Reloc.Memory}
    (images : ∀ p, p.valid → store s p = Reloc.store m p)
    (p : Spec.Page) (valid : p.valid) (cell : Reloc.Cell) (q : Spec.Page) (good : q.valid) :
    store (Pages.put s (number p) (cell.bytes.map decode)) q =
      Reloc.store (Reloc.put m p cell) q := by
  rw [store, Pages.put, Reloc.store, Reloc.put]
  cases Nat.decEq (number q) (number p) with
  | isTrue eq =>
    have same := (address good).symm.trans ((congrArg atPage eq).trans (address valid))
    subst q
    rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl, rfl⟩]
    cases cell.bytes with
    | none => rfl
    | some bs => exact congrArg some (bytes bs)
  | isFalse ne =>
    have diff : ¬(q.region = p.region ∧ q.index = p.index ∧ q.order = p.order) := by
      intro same
      apply ne
      rw [number, number, same.1, same.2.1, same.2.2]
    rw [ite_eq_right ne, ite_eq_right diff]
    exact images q good

theorem law : Law := by
  intro f h x other m j y service
  induction service with
  | nil => exact ⟨.nil, fun _ _ => rfl, rfl⟩
  | @fetch m _ _ _ p ih =>
    exact ⟨ih.1, fun q valid => (ih.2.1 q valid).trans
      (unchanged p q m { m p with reads := (m p).reads + 1 } rfl).symm, ih.2.2⟩
  | @install m _ _ _ p bs valid apart own size ih =>
    -- The relocation map supplies ownership. Use the permission for
    -- an unconditional replacement, without a second fit decision.
    exact ⟨ih.1.step (.write _ _ .replaceOnly true
      ((Gates.allowed _ _ _).mpr ⟨own, rfl⟩) size),
      written ih.2.1 p valid { m p with bytes := some bs, installed := (m p).installed + 1 },
      ih.2.2⟩
  | @release m _ y _ _ _ _ p valid apart removed record ih =>
    have calls := (MoveRetire.law y (number p)).2
    obtain ⟨apart, kept, fresh⟩ := (calls.2 _ _ _).mp record
    exact ⟨ih.1.step (.free (data := false) _ ((calls.1 _).mp removed)
        (congrArg some kept.symm) (fun _ => apart) (MergeFrames.release _ fresh)),
      written ih.2.1 p valid { m p with bytes := none, freed := (m p).freed + 1 },
      kept.trans ih.2.2⟩
  | @enqueue m _ _ _ p live removed ih =>
    exact ⟨ih.1.step (.defer _ .data (fun _ => live)
        (((MoveRetire.law _ _).2.1 _).mp removed)), fun q valid =>
      (ih.2.1 q valid).trans
        (unchanged p q m { m p with queued := (m p).queued + 1 } rfl).symm, ih.2.2⟩

theorem separate {f h x other m j y} (ops : Service f h x other m j y) :
    ∀ q, other q → j.disk.arena.store q = h.disk.arena.store q := by
  intro q mem
  induction ops with
  | nil => rfl
  | fetch _ _ ih | enqueue _ _ _ _ ih => exact ih
  | install _ p _ _ ne _ _ ih =>
    have away : q ≠ number p := fun eq => ne (eq ▸ mem)
    exact (Pages.away _ _ away).trans ih
  | release _ p _ ne _ _ ih =>
    have away : q ≠ number p := fun eq => ne (eq ▸ mem)
    exact (Pages.away _ _ away).trans ih

end MVCC.MoveStore
