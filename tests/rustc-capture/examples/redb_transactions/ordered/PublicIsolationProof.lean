-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicIsolationClient
import GuardOpsProof
import PublicMapProof

namespace MVCC.PublicIsolation
open Isolation PublicMap TreeStorage
open GuardOps (State)

variable {f : File} {x y z : State} {s t u : ServiceOps.State} {xs : Steps}
  {g : Handle} {a b : Snap} {h : Nat} {v : Option Spec.View}

theorem safe (ok : Valid (api f) x) (mem : NativeDispatch.Usable (api f) x s)
    (view : ViewAt f x h v) (tail : Retained f x s xs y t g a) :
    Safe f x h v y t a := by
  have facts := laws f
  have opening : PhysicalDriver.Invoke (api f) x s
      (.client (.read (.begin x.db.readers.next))) x.acquire s := .read .begin
  let ⟨steps, valid, link⟩ :=
    tail.1.refine facts ok.acquire (opening.refine facts ok mem).2
  let ⟨same, kept, read, _⟩ :=
    ((ok.isolated facts).2.2.1 _ _ steps.history).2 _ _ tail.2
  have own := tail.2
  rw [same] at own
  have slot := facts.stable _ _ _ kept.1
  rw [same]
  refine ⟨rfl, slot, TreeStorage.kept view.1 (fun _ reach =>
    kept.1 _ (DirectoryMap.downstream reach)), ?_, kept,
    PhysicalDriver.protect facts valid link
      (.inr (.inr (.inl (Readers.Has.holds own)))), ?_, ?_⟩
  · intro tree eq p visit
    have old := view.1
    rw [eq] at old
    let reached := TreeStorage.reached old p visit
    have root : Reach (api f).config.links x.store (seed x.current.user.root)
        (TableBytes.number p) := DirectoryMap.downstream reached.1
    have bytes := kept.1 _ root
    exact ⟨(kept.2.2.1 _).mpr root, by rw [Live, bytes]; exact reached.2.1,
      congrArg (Option.map TableBytes.encode) bytes⟩
  · exact (GuardOps.law f y valid).2.2.held _ read.1
  · intro q answer
    rw [read.2.1, Api.present, slot]
    cases q <;> exact Iff.rfl

theorem agree (view : ViewAt f x h v)
    (left : Safe f x h v y t a) (right : Safe f x h v z u b) :
    Agreement f x y z a b := by
  refine ⟨fun q answer => (left.reply q answer).trans (right.reply q answer).symm,
    fun q _ _ p r =>
      ((left.reply q _).mp p).2.trans ((right.reply q _).mp r).2.symm, ?_, ?_⟩
  · intro absent q answer reply
    have yes := ((left.reply _ _).mp reply).1
    rw [absent] at yes
    cases yes
  · intro empty q
    have tree := view.1
    rw [empty] at tree
    have same : x.current.user.data = [] :=
      unique (f := f) ⟨h, v, tree, view.2⟩ (PublicMap.empty f _)
    rw [left.reply, right.reply, same, empty]
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem law : Law := by
  intro f x s ok mem
  have view : Tree f x.store ((bindingAt f x).getD none) x.current.user.data :=
    ok.current.backed.tree
  obtain ⟨h, v, tree, data⟩ := view
  have atStart : ViewAt f x h v := ⟨tree, data⟩
  refine ⟨h, v, atStart, fun _ _ _ _ _ => safe ok mem atStart, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ left right
  exact agree atStart (safe ok mem atStart left) (safe ok mem atStart right)

end MVCC.PublicIsolation
