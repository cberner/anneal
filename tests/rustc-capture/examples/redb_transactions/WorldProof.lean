-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import World
import PinProof
import QueryProof
import WriterProof

namespace MVCC.Isolation
open Reclaim

variable {M : Type} {a : Api M} {x : World M} {s : Snapshot M}

theorem vacant {l : Links} {st : Store} {p : Nat}
    (h : Reach l st (seed none) p) : False := by
  rcases h with ⟨_, path⟩
  induction path with
  | root entry =>
    let ⟨_, e, _⟩ := entry
    cases e
  | child _ _ _ ih => exact ih

theorem empty {m : M} {pool : Pool} (init : Starts a m pool) :
    Valid a (World.empty m pool) := by
  have inv : Inventory a.config.size 0 (World.empty m pool).disk := by
    refine ⟨⟨⟨init.1, (fun _ _ e => by cases e), ?_⟩, init.2.1, ?_⟩,
      fun _ _ e => by cases e⟩
    · intro _ _ h
      let ⟨_, e⟩ := h
      cases e
    · intro _ _ _ h
      let ⟨_, e⟩ := h
      cases e
  have reg : Registered a (World.empty m pool) ⟨0, none, m⟩ :=
    ⟨⟨init.2.2, fun _ h => False.elim (vacant h)⟩, Nat.le_refl _,
      fun h => False.elim (Nat.lt_irrefl _ h)⟩
  refine ⟨Sound.start inv 0, Readers.empty_valid, Saves.empty_ordered,
    ⟨List.nodup_nil, fun _ mem => by cases mem⟩, reg, reg,
    ?_, fun _ h => False.elim (vacant h),
    fun _ _ h => False.elim (vacant h), fun _ h => by cases h⟩
  intro s witness
  cases witness with
  | inl reader =>
    let ⟨_, _, e, _⟩ := reader
    cases e
  | inr saved => cases saved

theorem Valid.refs (ok : Valid a x) {id : Nat} :
    id ∈ x.window.refs ↔ ∃ s, x.holds s ∧ s.id = id :=
  witnesses ok.readers x.tracker id

theorem Valid.ready (ok : Valid a x) : Ready x.window := by
  refine ⟨ok.base.bound, ok.current.pending, ?_, ?_⟩
  · intro id h
    let ⟨s, held, eq⟩ := ok.refs.mp h
    subst id
    exact (ok.pins s held).bound
  · intro id h
    let ⟨s, held, eq⟩ := ok.refs.mp h
    subst id
    exact (ok.pins s held).pending

theorem Valid.read (ok : Valid a x) (laws : Laws a)
    (pin : x.holds s) : Read a x s := by
  have live := (ok.pins s pin).backed
  have safe := ok.sound.cow live.image
  exact ⟨ok.refs.mpr ⟨s, pin, rfl⟩, laws.result live.tree, safe,
    fun _ reach => safe.protectedPage reach⟩

theorem invariant : Invariant := by
  intro M a laws
  refine ⟨fun _ _ => empty, ?_⟩
  intro x ok
  refine ⟨ok.ready, fun _ => ok.read laws,
    fun w h => Writers.busy x.db (ok.writer w h).issued, ?_⟩
  intro bad openable
  have e := bad.symm.trans openable.2.1
  cases e

theorem Backed.keep {d t : Disk} (h : Backed a d s) (laws : Laws a)
    (keep : Unchanged a.config.links d t (userView s)) : Backed a t s :=
  ⟨laws.frame _ _ _ _ h.tree keep.2.1, keep.1⟩

theorem Backed.steps {irr : Option Nat} {h j : Work}
    (old : Backed a h.disk s) (laws : Laws a) {now id}
    (run : Effect a.config now id irr h j) : Backed a j.disk s := by
  have need : Required irr (userView s) := by
    cases irr with
    | none => exact True.intro
    | some _ => exact .inl rfl
  exact old.keep laws (run.2.2 _ need old.image).2.2

theorem Valid.stays {y : World M} (ok : Valid a x)
    (eq : y.store = x.store) : Keeps a x y := by
  intro s ref
  rw [eq]
  exact (Frame.refl _ _ _).preserves ((ok.pins s ref).backed.image.covered
    ok.sound.inventory)

end MVCC.Isolation
