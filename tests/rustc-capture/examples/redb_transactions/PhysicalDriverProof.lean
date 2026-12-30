-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PhysicalDriverClient
import PaginationProof

namespace MVCC.PhysicalDriver
open Reclaim Isolation
open ServiceOps (State)
open NativePrepare (Linked)
open NativeDispatch (Usable)

variable {M : Type} {a : Api M} {x y : World M} {s t : State}
  {w : Draft M} {i : Driver.Input M} {xs : List (Driver.Input M)}
  {h j : Work} {u v : MemoryOps.State}

theorem starts {m bits pool} (init : beginWith a m pool bits) :
    Valid a (World.empty m pool) ∧ Linked a (World.empty m pool) (initial bits pool) :=
  let ok := empty init.1
  ⟨ok, ⟨⟨⟨init.2.1, Buddy.reflexive _ _, init.2.2, ⟨_, Shards.initial 0⟩,
      PageTracking.ignored _⟩, Unpersisted.reset ok.sound.inventory⟩,
    (fun _ hit => by cases hit), fun _ => rfl⟩⟩

theorem restart (before : Linked a x s) :
    Linked a x.start (newWriter s) :=
  let m := before.aligned.memory
  ⟨⟨⟨m.hash, m.blocks, m.contents, ⟨_, Shards.initial _⟩,
    .nil, fun _ h => by cases h⟩, before.aligned.recent⟩, before.current, fun _ => rfl⟩

theorem failed (issued : Bool) (before : Linked a x s) :
    Linked a (x.failedStart issued) { s with alloc := RollbackOps.discard s.alloc } := by
  let m := before.aligned.memory
  cases issued <;>
    exact ⟨⟨⟨m.hash, m.blocks, m.contents, ⟨_, Shards.initial _⟩,
      PageTracking.ignored _⟩, before.aligned.recent⟩, before.current, fun _ => rfl⟩

theorem same (link : Linked a x s) (mem : MemoryOps.Aligned a.config j u)
    (journal : j.disk.journal = x.disk.journal) (privateOnly : ∀ p, j.adopted p = none)
    (work : y.work = j) (base : y.window.durable = x.window.durable) :
    Linked a y { s with alloc := u } := by
  constructor
  · rw [work, base]
    exact ⟨mem, ServiceOps.sameJournal link.aligned.recent journal⟩
  · rw [work]
    intro p flag record entry
    rw [journal] at entry
    exact link.current p flag record entry
  · rw [work]; exact privateOnly

theorem privateCalls (ok : Valid a x) (link : Linked a x s)
    (calls : MemoryOps.Run a.config x.work s.alloc j u)
    (work : y.work = j) (base : y.window.durable = x.window.durable) :
    Actions a.config none x.work j ∧ Linked a y { s with alloc := u } := by
  let ⟨ops, mem⟩ := calls.actions ok.sound link.aligned.memory
  exact ⟨ops, same link mem ((ops.effect ok.sound).2.1 rfl)
    (NativePrepare.noAdoption calls link.privateOnly) work base⟩

theorem ChangeOf.edit {c : Change M} (change : ChangeOf a x w j c)
    (live : x.active w) (ops : Actions a.config none x.work j) :
    Mutation a x c (x.edit w c j) := by
  cases change with
  | update k v old dir table m sys found tree =>
    exact .update k v old dir table m sys live ops found tree
  | bulk ps dir sys pending m effects tree =>
    exact .bulk ps dir sys pending m live ops effects tree
  | move root sys pending found tree =>
    exact .move root sys pending live ops found tree

theorem undoPrivate {ps : List Nat} (empty : ∀ p, h.adopted p = none) :
    ∀ p, (undo h ps).adopted p = none := by
  induction ps generalizing h with
  | nil => exact empty
  | cons p ps ih =>
    exact ih (h := h.free p) (fun _ => by simp [Work.free, erase, empty])

theorem restore {ps reset} {p : Savepoint M} {root : Root} (ok : Valid a x)
    (link : Linked a x s) (live : x.active w) (saved : x.tracker.saves.Usable p)
    (back : RollbackOps.Restore x.work s.alloc reset u)
    (copy : RestoreRows.Copy x s.pending p.snap.id ps)
    (calls : MemoryOps.Run a.config (undo x.work reset) { u with restored := ps } j v) :
    Mutation a x (restored p root j) (x.restore w p root j) ∧
    RestoreRows.Requeued x s p.snap.id ps ∧
    Linked a (x.restore w p root j) { s with alloc := v } := by
  let ⟨once, own, roll, aligned⟩ := RollbackOps.restored back ok.sound link.aligned.memory
  let ready := roll.2.1
  let ⟨ops, mem⟩ := calls.actions ready.1
    ⟨aligned.hash, aligned.blocks, aligned.contents, aligned.shards, aligned.tracker⟩
  have journal := ((ops.effect ready.1).2.1 rfl).trans (ready.2.1 rfl)
  exact ⟨.restore p root reset live saved once own ops,
    RestoreRows.law _ _ _ _ _ _ ok link copy,
    same link mem journal (NativePrepare.noAdoption calls (undoPrivate link.privateOnly))
      rfl rfl⟩

theorem unchanged (link : Usable a x s)
    (work : y.work = x.work) (base : y.window.durable = x.window.durable)
    (latch : y.db.invalid = x.db.invalid) : Usable a y s := by
  intro good
  have old := link (latch ▸ good)
  constructor
  · rw [work, base]; exact old.aligned
  · rw [work]; exact old.current
  · rw [work]; exact old.privateOnly

theorem paginated (parts : Nat → Nat) (link : Linked a x s) :
    Linked a (x.paginate parts) s := by
  let prior := link.aligned.recent
  let m := link.aligned.memory
  refine ⟨⟨⟨m.hash, m.blocks, m.contents, m.shards, m.tracker⟩,
    ⟨?_, ?_, prior.index, prior.once, ?_⟩⟩, ?_, link.privateOnly⟩
  · intro p
    rw [prior.live]
    change Unpersisted.recent _ x.disk.journal p =
      Unpersisted.recent _ (x.paginate parts).disk.journal p
    unfold Unpersisted.recent
    rw [World.pagination]
    cases x.disk.journal p <;> rfl
  · intro p
    rw [prior.system]
    change Unpersisted.postPage _ x.disk.journal p =
      Unpersisted.postPage _ (x.paginate parts).disk.journal p
    unfold Unpersisted.postPage Unpersisted.recent
    rw [World.pagination]
    cases x.disk.journal p <;> rfl
  · intro p id found
    obtain ⟨hit, v, entry, family, born⟩ := prior.stored _ _ found
    exact ⟨hit, _, World.paginated entry parts, family, born⟩
  · intro p flag v entry
    obtain ⟨u, old, rfl⟩ := World.original entry
    change u.retired.map _ = none
    rw [link.current p flag u old, Option.map_none]

theorem Invoke.refine (op : Invoke a x s i y t) (laws : Laws a)
    (ok : Valid a x) (link : Usable a x s) : Driver.Invoke a x i y ∧ Usable a y t := by
  cases op with
  | read access =>
    refine ⟨.client (.read access) True.intro, ?_⟩
    cases access <;> exact unchanged link rfl rfl rfl
  | start slot =>
    exact ⟨.client (.start slot) True.intro, fun _ => restart (link slot.2.1)⟩
  | failedStart issued slot =>
    exact ⟨.client (.admin (.failedStart issued slot)) True.intro,
      fun _ => failed issued (link slot.2.1)⟩
  | inspect q answer live seen =>
    exact ⟨.client (.inspect q answer live seen) True.intro, unchanged link rfl rfl rfl⟩
  | openTable live found =>
    exact ⟨.client (.admin (.openTable live found)) True.intro, unchanged link rfl rfl rfl⟩
  | forget table live =>
    exact ⟨.client (.admin (.forget table live)) True.intro, unchanged link rfl rfl rfl⟩
  | save own live clean =>
    exact ⟨.client (.admin (.save own live clean)) True.intro, unchanged link rfl rfl rfl⟩
  | drop n =>
    exact ⟨.client (.admin (.drop n)) True.intro, unchanged link rfl rfl rfl⟩
  | delete active mem persistent =>
    exact ⟨.client (.admin (.delete active mem persistent)) True.intro,
      unchanged link rfl rfl rfl⟩
  | paginate rows live _ =>
    exact ⟨.client (.admin (.paginate (part rows) live)) True.intro,
      fun usable => paginated _ (link usable)⟩
  | @system w j t root live ops frame =>
    let ⟨actions, next⟩ := privateCalls (y := metadata x w root j) ok
      (link (ok.writer w live).issued.2.2.2.2) ops rfl rfl
    exact ⟨.client (.admin (.system root live actions frame)) True.intro, fun _ => next⟩
  | @change w j t c live ops edit =>
    let ⟨actions, next⟩ := privateCalls (y := x.edit w c j) ok
      (link (ok.writer w live).issued.2.2.2.2) ops rfl rfl
    exact ⟨.client (.change (edit.edit live actions)) True.intro, fun _ => next⟩
  | restore p root live saved back copy ops =>
    let ⟨edit, _, next⟩ := PhysicalDriver.restore (root := root) ok
      (link (ok.writer _ live).issued.2.2.2.2) live saved back copy ops
    exact ⟨.client (.change edit) True.intro, fun _ => next⟩
  | commit op =>
    let ⟨step, _, next⟩ := op.refine laws ok link
    exact ⟨.commit step, next⟩
  | cancel op =>
    let ⟨step, _, next⟩ := op.refine ok link
    exact ⟨.cancel step, fun _ => next⟩

theorem protect {v : Snapshot M} (laws : Laws a) (ok : Valid a x)
    (link : Usable a x s) (pin : Protects x v) : Protected a x s v := by
  have permission := ok.permissions laws pin
  refine ⟨permission, ?_⟩
  intro good
  have mem := (link good).aligned.memory
  have bytes := (protectedView ok pin).1.image
  constructor
  · intro p hit
    have check := ((mem.decisions ok.sound).2.2 p).2.2 _ bytes
    exact ⟨((check .insert true).2.2 hit).2, fun site fit => ((check site fit).2.2 hit).1⟩
  · intro p b free issue
    have grant := (mem.grant ok.sound issue).1
    exact (permission.2.2.2.2 (.direct .immediate) [] _ .done).2.2 _ _ grant

theorem Run.refine (run : Run a x s xs y t) (laws : Laws a)
    (ok : Valid a x) (link : Usable a x s) :
    Driver.Run a x xs y ∧ Valid a y ∧ Usable a y t := by
  induction run with
  | nil => exact ⟨.nil, ok, link⟩
  | snoc _ op ih =>
    let ⟨step, next⟩ := op.refine laws ih.2.1 ih.2.2
    exact ⟨ih.1.snoc step, (step.step.valid laws ih.2.1).1, next⟩

theorem law : Law := by
  intro M a laws
  refine ⟨fun _ _ _ => starts, ?_⟩
  intro x s xs y t ok link run
  let ⟨actions, valid, final⟩ := run.refine laws ok link
  exact ⟨actions, actions.history, valid, final, fun _ => protect laws valid final,
    fun _ _ _ step => step.refine laws valid final⟩

end MVCC.PhysicalDriver
