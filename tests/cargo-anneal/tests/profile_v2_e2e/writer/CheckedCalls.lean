-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CheckedReturn
import TableInput
import TableBytes
import HitClock
import TracePaid

namespace CheckedCalls
open Trusted.MirSemantics Trusted.Framework Spec Dispatch TreeFlow Update Update.Machine
open Direct.Example (Cache backend initialCache)
open TableBytes (fresh empty grant)
open WriterPage (page)

open TableExample (start ready room)
open Hit (c key supply schedule held)

-- The page history stops before the one outstanding erase. The
-- resulting table must be ready after every permitted release.
example : Covers true c compareWords start key none schedule Hit.test
    (Hit.history held) supply 3600 := by
  refine joint ⟨schedule, some (.keep page 2)⟩ (laws.1 Hit.base)
    (Direct.Example.Pages.validBackend true) ready room
    (fun _ h => Or.inr (Hit.submit _ ⟨⟨_, some (.keep page 2)⟩, rfl, h⟩))
    ⟨.ordinary, rfl, rfl, rfl, fun _ _ _ h => by cases h⟩ rfl ?_
  constructor
  · change Hit.trial.cutting true c Hit.body Hit.before key _ = true
    rw [Plan.Trial.cutting, Plan.Trial.check, Bool.and_eq_true]
    exact ⟨rfl, Hit.checked⟩
  · obtain ⟨_, _, _, boot, run, _, reply⟩ :=
      EditCheck.Worker.accepted Hit.Deferred.prepared (init := Hit.init) Hit.checked
    obtain ⟨_, eq⟩ := EmptyEdit.recordedOut Hit.sequence boot run
    change (Hit.task.report Hit.method Hit.init).any
      (Memory.agrees Hit.resolve Hit.db) = true
    rw [reply, eq]
    redb_kernel_refl

section
open Hit.Deferred (descent clocked prepared intervals)

-- The pending token must still name the entire lent image. Changing
-- bytes outside the value's span also invalidates the lease.
private theorem current (db : Store) :
    Ordered.Edit.Leased Hit.resolve db Hit.publicReturn ↔
      db page = some Hit.image := by
  have resolves : Hit.resolve.writable Hit.publicReturn.callerMem
      (List.replicate 48 (.init 2 none)) = some (page, Hit.image) := by
    redb_kernel_refl
  constructor
  · intro loan
    exact loan _ _ _ _ page Hit.image rfl resolves
  · intro leased token lo len drop p bs actual read
    cases actual
    rw [resolves] at read
    cases read
    exact leased

example : ¬ Ordered.Edit.Leased Hit.resolve
    (PageLog.put Hit.db page (some (Hit.image.set 28 7))) Hit.publicReturn := by
  rw [current, PageLog.here]
  decide

-- Unfold the entry condition once, before specializing the engine.
private theorem seenAt {σ τ : Type} {w : EditCheck.Worker σ}
    {k d m init x} {db : Direct.Backend τ} {h : Payment.History τ}
    (boot : w.t.e.initial w.t.q x)
    (ok : h.Valid db ∧ Descent.Versioned.Aligned k d w.t.e w.t.id m w.b init
      db h w.t.visible (h.state 0) w.q (w.adapter h) w.t.pages w.t.f w.t.q) :
    Descent.Versioned.OnHistory k d w.t.e w.t.id m w.b init db h w.t.visible
      (h.state 0) w.q (w.adapter h) w.t.pages w.t.q x := by
  have checked := ok.2
  rw [Descent.Versioned.Aligned, boot] at checked
  exact checked

-- Read the recursive frames and the worker from the same invocation.
-- No erase is published at the public return. After every permitted
-- release the other row with the same value must still be present.
example :
    Memory.live Hit.resolve Hit.publicReturn = some (some (little 8 9)) ∧
    schedule.requests = [] ∧
    ∃ due, Memory.owed Hit.resolve Hit.publicReturn = some (some due) ∧
      (∃ y, Table.Release backend c held (some due) y) ∧
      ∀ y, Table.Release backend c held (some due) y →
        ∃ t : Table.Snapshot Cache, t.version = y ∧
          rows t.tree = [Hit.row 0 8, Hit.row 2 9] ∧
          Ordered.Edit.Published true c compareWords backend start key none
            (some ⟨page, 999, 2⟩) t := by
  obtain ⟨q, d, issued, link, _, native, _⟩ := (laws.1 Hit.base).2 _ backend
    (Direct.Example.Pages.validBackend true) start supply key none ready room
  have same : q = schedule := (issued (· = schedule)).mp
    (Or.inr (Hit.submit _ ⟨⟨schedule, some (.keep page 2)⟩, rfl, rfl⟩))
  have trace : d = descent := (Hit.interpreted link).1
  subst q d
  obtain ⟨_, _, _, _, found, ran, observed⟩ :=
    Descent.Versioned.Slot.sampled (w := Hit.task) (k := key) (d := descent)
      (db := backend) (init := Hit.init) (m := Hit.method) (h := Hit.history held)
      clocked rfl intervals
  have abi := Descent.Versioned.checkedAt (w := Hit.task) prepared
    Hit.checked found ran observed
  obtain ⟨_, x, out, boot, run, _⟩ :=
    EditCheck.Worker.accepted (init := Hit.init) prepared Hit.checked
  have eq := (EmptyEdit.recordedOut Hit.sequence boot run).2
  rw [eq] at run
  have obs := seenAt (w := Hit.task) boot abi
  obtain ⟨_, _, _, _, _, _, _, _, result⟩ :=
    native State TableExample.second.serviceCall x _ _ .ordinary boot
      (fun _ _ _ _ h => h.2) abi.1 obs _ run ((current Hit.db).mpr rfl)
  obtain ⟨old, root, due, header, _, owed, _, _, release, after⟩ := result
  have slot : Memory.root Hit.engine.program 11 Hit.input Hit.publicReturn.callerMem =
      some (some ⟨page, 999, 2⟩) := by redb_kernel_refl
  have charge : Memory.owed Hit.resolve Hit.publicReturn =
      some (some ⟨page, 1, some 8⟩) := by redb_kernel_refl
  cases Option.some.inj (slot.symm.trans header)
  cases Option.some.inj (charge.symm.trans owed)
  refine ⟨old, rfl, _, charge, release, ?_⟩
  intro y dropped
  obtain ⟨_, t, _, _, version, _, published⟩ := after y dropped
  exact ⟨t, version, published.change.exactRows.trans (by redb_kernel_refl), published⟩

end

section
open EmptyEdit (bytes base word slice wordTb sliceTb)
open Direct.Example.Pages (cmp)

private def Vacant {σ : Type} (t : EditCheck.Case σ) :=
  Covers t.fixed t.c (cmp t.fixed) empty bytes none Plan.idle.q t
    (Hit.history initialCache) grant 200

private theorem vacant {σ : Type} (t : EditCheck.Case σ) {post : Post}
    (program : Plan.Installed (removeId t.fixed) t.e)
    (entry : t.id = removeId t.fixed)
    (shape : t.c = if t.fixed then Direct.words base else Direct.slices base)
    (check : EmptyEdit.check t (remove t.fixed) = true)
    (run : EmptyEdit.ExampleRun t (remove t.fixed) post) : Vacant t := by
  have law : Laws t.fixed t.c (cmp t.fixed) := by
    rw [shape]
    cases t.fixed
    · exact laws.2 base
    · exact laws.1 base
  have contract : backend.Contract t.c := by
    intro x _ p out _ _
    exact ⟨⟨⟨_, _, false⟩, rfl, rfl⟩, fun _ change => change⟩
  have pages : TreeFlow.RemovePath.Inputs t.c Direct.Example.dir
      (backend.read initialCache) := by
    rw [shape]
    cases t.fixed <;> exact
      ⟨⟨by decide, fun _ h => (by cases h <;> decide), fun _ h => by cases h <;> decide⟩,
        fun _ _ _ _ h => (by cases h), fun _ _ h => by cases h⟩
  unfold Vacant
  refine covered Plan.idle law contract (fresh pages) ?_ (fun _ h => h)
    ⟨program, entry, rfl, rfl, fun _ _ _ h => by cases h⟩ rfl ?_ ?_
  · intro fixed
    rfl
  · unfold passes
    rw [Plan.Trial.cutting, Plan.Trial.check, Bool.and_eq_true]
    exact ⟨rfl, check⟩
  · obtain ⟨_, _, _, _, _, _, ⟨out, actual⟩, all⟩ := run
    obtain ⟨invoked, _, _, _, quiet, _⟩ := all out actual
    exact ⟨3600, out, invoked.2.2.1, quiet⟩

-- Both profiles must issue the same empty deletion with no writes,
-- even though their installed readers use different operand rules.
example : Vacant word ∧ Vacant wordTb ∧ Vacant slice ∧ Vacant sliceTb :=
  ⟨vacant word .ordinary rfl rfl EmptyEdit.wordCheck EmptyEdit.exercise.1.1,
    vacant wordTb .tagged rfl rfl EmptyEdit.wordTbCheck EmptyEdit.exercise.1.2,
    vacant slice .ordinary rfl rfl EmptyEdit.sliceCheck EmptyEdit.exercise.2.1,
    vacant sliceTb .tagged rfl rfl EmptyEdit.sliceTbCheck EmptyEdit.exercise.2.2⟩

end
end CheckedCalls

namespace FirstInsert
open Trusted.MirSemantics Trusted.Framework Spec Dispatch TreeFlow Update Update.Machine
open Direct.Example (Cache backend cfg)
open TableBytes (empty fresh grant)
open WriterPage (page)

private noncomputable def laterCall : Table.Invocation State Cache :=
  ⟨engine false, resume false, input false, (task false).adapter extended, grantPages⟩

private theorem observedAt {σ τ : Type} {d : Descent.Subcall} {e : Engine σ}
    {id m b init db h pos before q a pages reply query k} {x : σ}
    (seen : Descent.Versioned.Recorded k e id m b init db h pos before q
      (a : Adapter σ τ) pages reply query)
    (boot : e.initial query x) :
    Descent.Versioned.OnHistory k d e id m b init db h pos before q
      { a with service := Caller.serve e reply } pages query x := by
  have localABI := seen.aligned d
  rw [Descent.Versioned.Aligned, boot] at localABI
  exact localABI

-- The first insertion publishes a page that a later operation retires.
-- Get progress from the finite check of the insertion alone. Apply it
-- to the same raw caller with both operations in the physical history.
-- Only version one may supply the singleton map and length.
example :
    let i := laterCall
    let out := firstReturn false
    (∃ n, ∀ j, Caller.invoke i.e i.handler i.input (n+j) = some out) ∧
    (Ordered.Edit.through extended 1).accepts backend (c false) (schedule false) = true ∧
    extended.accepts backend (c false) (schedule false) = false ∧
    i.adapter.held out.callerMem = extended.state 1 ∧
    i.adapter.held out.callerMem ≠ extended.state 2 ∧
    ∃ t : Table.Snapshot Cache, t.version = extended.state 1 ∧
      Update.rows t.tree = [(key false, value false)] ∧
      Ordered.Edit.Published false (c false) compareBytes backend empty (key false)
        (some (value false)) (some ⟨page, 999, 1⟩) t := by
  obtain ⟨pages, valid, room⟩ := available false
  have space : Table.Space false (c false) compareBytes (byteSeparator none)
      backend empty grant (key false) (some (value false)) := ⟨valid, room⟩
  obtain ⟨q, d, issued, _, _, _, progress, _⟩ := (CheckedCalls.laws.2 cfg).2
    _ backend (Direct.Example.Pages.validBackend false) empty grant _ _ (fresh pages) space
  have same : q = schedule false := (issued (· = schedule false)).mp rfl
  subst q
  have ran := (EmptyEdit.recordedCall returnedSlices).1.2.2.1
  have checked : CheckedCalls.Covers false (c false) compareBytes empty (key false)
      (some (value false)) (schedule false) (test false) (history false) grant 3600 := by
    refine CheckedCalls.covered (Plan.spawn (c false) page spare (key false) (value false))
      (CheckedCalls.laws.2 cfg) (Direct.Example.Pages.validBackend false)
      (fresh pages) space (fun _ h => h)
      ⟨.ordinary, rfl, rfl, rfl, (prepared false).physical⟩ rfl ?_ ⟨3600, _, ran, rfl⟩
    change (Plan.Trial.mk (test false) backend (history false) 3600).adding false
      (c false) (body false) absent (key false) (value false)
      (Plan.spawn (c false) page spare (key false) (value false)) = true
    rw [Plan.Trial.adding, Plan.Trial.check, Bool.and_eq_true]
    exact ⟨(prepared false).checked, checkedSlices⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨x, boot, steps⟩, _⟩ := checked
  have seen := Descent.Versioned.through (k := key false) (w := task false)
    (init := init false) (h := extended) (ws := (history false).writes) prefixReady
    ⟨[(page, none)], rfl⟩ checkedSlices rfl
  obtain ⟨out, n, all, only, paid, held, result⟩ :=
    (progress State laterCall x extended (test false).visible .ordinary boot retiredAfter.1
      (observedAt (d := d) seen boot)).mp steps
  have eq := only 3600 _ ran
  subst out
  obtain ⟨_, root, due, header, _, owed, _, _, _, after⟩ :=
    result (by intro _ _ _ _ _ _ eq; cases eq)
  have slot : Memory.root (engine false).program (insertId false) (input false)
      (firstReturn false).callerMem = some (some ⟨page, 999, 1⟩) := by
    redb_kernel_refl
  have exactHeader := Option.some.inj (header.symm.trans slot)
  have clear : due = none := Option.some.inj (owed.symm.trans rfl)
  subst root due
  obtain ⟨_, t, _, _, version, _, published⟩ := after _ rfl
  refine ⟨⟨n, all⟩, paid, rfl, held, ?_, t, version.trans held,
    published.change.exactRows, published⟩
  intro bad
  have sameFlag : true = false := congrArg Cache.flag (held.symm.trans bad)
  cases sameFlag

end FirstInsert
