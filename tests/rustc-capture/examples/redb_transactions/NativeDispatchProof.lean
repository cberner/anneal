-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeDispatchClient
import WriterNativeProof

namespace MVCC.NativeDispatch
open Reclaim Isolation ServiceOps NativePrepare

variable {M : Type} {a : Api M} {x y : World M} {w offer : Draft M}
  {s t out : State} {quick failed : Bool} {req : Outcome.Request}
  {tracked : List Nat} {b : Flush} {r : Cancellation.Input}

theorem registered (mode : Full a x w s .deferred b t)
    (handoff : Register x w b t tracked failed out) (laws : Laws a)
    (ok : Valid a x) (link : Linked a x s) (live : x.active w)
    (closed : x.db.leak ≠ .openTable) (flushed : w.pending = none)
    (once : tracked.Nodup) :
    Driver.Loops.Executed x .deferred b ∧ Prepared a x w (.normal .deferred) b ∧
    DirectDrain.Finished a x w (.normal .deferred) b failed t tracked out := by
  let ⟨full, prep, align, current⟩ := mode.finish.normal ok link closed flushed mode.scan
  have eligible := (NativeSweep.full (mode.scan.supply link)).2
  have unarmed := (Run.refine mode.finish.operations ok.ready ok.sound
    link.aligned link.current eligible).2.2.2
  have empty := fun p => unarmed rfl p (link.privateOnly p)
  exact ⟨full, prep, DirectDrain.law _ _ _ _ _ _ _ _ _ _ laws ok live prep
    align current (fun _ => ⟨⟨once, handoff.owner⟩, empty⟩)
    (fun h => by cases h) handoff.returned⟩

theorem primary (prep : Prepared a x w (.normal .immediate) b)
    (link : Linked a (Driver.primary x w b) s)
    (room : fits (fresh (Driver.primary x w b).db)) (laws : Laws a)
    (ok : Valid a x) (live : x.active w) :
    NativePost.Primary a (Driver.primary x w b) s := by
  let y := Driver.primary x w b
  have first : Installed a x w (.normal .immediate) b false y :=
    (Isolation.Publication.done prep).installed laws ok live
  have free : Writers.continuable y.db := by
    refine ⟨?_, ?_, room⟩
    · rw [first.2.2.1]; rfl
    · rw [first.2.2.1]
      change (x.db.invalid || false) = false
      rw [(ok.writer w live).issued.2.2.2.2]
      rfl
  have base : y.base = (b.close w).version := first.2.2.2.2.2.2.2.2
  refine ⟨first.1, free, ?_, ?_, ?_, rfl, link⟩
  · change y.db.leak ≠ _
    rw [first.2.2.1]
    exact prep.closed
  · change y.source.id = y.current.user.id
    rw [first.2.2.2.1]; rfl
  · change y.current.user.id = y.base.user.id
    rw [first.2.2.2.1, base]

-- The service never disables this pass. Only a complete scan with no
-- callbacks or a successful second registration leaves a usable writer.
theorem succeeded {purge sweep} (policy : Outcome.Policy)
    (run : NativePost.RunPost a x s purge sweep y out)
    (good : Writers.invalidate (Outcome.Request.write policy sweep).expected = false) :
    NativePost.success sweep = true := by
  cases run with
  | interrupted => cases good
  | @scanned _ _ ps ids job _ _ _ _ _ =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      cases job with
      | save system io stored pin =>
        cases io with
        | true => cases good
        | false =>
          change pin.failed = false at good
          change (!pin.failed) = true
          rw [good]; rfl
      | _ => cases good

theorem Call.refine (op : Call a x w s tracked offer quick req y out)
    (laws : Laws a) (ok : Valid a x) (link : Linked a x s)
    (live : x.active w) (closed : x.db.leak ≠ .openTable)
    (flushed : w.pending = none) (once : tracked.Nodup) :
    Driver.Call a x w offer quick req y ∧
      (Writers.invalidate req.expected = false → Linked a y out) := by
  cases op with
  | record quick ops =>
    have empty := Run.refine ops ok.ready ok.sound link.aligned link.current
      ⟨.nil, fun _ h => by cases h⟩
    exact ⟨.record quick _ empty.1, fun h => by cases h⟩
  | interrupted b quick e possible mode stop ops =>
    let ⟨cut, calls⟩ := stop.cut ops ok link
    exact ⟨.preparation b quick e possible mode cut calls, fun h => by cases h⟩
  | disk b failure complete =>
    let ⟨full, prep, _⟩ := complete.finish.normal ok link closed flushed complete.scan
    exact ⟨.disk b failure prep full, fun h => by cases h⟩
  | io b quick mode complete =>
    let ⟨full, prep, _⟩ := complete.finish.normal ok link closed flushed complete.scan
    exact ⟨.barrier b quick mode prep full, fun h => by cases h⟩
  | lookup b quick mode complete handoff =>
    let ⟨full, prep, _⟩ := registered complete handoff laws ok link live closed flushed once
    exact ⟨.lookup b quick mode prep full, fun h => by cases h⟩
  | register b quick pin mode complete handoff =>
    let ⟨full, prep, result⟩ :=
      registered complete handoff laws ok link live closed flushed once
    exact ⟨.register b quick pin mode prep full, result.2.2.2⟩
  | durable b policy complete calls room post =>
    let ⟨full, prep, align, current⟩ :=
      complete.finish.normal ok link closed flushed complete.scan
    have sent := DirectDrain.law _ _ _ _ _ _ _ _ _ _ laws ok live prep align current
      (fun h => by cases h) (fun h => by cases h) calls
    have installed := primary prep (sent.2.2.2 rfl) room laws ok live
    rw [Cutoff.saveFloor] at post
    let ⟨next, final⟩ := NativePost.law _ _ _ _ _ _ _ _ laws installed post
    exact ⟨.durable b policy prep full room next,
      fun h => final (succeeded policy post h)⟩

theorem Commit.refine (op : Commit a x s w quick req y out)
    (laws : Laws a) (ok : Valid a x) (usable : Usable a x s) :
    Driver.Commit a x w quick req y ∧ Published x w quick req ∧ Usable a y out := by
  have derived : Driver.Commit a x w quick req y ∧
      (Writers.invalidate req.expected = false → Linked a y out) := by
    cases op with
    | directory quick m live mode closed ops =>
      have link := usable (ok.writer _ live).issued.2.2.2.2
      exact ⟨.directory quick m live mode closed
        (ops.actions ok.sound link.aligned.memory).1, fun h => by cases h⟩
    | flush data rest =>
      have link := usable (ok.writer _ data.live).issued.2.2.2.2
      let ⟨dir, next, once, _⟩ := data.flush ok link
      let ⟨call, stay⟩ := rest.refine laws (dir.stable laws ok).1 next rfl
        data.closed rfl once
      exact ⟨.flush dir call, stay⟩
  let ⟨enabled, done⟩ := derived.1.exit
  refine ⟨derived.1, ?_, ?_⟩
  · intro created restore
    have call := (WriterNative.commits M x.db w created quick restore x.changed req).1
      enabled
    exact ⟨call.1, call.2.2⟩
  · intro good
    rw [(done.ended laws ok).2.2.2.1] at good
    exact derived.2 (Bool.or_eq_false_iff.mp good).2

theorem Cancel.refine (op : Cancel a x s w r y out)
    (ok : Valid a x) (usable : Usable a x s) :
    Driver.Cancel a x w r y ∧ WriterNative.Across x.db w r.expected ∧ Linked a y out := by
  refine ⟨?_, WriterNative.both _ _ _, ?_⟩
  · cases op with
    | stop r live ops _ =>
      have link := usable (ok.writer _ live).issued.2.2.2.2
      exact .stop r live (ops.actions ok.sound link.aligned.memory).1
  cases op with
  | @stop w j alloc order t r live ops calls =>
    have link := usable (ok.writer _ live).issued.2.2.2.2
    let ⟨actions, align⟩ := ops.actions ok.sound link.aligned.memory
    let ⟨final, eq, _⟩ := actions.effect ok.sound
    have journal : (RollbackOps.result j r).journal = x.disk.journal := by
      rw [RollbackOps.choice]
      cases r.io with
      | true => exact eq rfl
      | false =>
        have back := final.roll final.accurate.1 (fun _ m => m)
        exact (back.2.1.2.1 rfl).trans (eq rfl)
    have work : (Driver.rolled x w j r).work =
        Work.start (RollbackOps.result j r) x.db.clock := by
      cases r with
      | mk cause io resize => cases io <;> cases cause <;> rfl
    have base : (Driver.rolled x w j r).window.durable = x.window.durable := by
      cases r with
      | mk cause io resize => cases io <;> cases cause <;> rfl
    constructor
    · rw [base, work]
      exact ⟨RollbackOps.unwind calls final align, sameJournal link.aligned.recent journal⟩
    · intro p flag rec hit
      rw [work] at hit
      exact link.current p flag rec (congrFun journal p ▸ hit)
    · intro p
      rw [work]; rfl

theorem law : Law :=
  fun _ _ _ _ laws ok usable =>
    ⟨fun _ _ _ _ _ op => op.refine laws ok usable,
      fun _ _ _ _ op => op.refine ok usable⟩

end MVCC.NativeDispatch
