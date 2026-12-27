-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Dispatch
import ContinuationProof
import SweepTraceProof
import BoundaryProof

namespace MVCC.Isolation.Driver
open Reclaim Writers

variable {M : Type} {a : Api M} {x y : World M} {draft w : Draft M}
  {quick : Bool} {req : Outcome.Request} {r : Cancellation.Input}

theorem enabled (good : req.possible (ReturnCode.policy quick x.db.repair) = true)
    (mode : allowed x req.mode) :
    Outcome.Enabled (ReturnCode.policy quick x.db.repair) x.changed req := by
  refine ⟨good, ?_⟩
  intro deferred
  rw [deferred] at mode
  exact mode.clean

theorem Call.exit (call : Call a x draft w quick req y)
    (live : x.active draft) (closed : x.db.leak ≠ .openTable) :
    Outcome.Enabled (ReturnCode.policy quick x.db.repair) x.changed req ∧
    (writes req.expected = true ∨ ∃ m, req.expected = .before m) ∧
    Exit a x w req.expected y := by
  cases call with
  | record quick present ops =>
    exact ⟨enabled rfl (fun h => by cases h), .inr ⟨_, rfl⟩,
      .before _ present live (fun h => by cases h) closed ops []⟩
  | preparation b quick early possible mode _ ops =>
    exact ⟨enabled possible mode, .inr ⟨_, rfl⟩,
      .before _ b.present live mode closed ops b.processed⟩
  | disk b failure ready _ =>
    exact ⟨enabled rfl (fun h => by cases h), .inr ⟨_, rfl⟩,
      .refused .immediate b live (fun h => by cases h) ready⟩
  | barrier b quick mode ready _ =>
    exact ⟨enabled rfl mode, .inr ⟨_, rfl⟩, .refused .deferred b live mode ready⟩
  | lookup b quick mode ready _ =>
    exact ⟨enabled rfl mode, .inl rfl, .installed .deferred b true live mode (.done ready)⟩
  | register b quick pin mode ready _ =>
    exact ⟨enabled rfl mode, .inl rfl,
      .installed .deferred b pin.failed live mode (.done ready)⟩
  | @durable sweep z b cfg ready _ room post =>
    refine ⟨enabled rfl (fun h => by cases h), .inl ?_,
      (postLaw _ _ _ _ _ _ _ _ live ready room post).2⟩
    cases sweep with
    | freed _ _ _ job =>
      cases job with
      | save _ io _ _ => cases io <;> rfl
      | _ => rfl
    | _ => rfl

theorem Commit.exit (op : Commit a x w quick req y) :
    Outcome.Enabled (ReturnCode.policy quick x.db.repair) x.changed req ∧
    Exit a x w req.expected y := by
  cases op with
  | directory quick mode live allow closed ops =>
    exact ⟨enabled rfl allow, .early mode live allow closed ops⟩
  | flush data rest =>
    let ⟨possible, kind, done⟩ := rest.exit rfl data.closed
    exact ⟨possible, .flush data kind done⟩

theorem Commit.memory (op : Commit a x w quick req y) (laws : Laws a)
    (ok : Valid a x) : AtMemory a x y w quick req := by
  intro reached
  cases op with
  | directory => cases reached
  | @flush draft directory _ j _ _ _ _ data rest =>
    have valid := (data.stable laws ok).1
    cases rest with
    | record | preparation => cases reached
    | disk b _ ready run =>
      have full := Loops.executed.mp run
      exact ⟨_, _, _, _, b, data, rfl, ready, full, full.swept ready, rfl, rfl⟩
    | barrier b _ _ ready run =>
      have full := Loops.executed.mp run
      exact ⟨_, _, _, _, b, data, rfl, ready, full, full.swept ready, rfl, rfl⟩
    | lookup b _ _ ready run =>
      have full := Loops.executed.mp run
      exact ⟨_, _, _, _, b, data, rfl, ready, full, full.swept ready, rfl,
        (Publication.done (failed := true) ready).installed laws valid rfl⟩
    | register b _ pin _ ready run =>
      have full := Loops.executed.mp run
      exact ⟨_, _, _, _, b, data, rfl, ready, full, full.swept ready, rfl,
        (Publication.done (failed := pin.failed) ready).installed laws valid rfl⟩
    | durable b cfg ready run room post =>
      have full := Loops.executed.mp run
      have done := full.swept ready
      have installed := (Publication.done (failed := false) ready).installed laws valid rfl
      exact ⟨_, _, _, _, b, data, rfl, ready, full, done, rfl, installed,
        done.firstPass ready valid rfl, post,
        (postLaw M a (x.flushed draft directory j)
          (finishData draft directory j.ledger.members) b cfg _ _ rfl ready room post).1⟩

theorem Commit.intermediate (op : Commit a x w quick req y) (laws : Laws a)
    (ok : Valid a x) : Intermediate a x y w quick req := by
  cases req with
  | preparation e =>
    cases op with
    | flush data call =>
      cases call with
      | preparation b _ _ possible mode hit ops =>
        refine ⟨_, _, _, _, b, data, rfl, Loops.capture _ _ possible,
          Loops.cut hit, ops, ?_, rfl⟩
        intro p prior k entry retired
        refine ⟨fun absent => ?_, ops.callbacks.removed p⟩
        by_cases mem : p ∈ b.extracted
        · exact mem
        · have still := ops.callbacks.untouched p prior k entry retired mem
          change b.finalWork.disk.journal p = none at absent
          rw [absent] at still
          cases still
  | _ => exact op.memory laws ok

theorem Cancel.exit (op : Cancel a x w r y) : Exit a x w r.expected y := by
  cases op with
  | @stop draft j _ live ops =>
    have legal := (Cancellation.law M x.db draft r).1
    cases r with
    | mk cause io resize =>
      cases io with
      | false => exact .cancel cause _ live legal ops
      | true =>
        cases cause with
        | implicitDrop => exact .storage live ops
        | explicitAbort | poisoned => exact .cancel _ _ live legal ops

theorem dispatchLaw : DispatchLaw := by
  intro M a x w y laws ok
  constructor
  · intro quick req op
    let ⟨possible, path⟩ := op.exit
    refine ⟨path, ?_, op.intermediate laws ok⟩
    unfold Effects
    rw [(path.ended laws ok).2.2.2.1]
    exact ⟨possible, rfl, fun restore =>
      ((Outcome.law M x.db w quick restore x.changed req).1 possible).1⟩
  · intro r op
    refine ⟨op.exit, ?_⟩
    rw [(op.exit.ended laws ok).2.2.2.1]
    exact (Cancellation.law M x.db w r).2.1

end MVCC.Isolation.Driver
