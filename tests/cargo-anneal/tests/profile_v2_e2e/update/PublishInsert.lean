-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishBatch
import PublishSplice
import FrameStack
import Init.Data.BitVec.Lemmas

namespace Update.Publish
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog

theorem decoded (r : Result) : decode (success r.arg) = some r := by
  obtain ⟨⟨p, a⟩, extra, ins, old⟩ := r
  cases extra with
  | none =>
    cases old <;> exact congrArg
      (fun n => some (Result.mk (p, n) none ins _))
      (show BitVec.ofNat 128 a.toNat = a by simp)
  | some e =>
    obtain ⟨k, q, b⟩ := e
    have h : ((p, BitVec.ofNat 128 a.toNat),
        some (k, q, BitVec.ofNat 128 b.toNat)) = ((p, a), some (k, q, b)) := by simp
    cases old <;> exact congrArg (fun x => some (Result.mk x.1 x.2 ins _)) h

-- Used only in the proof. Extract the initial contents of builder
-- leases and check that they equal the local input reservations.
private def buffers : List Request → List Bytes
  | [] => []
  | ⟨_, .buildLeaf buf _⟩ :: rs | ⟨_, .buildBranch buf _ _ _⟩ :: rs =>
    buf :: buffers rs
  | _ :: rs => buffers rs

private theorem leaf {byte prior t s rs x} (localRun : Frame.Leaf byte prior t s rs x) :
    leafWrites t (buffers rs) x = some rs := by
  cases localRun with
  | edit =>
    cases t with
    | mk a right own found kv l r => cases found <;> rfl
  | copy => exact rfl
  | large g _ _ _ _ | append g _ _ _ _ => exact rfl
  | single g last => exact wholeWrites byte prior t g last
  | both g h k last => exact splitWrites byte prior t g h k last

private theorem branch {byte l r rs x} (localRun : Frame.Parent byte l r rs x) :
    branchWrites l (buffers rs) x (success r.arg) = some rs := by
  have sum : BitVec.ofNat 128 r.left.2.toNat = r.left.2 := by simp
  cases localRun with
  | same => exact rfl
  | patch =>
    exact congrArg (fun s => some
      [Request.mk l.p (.redirect l.a.ps l.a.ks l.i r.left.1 s)]) sum
  | clone g =>
    exact congrArg (fun s => some
      [Request.mk g.p (.copyBranch l.p l.a.ps l.a.ks),
       Request.mk g.p (.redirect l.a.ps l.a.ks l.i r.left.1 s),
       Request.mk l.p .retire]) sum
  | single k y g child start =>
    simp only [branchWrites, Frame.built, decoded, bind, Option.bind, child]
    exact wholeParts byte _ g start
  | both k y g h child start =>
    simp only [branchWrites, Frame.split, decoded, bind, Option.bind, child]
    exact splitParts byte _ g h start

private theorem logs {byte prior s w ps}
    (served : Frame.Layers byte prior s w ps) :
    ∀ ys, Frame.Reports ps ys → writes (context w) ps ys = some w.up.rs := by
  induction served with
  | tip t e localRun =>
    have eq := leaf localRun
    have h : buffers (e.apply t).2 = leafBuffers e := by
      cases t with
      | mk a right own found kv l r => cases found <;> cases e <;> rfl
    rw [h] at eq
    intro ys reported
    cases ys with
    | nil => cases reported
    | cons y ys =>
      cases ys with
      | nil => exact eq
      | cons => cases reported.2
  | @up l e lower ps x r child answer controller ih =>
    have decoded := branch controller
    have h : buffers (e.apply l lower.up.r).2 = branchBuffers e := by
      cases e <;> rfl
    rw [h] at decoded
    intro ys reported
    cases ys with
    | nil => cases reported
    | cons y ys =>
      have returned := answer.2 ys reported.2
      have steps := ih ys reported.2
      rw [context, writes, returned]
      dsimp only [bind, Option.bind]
      rw [steps]
      dsimp only
      rw [decoded]
      rfl

theorem issued {byte prior d s t base a right ids rs ps w}
    (sent : Frame.Issued byte prior d s t base a right ids rs ps)
    (served : Frame.Layers byte prior s w ps) :
    ∀ ys, Frame.pushed ps ys → writes (context w) ps ys = some w.up.rs :=
  fun ys ran => logs served ys ((Frame.pushing sent _).mpr ran)

end Update.Publish
