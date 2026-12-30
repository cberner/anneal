-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RequestDirectory
import PageEventsProof
import OwnershipImageProof
import GrantImageProof

namespace MVCC.PageRoutes
open PublicMap PageEvents TableBytes Reclaim
open MemoryOps (State)

variable {f : File} {s : Spec.Store} {h i : Work} {x z : State} {p : Spec.Page}
  {now id : Nat}

theorem permitted {x : State} {n site fit} (edit : PageCalls.Edit x n site fit) :
    ∀ other b, Gates.enabled other b = true → PageCalls.Edit x n other b := by
  have eq := (PageCalls.decisions x n).2.1
  have allowed := (eq site fit).mp edit
  rw [MemoryOps.allowed, Gates.law.1] at allowed
  intro other b enabled
  apply (eq other b).mpr
  rw [MemoryOps.allowed, Gates.law.1, enabled]
  cases own : Shards.contains x.privateSet n
  · rw [own] at allowed
    exact False.elim (Gates.fallback _ (Option.some.inj allowed))
  · rfl

theorem retirement {p b}
    (removed : PageCalls.Removed x p b)
    (result : h.ledger.retire p = some (if b then .freed else .deferred)) :
    Attached h x p z .retire := by
  have answers := (PageCalls.law.1 x p).2.2.1
  have fixed := (answers b).mp removed
  obtain ⟨s, bound, seen⟩ := removed
  refine ⟨b, s, bound, seen, result, ?_⟩
  intro g low
  have machine := (OwnershipImage.law.2.2 g low x p).2
  constructor
  · obtain ⟨i, a, r, entered⟩ := machine.1
    have agree := (answers r).mp (machine.2 _ _ _ _ _ entered).1
    exact ⟨i, a, agree.symm.trans fixed ▸ entered⟩
  intro M N i a r entered
  have completed := machine.2 _ _ i a r entered
  exact ⟨((answers r).mp completed.1).symm.trans fixed, completed.2 s bound⟩

theorem action {d : PageLog.Directory} {op : PageLog.Op} {out : Option Spec.Bytes}
    (sound : Sound (api f).config now id h) (aligned : MemoryOps.Aligned (api f).config h x)
    (track : Tracks s d) (fresh : kind p op = .allocate → PageLog.Fresh d p)
    (image : PageLog.effect f.format s p op = some out)
    (call : Apply f s h x ⟨p, out⟩ i z) :
    Action f s h x p (kind p op) out i z ∧ Attached h x (number p) z (kind p op) := by
  have checked := PageCalls.law.2 _ _ _ _ _ sound aligned (number p)
  have retired := (written image).2
  cases call with
  | issue _ bs valid empty grant size =>
    have auth := GrantFrames.grant grant
    have work := (aligned.grant sound auth.1).2
    have req : kind p op = .allocate := by
      cases role : kind p op with
      | allocate => rfl
      | edit => exact False.elim (live image role empty)
      | retire => cases retired.mpr role
    rw [req]
    refine ⟨.allocate empty work ⟨_, _, _, ⟨_, grant⟩, auth.1, auth.2.1, rfl, rfl⟩, ?_⟩
    obtain ⟨a, bound, _, result⟩ := grant
    have miss := GrantImage.absentFromSet aligned work
    exact ⟨_, _, _, a, bound, result, rfl,
      OwnershipImage.record ((ShardDevice.law _ _).2.2 miss) bound.entry.record⟩
  | write _ bs site fit valid held edit size =>
    have req : kind p op = .edit := by
      cases role : kind p op with
      | edit => rfl
      | allocate => exact False.elim (held (absent track (fresh role)))
      | retire => cases retired.mpr role
    rw [req]
    refine ⟨.edit held (checked.edit _ _ edit).1 (permitted edit), ?_⟩
    obtain ⟨stack, record⟩ := edit
    exact ⟨site, fit, stack, record, fun g low fits =>
      ⟨OwnershipImage.law.2.1 g low _ _,
       (OwnershipImage.law.2.2 g low _ _).1 _ _ stack fits record⟩⟩
  | release _ valid held removed released =>
    rw [retired.mp rfl]
    have result := checked.release true removed
    exact ⟨.free held result released, retirement removed result⟩
  | defer _ valid held table removed =>
    rw [retired.mp rfl]
    have result := checked.release false removed
    exact ⟨.queue held result, retirement removed result⟩

end MVCC.PageRoutes
