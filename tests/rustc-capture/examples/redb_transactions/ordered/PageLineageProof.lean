-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageLineageClient
import PageEventsProof
import MemoryOpsProof

namespace MVCC.PageLineage
open PublicMap Reclaim PageEvents TableBytes

variable {f : File} {now id : Nat} {h i j : Work} {x y z : MemoryOps.State}
  {e : Delivery} {v : PageEvents.Version} {old : Spec.Store}

theorem step (ok : Sound (api f).config now id h)
    (link : MemoryOps.Aligned (api f).config h x) (apply : Apply f old h x e j y) :
    e.target.valid ∧
    (∀ q, number e.target ≠ q → q ∈ h.ledger.members → q ∈ j.ledger.members) ∧
    (∀ bs, e.image = some bs → number e.target ∈ j.ledger.members) := by
  cases apply with
  | issue p bs valid _ _ _ =>
    exact ⟨valid, fun _ _ m => .tail _ m, fun _ _ => .head _⟩
  | write p bs site fit valid _ edit _ =>
    have own := (PageCalls.law.2 _ _ _ _ _ ok link (number p)).edit site fit edit
    exact ⟨valid, fun _ _ m => m, fun _ _ => own.1⟩
  | release p valid _ _ _ =>
    exact ⟨valid, fun _ ne m => (remove_iff _).mpr ⟨m, Ne.symm ne⟩,
      fun _ eq => by cases eq⟩
  | defer p valid _ _ _ =>
    exact ⟨valid, fun _ _ m => m, fun _ eq => by cases eq⟩

theorem carry (ok : Sound (api f).config now id h)
    (link : MemoryOps.Aligned (api f).config h x) (trace : Run f old h x v j y)
    (start : Consistent h.disk.arena.store old) :
    ∀ p bs, readAt old v p = some bs → Origin old v j p := by
  induction trace with
  | nil => exact fun _ _ _ => .inr ⟨rfl, fun _ m => by cases m⟩
  | @step before i t endState _ e previous call ih =>
    have earlier := (previous.refine start).1.actions ok link
    have details := step (earlier.1.effect ok).1 earlier.2 call
    intro p bs found
    have latest := (Run.step previous call).refine start
    have safe := (latest.2 p bs found).1
    rw [snoc, applyOne, PageLog.put] at found
    cases Nat.decEq (number p) (number e.target) with
    | isTrue eq =>
      have same := (address safe).symm.trans
        ((congrArg atPage eq).trans (address details.1))
      subst p
      rw [ite_eq_left ⟨rfl, rfl, rfl⟩] at found
      exact .inl (details.2.2 _ found)
    | isFalse ne =>
      have diff : ¬(p.region = e.target.region ∧ p.index = e.target.index ∧
          p.order = e.target.order) := by
        intro same
        apply ne
        rw [number, number, same.1, same.2.1, same.2.2]
      rw [ite_eq_right diff] at found
      cases ih p bs found with
      | inl own => exact .inl (details.2.1 _ (Ne.symm ne) own)
      | inr kept =>
        refine .inr ⟨?_, ?_⟩
        · rw [snoc, applyOne, PageLog.put, ite_eq_right diff, kept.1]
        · intro d mem
          cases List.mem_append.mp mem with
          | inl past => exact kept.2 d past
          | inr last => rw [List.eq_of_mem_singleton last]; exact ne

theorem untouched (run : Run f old h x v j y) (p : Nat)
    (off : ∀ e ∈ v, p ≠ number e.target) :
    j.disk.arena.store p = h.disk.arena.store p := by
  induction run with
  | nil => rfl
  | @step _ _ _ _ _ e _ call ih =>
    have ne := off e (List.mem_append_right _ (.head _))
    have prev := ih (fun _ mem => off _ (List.mem_append_left _ mem))
    cases call with
    | issue | write | release => exact (Pages.away _ _ ne).trans prev
    | defer => exact prev

theorem preserve (run : Run f old h x v j y) (r : Root) (links : Links)
    (off : Unaffected v h.disk.arena.store r links) :
    Frame links (seed r) h.disk.arena.store j.disk.arena.store :=
  fun p reached => untouched run p (fun e mem eq => off e mem (eq ▸ reached))

theorem law : Law :=
  fun _ _ _ _ _ _ _ _ _ ok link trace => ⟨carry ok link trace, preserve trace⟩

end MVCC.PageLineage
