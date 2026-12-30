-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageEventsClient
import GrantFramesProof
import MarkFramesProof
import TableBytesProof
import LookupHeight

namespace MVCC.PageEvents
open Reclaim PublicMap TableBytes
open MemoryOps (State)

variable {f : File} {s : Store} {start : Spec.Store} {h i j : Work}
  {x y z : State} {e : Delivery} {v : Version}

theorem snoc (s : Spec.Store) (v : Version) (e : Delivery) :
    readAt s (v ++ [e]) = applyOne (readAt s v) e := by
  rw [readAt, List.foldl_append]
  rfl

theorem contract (start : Spec.Store) (c : Spec.Config) : (backend start).Contract c := by
  intro v _ p out _ _
  refine ⟨⟨_, rfl⟩, ?_⟩
  intro next step
  have eq : next = v ++ [⟨p, out⟩] := step
  subst next
  refine ⟨snoc _ _ _, ?_⟩
  funext q
  change Direct.mark (readAt start (v ++ [⟨p, out⟩]) q) = _
  rw [snoc]
  change Direct.mark (PageLog.put (readAt start v) p out q) =
    PageLog.put (fun k => Direct.mark (readAt start v k)) p (Direct.mark out) q
  unfold PageLog.put
  by_cases same : q.region = p.region ∧ q.index = p.index ∧ q.order = p.order
  · rw [ite_eq_left same, ite_eq_left same]
  · rw [ite_eq_right same, ite_eq_right same]

theorem written {p : Spec.Page} (ok : Consistent s start) (valid : p.valid)
    (out : Option Spec.Bytes) :
    Consistent (Pages.put s (number p) (out.map decode)) (PageLog.put start p out) := by
  intro q bs hit
  unfold PageLog.put at hit
  by_cases same : q.region = p.region ∧ q.index = p.index ∧ q.order = p.order
  · rw [ite_eq_left same] at hit
    have eq : q = p := by
      obtain ⟨a, b, c⟩ := same
      cases q
      cases p
      cases a
      cases b
      cases c
      rfl
    subst q
    subst out
    refine ⟨valid, ?_⟩
    rw [store, Pages.put, ite_eq_left rfl, Option.map_some, Option.map_some, bytes]
  · rw [ite_eq_right same] at hit
    have old := ok q bs hit
    have ne : number q ≠ number p := by
      intro eq
      have one := (address old.1).symm.trans ((congrArg atPage eq).trans (address valid))
      subst q
      exact same ⟨rfl, rfl, rfl⟩
    refine ⟨old.1, ?_⟩
    rw [store, Pages.put, ite_eq_right ne]
    exact old.2

theorem Apply.refine (call : Apply f start h x e j z) (old : Consistent h.disk.arena.store start) :
    (∃ target, MemoryOps.Call (api f).config h x j z target) ∧
    Consistent j.disk.arena.store (applyOne start e) := by
  cases call with
  | issue p bs valid _ hit size =>
    obtain ⟨grant, result, _⟩ := GrantFrames.grant hit
    exact ⟨⟨_, .issue _ _ grant size result⟩, written old valid (some bs)⟩
  | write p bs site fit valid _ edit size =>
    have result := ((PageCalls.decisions _ _).2.1 _ _).mp edit
    exact ⟨⟨_, .write _ _ site fit result size⟩, written old valid (some bs)⟩
  | release p valid _ removed calls =>
    have result := (PageCalls.decisions x (number p)).2.2
    obtain ⟨tracked, released⟩ := (((MarkFrames.law.2 _ _ _).2 _ _ _).mp calls)
    exact ⟨⟨_, .free _ ((result.1 true).mp removed) tracked
      (fun eq => by cases eq) (MergeFrames.release _ released)⟩,
      written old valid none⟩
  | defer p _ _ live removed =>
    have result := ((PageCalls.decisions _ _).2.2.1 _).mp removed
    refine ⟨⟨_, .defer _ .data (fun _ => live) result⟩, ?_⟩
    intro q image hit
    change PageLog.put start p none q = some image at hit
    unfold PageLog.put at hit
    by_cases same : q.region = p.region ∧ q.index = p.index ∧ q.order = p.order
    · rw [ite_eq_left same] at hit
      cases hit
    · rw [ite_eq_right same] at hit
      exact old q image hit

theorem Run.refine (steps : Run f start h x v j z) (old : Consistent h.disk.arena.store start) :
    MemoryOps.Run (api f).config h x j z ∧
    Consistent j.disk.arena.store (readAt start v) := by
  induction steps with
  | nil => exact ⟨.nil, old⟩
  | step _ op ih =>
    obtain ⟨⟨_, one⟩, result⟩ := op.refine ih.2
    rw [snoc]
    exact ⟨ih.1.step one, result⟩

theorem backed {c : Spec.Config} {h : Nat} {tree : Spec.View}
    (valid : Spec.WellFormedTree c start h tree) (p : Spec.Page) (mem : p ∈ tree.pages) :
    ∃ bs, start p = some bs := by
  induction h generalizing tree with
  | zero =>
    rw [Spec.View.pages, valid.1] at mem
    rw [(List.mem_cons.mp mem).resolve_right List.not_mem_nil]
    exact Point.presentRoot valid
  | succ h ih =>
    cases mem with
    | head => exact Point.presentRoot valid
    | tail _ rest =>
      obtain ⟨vs, _, _, _, _, _, below, _, kids⟩ := valid
      rw [below] at rest
      obtain ⟨child, has, within⟩ := List.mem_flatMap.mp rest
      exact ih (kids child has) within

theorem Consistent.same (ok : Consistent s start) {c : Spec.Config} {n : Nat}
    {tree : Option Spec.View} (good : Update.Valid c start n tree) :
    Same s start tree := by
  intro t eq p mem
  subst tree
  obtain ⟨raw, there⟩ := backed good p mem
  exact (ok p raw there).2.trans there.symm

theorem law : Law := by
  intro f start
  refine ⟨contract _ _, ?_, ?_⟩
  · intro h x p bs j y absent call
    cases call with
    | issue _ _ _ _ hit _ =>
      obtain ⟨grant, result, _⟩ := GrantFrames.grant hit
      exact ⟨_, _, _, ⟨_, hit⟩, grant, result, rfl, rfl⟩
    | write _ _ _ _ _ live _ _ => exact False.elim (live absent)
  intro _ _ _ _ _ initial trace
  let ⟨ops, held⟩ := trace.refine initial
  exact ⟨ops, held, fun _ _ => held.same⟩

end MVCC.PageEvents
