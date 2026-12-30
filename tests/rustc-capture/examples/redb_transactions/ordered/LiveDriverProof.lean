-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LiveDriverClient
import ReadServiceProof
import DeferredLiveProof
import DurableLiveProof
import EarlyLiveProof
import CancelLiveProof

namespace MVCC.LiveDriver
open Isolation PublicMap
open GuardOps (State)

variable {f : File} {x y : State} {s t : ServiceOps.State}

theorem drop {i g h stack} (seen : ReleaseLive.Traces x i g h)
    (call : Drop ReleaseLive.UsesAll x (ReleaseLive.released x i g h) g h stack) :
    Drop ReleaseLive.Freed x (ReleaseLive.released x i g h) g h stack := by
  cases stack with
  | none => exact call
  | some v =>
    have last := call.1
    simp only [ReleaseLive.Traces, last, ite_true] at seen
    exact ⟨last, seen.2.2.2.2 _ call.2⟩

theorem observed (driver : PublicDriver.Law) (drafts : DraftPages.Law)
    (tables : OrderedTrees.Law) (writes : WriteDirectory.Law) (init : Ready f x s)
    {op} (call : Invoke f x s y t op) :
    Observed f x s y t op ∧ PublicDriver.Invoke f x s (input x op) y t := by
  have ready := init.publicState
  cases op with
  | service e => exact ⟨trivial, call.2⟩
  | acquire stack a =>
    obtain ⟨run, rfl, rfl⟩ := call
    have seen := (ReadService.law.1 _ _ _).mp run
    have checked := (ReadService.returns (x := x) (s := stack) (a := a)).trans
      (and_iff_right seen)
    exact ⟨⟨(ReaderLive.law driver tables).2 _ _ _ _ _ ready run, seen, checked⟩,
      .read (.start a)⟩
  | release i g h stack =>
    obtain ⟨found, mem, rfl, rfl, run⟩ := call
    have logs := (ReleaseLive.law driver _ _ _ _ _ _ ready found mem).1
    exact ⟨⟨logs, drop logs run⟩, .read (.drop h found mem)⟩
  | early a stage =>
    obtain ⟨run, bound⟩ := call
    obtain ⟨other, seen, same⟩ := EarlyLive.law driver _ _ _ a _ _ ready ⟨stage, run, bound⟩
    have eq := same stage bound
    subst other
    exact ⟨seen, seen.step⟩
  | deferred a r =>
    obtain ⟨legal, decoded, rfl⟩ := call
    obtain ⟨other, seen, _⟩ := DeferredLive.law driver drafts writes _ _ _ _ _ ready init.pages legal
    have eq := Option.some.inj (seen.calls.decoded.symm.trans decoded)
    subst other
    exact ⟨seen, seen.step⟩
  | durable a ps p =>
    obtain ⟨user, system, pending, service, raw⟩ := call
    have seen := DurableLive.derive driver drafts ready init.pages user system
      pending service raw
    exact ⟨seen, seen.step⟩
  | cancel a r =>
    obtain ⟨u, legal, rfl, rfl⟩ := call
    have seen := (CancelLive.law driver).1 _ _ _ _ _ _ ready legal
    exact ⟨seen, seen.step⟩

theorem checked (driver : PublicDriver.Law) (drafts : DraftPages.Law)
    (tables : OrderedTrees.Law) (writes : WriteDirectory.Law) (init : Ready f x s)
    {op} (call : Invoke f x s y t op) : Checked f ⟨x, s, op, y, t⟩ := by
  obtain ⟨seen, step⟩ := observed driver drafts tables writes init call
  obtain ⟨_, effects, ready⟩ := ((driver f).2 _ _ init.publicState).1 _ _ _ step
  have pages := ((drafts f).2 _ _ init.publicState init.pages).1 _ _ _ step
  exact ⟨init, seen, step, effects, ready, pages⟩

theorem law (driver : PublicDriver.Law) (drafts : DraftPages.Law)
    (tables : OrderedTrees.Law) (writes : WriteDirectory.Law) : Law := by
  intro f
  refine ⟨fun pool bits init => ⟨(driver f).1 _ _ init,
    (drafts f).1 _ _ _ _ _ _ init .nil⟩, ?_⟩
  intro x s init
  refine ⟨fun _ _ _ call => checked driver drafts tables writes init call, ?_⟩
  have history := ((driver f).2 _ _ init.publicState).2
  intro xs y t c d run
  induction run with
  | nil => exact ⟨fun _ mem => (by cases mem), .nil, history _ _ _ _ _ .nil, init⟩
  | @snoc xs y t op z u c d r _ call tick ih =>
    have done := checked driver drafts tables writes ih.ready call
    have operations : PublicDriver.Run f x s
        ((xs ++ [Item.mk y t op z u]).map Item.op) z u c r := by
      rw [List.map_append]
      exact .snoc ih.operations done.invoked tick
    refine ⟨?_, operations, history _ _ _ _ _ operations, done.after⟩
    intro v mem
    cases List.mem_append.mp mem with
    | inl old => exact ih.each v old
    | inr last =>
      rw [List.mem_singleton.mp last]
      exact done

end MVCC.LiveDriver
