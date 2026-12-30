-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReadServiceClient
import ReaderLiveProof

namespace MVCC.ReadService
open ReaderLive GuardOps TypedCalls MirEvidenceTxReadMir

variable {x : State} {t : Build} {s : Stack} {a : Attempt} {ok : Bool}

theorem slot {f b} (selected : SlotChoice.Selected f b) :
    Uses body_latestSlot [Slots.bit f.pending] b := by
  obtain ⟨_, raw, _⟩ := SlotChoice.readBack f
  have used := (selected.every _ _ raw).1.used
  exact ⟨used.1, used.2.trans (SlotChoice.choices _)⟩

theorem pin {c} (seen : LockRun.Seen .acquire (count x) (persistent x) c) :
    Uses body_addRef (ReaderFrames.acquirePath (count x)) c := by
  obtain ⟨_, _, executed⟩ := seen
  have used := executed.checked.used
  exact ⟨used.1, used.2.trans executed.choices⟩

theorem dropped {u} (seen : Cleanup x ok u) : Unwind x ok u := by
  cases ok with
  | true => cases u <;> exact seen
  | false =>
    cases u with
    | none => exact seen
    | some t => exact ReleaseLive.fromCalls seen

theorem opened : Loaded x t ok ↔ Open x t ok := by
  obtain ⟨_, _, _, snapshot, tree, directory, built, guard, _⟩ := ReaderRun.law
  constructor
  · intro issued
    exact ⟨issued.possible, ((snapshot false).2.1 _).mp issued.state,
      (SlotChoice.law _).2 _ issued.choose, issued.selected,
      (((LockRun.law.1 .acquire _ _ trivial).2 _).mp issued.pin).1,
      (guard.2.1 _).mp issued.guard,
      ((tree _ (!ok)).2.1 _).mp issued.tree, ((directory (!ok)).2.1 _).mp issued.table,
      ((built (!ok)).2.1 _).mp issued.transaction, (unwind x ok).2 _ issued.cleanup⟩
  · intro seen
    exact ⟨seen.possible, ((snapshot false).2.1 _).mpr seen.fetched, slot seen.latest,
      seen.slot, pin (x := x) seen.pin, (guard.2.1 _).mpr seen.guard,
      ((built (!ok)).2.1 _).mpr seen.built, ((directory (!ok)).2.1 _).mpr seen.directory,
      ((tree x.current.user.root.isSome (!ok)).2.1 _).mpr seen.tree, dropped seen.unwind⟩

theorem inner {stage} : Nested x stage a ↔ Inner x stage a := by
  cases stage with
  | tracker => cases a with
    | early f => cases f <;> exact Iff.rfl
    | build => exact Iff.rfl
  | state b => cases a with
    | early f =>
      cases f with
      | snapshot => exact (ReaderRun.law.2.2.2.1 true).2.1 b
      | _ => exact Iff.rfl
    | build => exact Iff.rfl
  | build t => cases a with
    | early f => cases f <;> exact Iff.rfl
    | build => exact opened

theorem register (call : Call) (out : Attempt) : Uses body_registerRead (path out) call ↔
    (ReaderRun.register (registry out)).Seen call := by
  have replay := (ReaderRun.law.2.2.1 (registry out)).2.1 call
  cases out with
  | early f => cases f <;> exact replay
  | build => exact replay

theorem bound : Bound x s a ↔ Completed x s a := by
  have first := (ReaderRun.law.1 (failure a) (pageError a)).2.1 s.outer
  have next := (ReaderRun.law.2.1 (failure a)).2.1 s.allocated
  exact ⟨fun r => ⟨first.mp r.outer, next.mp r.allocated, (register _ _).mp r.registered,
    inner.mp r.nested⟩, fun r => ⟨first.mpr r.outer, next.mpr r.allocated,
      (register _ _).mpr r.registered, inner.mpr r.nested⟩⟩

theorem possible (r : Replies) : Possible x (r.attempt x) := by
  unfold Replies.attempt
  split
  · trivial
  split
  · trivial
  change x.current.user.root.isSome = true ∨ _ = true
  cases x.current.user.root <;> first | exact .inr rfl | exact .inl rfl

theorem fits (h : Completed x s a) :
    (∀ t, s.stage = .build t →
      LockRun.Returns .acquire (count x) (persistent x) t.pin) ↔ Fits x a := by
  have seen := h.nested
  cases e : s.stage with
  | tracker | state =>
    rw [e] at seen
    cases a with
    | early => exact ⟨fun _ => trivial, fun _ _ eq => by cases eq⟩
    | build => cases seen
  | build t =>
    rw [e] at seen
    cases a with
    | early => cases seen
    | build ok =>
      have result := LockRun.law.2 _ _ _ _ (.inl rfl) (show Open x t ok from seen).pin
      exact ⟨fun returned => result.mp (returned _ rfl), fun room u eq => by
        cases eq
        exact result.mpr room⟩

theorem returns : Returns x s a ↔ Completed x s a ∧ Fits x a :=
  ⟨fun h => ⟨h.1, (fits h.1).mp h.2⟩, fun h => ⟨h.1, (fits h.1).mpr h.2⟩⟩

theorem law : Law := by
  refine ⟨fun _ _ _ => bound, fun _ _ _ => returns, ?_⟩
  intro world replies
  obtain ⟨stack, used⟩ := available world _ (possible replies)
  refine ⟨⟨stack, bound.mp used⟩, ?_⟩
  intro u seen
  have got := (identified (bound.mpr seen)).1
  exact ⟨got, fun _ h => Option.some.inj ((identified h).1.symm.trans got)⟩

end MVCC.ReadService
