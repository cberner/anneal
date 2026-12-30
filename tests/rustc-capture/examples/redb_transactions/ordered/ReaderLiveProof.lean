-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderRecords
import SlotChoiceProof
import PublicSnapshotProof

namespace MVCC.ReaderLive
open TypedCalls MirEvidenceTxReadMir ReaderCounts GuardOps PublicMap

variable {x : State} {s : Stack} {t : Build} {ok : Bool} {a : Attempt}

theorem built (reg : Uses body_registerRead [0, 0, 0, 0] s.register)
    (next : Loaded x t ok) : Constructed x s t ok := by
  have seen := same Links.law.allTxReadMir.link_snapshot ReadCode.snapshotPaths.1 next.state
  have chosen : pair x t = ReaderCalls.pairAt x.db.header := by
    rw [pair, seen, ReaderCalls.pairAt, Links.law.allTxReadMir.link_snapshot.events,
      ReadCode.snapshotPaths.1]
    rfl
  have opened := opening x.current.user.root ok
  have slots := selection x.db.header.pending
  have held := ((LockRun.law.1 .acquire (count x) (persistent x) trivial).2 _).mp next.pin
  refine ⟨chosen.trans (ReaderCalls.pair _), held.2, held.1,
    LockRun.law.2 .acquire _ _ _ (.inl rfl) held.1, ?_,
    opened.1.2 _ next.guard, slots.1.2 _ next.choose,
    (SlotChoice.law ⟨x.db.header.primary, x.db.header.pending, false⟩).2 _ next.choose,
    slots.2.2 _ next.selected,
    opened.2.2.2.2 _ next.tree, opened.2.2.1.2 _ next.table,
    opened.2.1.2 _ next.transaction, (unwind x ok).2 _ next.cleanup⟩
  rw [chosen]
  exact (ReaderFrames.law.1 _ _).2 _ reg

theorem identified (run : Bound x s a) :
    decode s = some a ∧ Returned x s a ∧ Possible x a := by
  have nested := run.nested
  have registered := run.registered
  rw [decode, registered.2]
  cases stage : s.stage with
  | tracker =>
    rw [stage] at nested
    cases a with
    | build => cases nested
    | early f =>
      cases f with
      | tracker => exact ⟨rfl, (ReaderFrames.law.2.2.2.2 .tracker).2 _ registered, trivial⟩
      | _ => cases nested
  | state u =>
    rw [stage] at nested
    cases a with
    | build => cases nested
    | early f =>
      cases f with
      | snapshot => exact ⟨rfl, (ReaderFrames.law.2.2.2.2 .snapshot).2 _ registered, trivial⟩
      | _ => cases nested
  | build t =>
    rw [stage] at nested
    cases a with
    | early f => cases f <;> cases nested
    | build ok =>
      have next : Loaded x t ok := nested
      refine ⟨?_, ⟨t, stage, built registered next⟩, next.possible⟩
      have allowed : x.current.user.root.isSome = true ∨ ok = true := next.possible
      simp only [path, next.tree.2, loadPath]
      cases root : x.current.user.root with
      | some b => cases ok <;> rfl
      | none =>
        rw [root] at allowed
        cases allowed with
        | inl empty => cases empty
        | inr yes => rw [yes]; rfl

theorem error (possible : Possible x a) (failed : a ≠ .build true) :
    (attempt x a).2 = x ∧ (result x (attempt x a).1 (attempt x a).2) = (none, references x) := by
  cases a with
  | early f => cases f <;> exact ⟨rfl, rfl⟩
  | build ok =>
    cases ok with
    | true => exact False.elim (failed rfl)
    | false =>
      have present : x.current.user.root.isSome = true :=
        Or.resolve_right possible (fun e => by cases e)
      rw [attempt, present]
      exact ⟨rfl, rfl⟩

theorem quiet (x : State) (a : Attempt) :
    RangeLog.Quiet (.read (attempt x a).1) := by
  cases a with
  | early f => cases f <;> trivial
  | build ok => rw [attempt]; split <;> trivial

theorem law (driver : PublicDriver.Law) (tables : OrderedTrees.Law) : Law := by
  refine ⟨available, ?_⟩
  intro f x service s a ready run
  obtain ⟨decoded, done, possible⟩ := identified run
  have log := entry (failure a)
  have step := (ReaderEvents.law tables f x ready.valid).1 a
  refine ⟨decoded, log.1.2 _ run.outer, log.2.2 _ run.allocated, done, step.1,
    fun c => ((driver f).2 _ _ ready).2 _ _ _ c c
      (.snoc .nil (.read step.2) (.quiet (quiet _ _))),
    fun _ _ empty => PublicSnapshot.acquire driver tables ready empty, ?_⟩
  intro bad
  have unchanged := error possible bad
  exact ⟨unchanged.1, step.1.trans (congrArg some unchanged.2)⟩

end MVCC.ReaderLive
