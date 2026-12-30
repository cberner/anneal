-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MaterializeBytes
import SnapshotSchedule
import Init.Data.List.Nat.Range

namespace MVCC.Materialize.Batch
open Reclaim Isolation Pages PublicMap
open GuardOps (State)

def schema := SnapshotSchedule.file
def idle := PhysicalDriver.initial BitmapPool.Client.full []
def service : ServiceOps.State :=
  let s := PhysicalDriver.newWriter idle
  { s with alloc := { s.alloc with deferred := pages } }

theorem inRange (p : Nat) (hit : pages.contains p = true) : p < 401 := by
  have mem := List.contains_iff_mem.mp hit
  cases List.mem_cons.mp mem with
  | inl eq => rw [eq]; decide
  | inr earlier => exact Nat.lt_succ_of_lt (List.mem_range.mp earlier)

theorem extent {p : Nat} (small : p < 401) : page p = ⟨0, p, 0⟩ := by
  have lo : p < 1048576 := Nat.lt_trans small (by decide)
  have hi : p < 576460752303423488 := Nat.lt_trans small (by decide)
  change M1.Page.mk (p / 1048576 % 1048576) (p % 1048576)
    (p / 576460752303423488) = _
  rw [Nat.div_eq_of_lt hi, Nat.div_eq_of_lt lo, Nat.mod_eq_of_lt lo]

theorem allocated {p b} (entry : disk.arena.store p = some b) :
    p < 401 ∧ b = List.replicate 4096 0 := by
  change (if pages.contains p then some (List.replicate 4096 0) else none) = some b at entry
  split at entry
  · rename_i hit
    exact ⟨inRange p hit, (Option.some.inj entry).symm⟩
  · cases entry

theorem inventory : Inventory 4096 0 disk := by
  refine ⟨⟨⟨by decide, ?_, ?_⟩, .nil, fun _ h => by cases h⟩, ?_⟩
  · intro p b entry
    obtain ⟨small, rfl⟩ := allocated entry
    refine ⟨(PageListCodec.normalized _).symm.trans (canonical _ small), ?_, ?_⟩
    · rw [extent small]
      refine ⟨(by decide : 0 < 1048576), Nat.zero_le _, ?_⟩
      simp only [M1.Page.stop, Nat.pow_zero, Nat.mul_one]
      exact Nat.le_trans small (by decide : 401 ≤ 1048576)
    · rw [capacity, extent small, List.length_replicate]
      rfl
  · rintro p q ⟨_, left⟩ ⟨_, right⟩ diff
    rw [Separate, extent (allocated left).1, extent (allocated right).1]
    apply Or.inr
    simp only [M1.Page.start, M1.Page.stop, Nat.pow_zero, Nat.mul_one]
    cases Nat.lt_or_gt_of_ne diff with
    | inl lt => exact .inl lt
    | inr gt => exact .inr gt
  · intro p a entry
    change (if pages.contains p then some ⟨.data, 0, none, false⟩ else none) =
      (some a : Option Allocation) at entry
    split at entry
    · rename_i hit
      cases Option.some.inj entry
      refine ⟨⟨List.replicate 4096 0, ?_⟩, Nat.le_refl _, (fun h => by cases h),
        (fun _ h => by cases h)⟩
      exact ite_eq_left hit
    · cases entry

theorem validState : Valid (api schema) origin := by
  have reg : Registered (api schema) origin ⟨0, none, []⟩ :=
    ⟨⟨⟨0, none, ⟨trivial, rfl⟩, rfl⟩, fun _ h => False.elim (Isolation.vacant h)⟩, Nat.le_refl _,
      fun h => False.elim (Nat.lt_irrefl _ h)⟩
  refine ⟨Sound.start inventory 0, Readers.empty_valid, Saves.empty_ordered,
    ⟨List.nodup_nil, fun _ mem => by cases mem⟩, reg, reg,
    ?_, fun _ h => False.elim (Isolation.vacant h),
    fun _ _ h => False.elim (Isolation.vacant h), fun _ h => by cases h⟩
  intro s witness
  cases witness with
  | inl reader => obtain ⟨_, _, eq, _⟩ := reader; cases eq
  | inr saved => cases saved

theorem initial : LiveDriver.Ready schema origin idle := by
  refine ⟨⟨validState, ?_, ⟨⟨0, none, trivial, rfl⟩, ?_, fun _ h => by cases h⟩⟩,
    fun _ h => by cases h⟩
  · have lists : BitmapPool.Lists BitmapPool.Client.full [] :=
      fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩
    exact fun _ => ⟨⟨⟨rfl, Buddy.reflexive _ _, lists, ⟨_, Shards.initial 0⟩,
      PageTracking.ignored _⟩, Unpersisted.reset inventory⟩,
      (fun _ hit => by cases hit), fun _ => rfl⟩
  · intro s witness
    cases witness with
    | inl reader => obtain ⟨_, _, eq, _⟩ := reader; cases eq
    | inr saved => cases saved

def queued (ps : List Nat) := { (PhysicalDriver.newWriter idle).alloc with deferred := ps }

-- These are user retirements presented at close. Exhibit the
-- individual defer calls that produce this physical service state.
theorem record (ps xs : List Nat)
    (past : MemoryOps.Run (api schema).config start.work
      (PhysicalDriver.newWriter idle).alloc start.work (queued xs)) :
    MemoryOps.Run (api schema).config start.work
      (PhysicalDriver.newWriter idle).alloc start.work (queued (xs ++ ps)) := by
  induction ps generalizing xs with
  | nil => rw [List.append_nil]; exact past
  | cons p ps ih =>
    have op : MemoryOps.Call (api schema).config start.work (queued xs)
        start.work (queued (xs ++ [p])) none :=
      .defer p .data (fun _ h => by cases h) rfl
    have run := ih (xs ++ [p]) (past.step op)
    rw [List.append_assoc] at run
    exact run

theorem prior (driver : LiveDriver.Law) (readers : ReaderLive.Law) :
    LiveDriver.Ready schema start service := by
  obtain ⟨stack, call⟩ := readers.1 origin (.build true) (.inr rfl)
  have read := ((driver schema).2 _ _ initial).1 origin.acquire idle (.acquire stack (.build true))
    ⟨call, rfl, rfl⟩
  have next := ((driver schema).2 _ _ read.after).1 start (PhysicalDriver.newWriter idle)
    (.service .start) ⟨trivial, .start ⟨rfl, rfl, (by decide : 1 < 18446744073709551616), rfl⟩⟩
  have valid := next.after.publicState
  refine ⟨⟨valid.valid, ?_, valid.roots⟩, next.after.pages⟩
  intro healthy
  have link := valid.service healthy
  have mem : MemoryOps.Run (api schema).config start.work
      (PhysicalDriver.newWriter idle).alloc start.work service.alloc := record pages [] .nil
  exact ⟨⟨(mem.actions valid.valid.sound link.aligned.memory).2,
    link.aligned.recent⟩, link.current, link.privateOnly⟩

end MVCC.Materialize.Batch
