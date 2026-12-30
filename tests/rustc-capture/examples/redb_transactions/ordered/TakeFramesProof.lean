-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TakeFramesClient
import TakePlanProof
import BitRunProof
import ReaderFramesProof
import CallRecords
import BuddyCodeProof

namespace MVCC.TakeFrames
open TakePlan BitmapOps TypedCalls ReaderFrames MirEvidenceBuddyMir
open MergePlan (Region)

variable {r : Region} {a : Grid} {z d : Nat} {levels : Levels}

theorem one (v : TakePlan.Visit) : ∃ c, check v c := by
  have take : ∀ step, Runs body_take (path step) := by
    intro route
    cases route <;> exact records Links.law.allBuddyMir.link_take rfl
  obtain ⟨worker, call⟩ := (take v.route).1
  obtain ⟨set, setBit⟩ := (records Links.law.allBuddyMir.link_takeBit (ds := [0]) rfl).1
  obtain ⟨skip, full⟩ := (records Links.law.allBuddyMir.link_takeBit (ds := [1]) rfl).1
  rcases v with ⟨order, route⟩
  cases route with
  | limit => exact ⟨⟨order, worker, none⟩, rfl, call, rfl⟩
  | hit => exact ⟨⟨order, worker, some set⟩, rfl, call, setBit⟩
  | miss | split => exact ⟨⟨order, worker, some skip⟩, rfl, call, full⟩

theorem many (vs : List TakePlan.Visit) : ∃ ts, stack vs ts := by
  induction vs with
  | nil => exact ⟨[], trivial⟩
  | cons v vs ih =>
    obtain ⟨ts, rest⟩ := ih
    obtain ⟨t, call⟩ := one v
    exact ⟨t :: ts, call, rest⟩

theorem miss {t : Option Call} (none : probe a z d levels = Option.none)
    (skip : probeCall .miss t) : Read a z d levels (a, Option.none) t := by
  cases t with
  | none => cases skip
  | some t =>
    have seen := (BitRun.law a z d levels).2 t
    rw [none] at seen
    exact seen.mp skip

theorem found {t : Option Call} {i} (hit : probe a z d levels = some i)
    (set : probeCall (.hit i) t) :
    Read a z d levels (BitmapOps.put a ⟨z, i, d⟩ true, some i) t := by
  cases t with
  | none => cases set
  | some t =>
    have seen := (BitRun.law a z d levels).2 t
    rw [hit] at seen
    exact seen.mp set

theorem performed {v ts} (path : Path r a z levels d v) (bound : stack v.path ts) :
    Actions a z levels ts (some (v.grid, v.index)) := by
  have take := Links.law.allBuddyMir.link_take
  have code := BuddyCode.split.2
  induction path generalizing ts with
  | @limit d over =>
    cases ts with
    | nil => cases bound
    | cons c cs =>
      obtain ⟨⟨order, work, bit⟩, done⟩ := bound
      cases cs with
      | cons => cases done
      | nil =>
        refine .cons (start := (a, none)) .nil ?_ (completed ?_)
        · change c.bitmap = none at bit
          rw [bit]
          rfl
        · rw [TypedCalls.same take code.1 work]
          rfl
  | @hit d i valid yes =>
    cases ts with
    | nil => cases bound
    | cons c cs =>
      obtain ⟨⟨order, work, bit⟩, done⟩ := bound
      cases cs with
      | cons => cases done
      | nil =>
        refine .cons (start := (BitmapOps.put a ⟨z, i, d⟩ true, some i))
          .nil ?_ (completed ?_)
        · rw [order]
          exact found yes bit
        · rw [TypedCalls.same take code.2.1 work]
          rfl
  | @up d v order full _ ih =>
    rw [TakePlan.below] at bound ⊢
    cases result : v.index with
    | none =>
      rw [result] at bound
      cases ts with
      | nil => cases bound
      | cons c cs =>
        obtain ⟨⟨eq, worker, bit⟩, rest⟩ := bound
        refine .cons (start := (a, none)) (ih rest) ?_ (completed ?_)
        · rw [eq]
          exact miss full bit
        · rw [TypedCalls.same take code.2.2.1 worker, result]
          rfl
    | some i =>
      rw [result] at bound
      cases ts with
      | nil => cases bound
      | cons c cs =>
        obtain ⟨⟨eq, worker, bit⟩, rest⟩ := bound
        refine .cons (start := (a, none)) (ih rest) ?_ (completed ?_)
        · rw [eq]
          exact miss full bit
        · rw [TypedCalls.same take code.2.2.2 worker, result, eq]
          rfl

theorem calculated {ts out} (walk : Actions a z levels ts out) :
    execute a z levels ts = out := by
  induction walk with
  | nil => rfl
  | @cons t ts up start final _ probe worker ih =>
    have readBack : read a z t.order levels t.bitmap = some start := by
      cases eq : t.bitmap with
      | none => rw [eq] at probe; exact congrArg some (Eq.symm probe)
      | some c => rw [eq] at probe; exact probe.2.1
    rw [execute, readBack, ih]
    exact worker.1

theorem law : Law := by
  intro r a z d
  constructor
  · intro levels valid
    obtain ⟨ts, paid⟩ := many (take r a z d levels).path
    exact ⟨⟨levels, ts⟩, ⟨valid, paid⟩, rfl⟩
  · intro log checked
    obtain ⟨control, answer, _⟩ := TakePlan.law r a z d log.levels checked.1
    have work := performed control checked.2
    exact ⟨answer, work, calculated work⟩

end MVCC.TakeFrames
