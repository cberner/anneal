-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MergeFramesClient
import RegionLimitsProof
import ReaderFramesProof
import CallRecords
import BuddyCodeProof

namespace MVCC.MergeFrames
open MergePlan BitmapOps TypedCalls ReaderFrames MirEvidenceBuddyMir

variable {r : Region} {a : Grid} {p : M1.Page} {log : Log}

theorem one (v : MergePlan.Visit) : ∃ c, check v c := by
  have give : ∀ step, Runs body_give (path step) := by
    intro route
    cases route <;> exact records Links.law.allBuddyMir.link_give rfl
  obtain ⟨worker, call⟩ := (give v.route).1
  obtain ⟨sibling, test⟩ := (records Links.law.allBuddyMir.link_buddy
    (ds := []) rfl).1
  obtain ⟨parent, up⟩ := (records Links.law.allBuddyMir.link_parent
    (ds := []) rfl).1
  rcases v with ⟨block, route⟩
  cases route with
  | top => exact ⟨⟨block, worker, none, none⟩, rfl, call, trivial, trivial⟩
  | outside | busy =>
    exact ⟨⟨block, worker, some sibling, none⟩, rfl, call, test, trivial⟩
  | join => exact ⟨⟨block, worker, some sibling, some parent⟩, rfl, call, test, up⟩

theorem many (vs : List MergePlan.Visit) : ∃ ts, stack check vs ts := by
  induction vs with
  | nil => exact ⟨[], trivial⟩
  | cons v vs ih =>
    obtain ⟨calls, tail⟩ := ih
    obtain ⟨head, call⟩ := one v
    exact ⟨head :: calls, call, tail⟩

theorem entry : Runs body_free [0] := records Links.law.allBuddyMir.link_free rfl

theorem available {a : Grid} (fits : RegionLimits.Valid r a p) : ∃ log, Bound r a p log := by
  obtain ⟨t, first⟩ := entry.1
  obtain ⟨ts, visits⟩ := many (MergePlan.free r a p).visits
  exact ⟨⟨t, ts⟩, fits, first, visits⟩

theorem performed {v : MergePlan.Visit} {t} (call : check v t) : action v t := by
  refine ⟨call, fun b => completed ?_⟩
  have merge := BuddyCode.merge.2.2.2
  have give := Links.law.allBuddyMir.link_give
  rw [call.1]
  have run := call.2.1
  rcases v with ⟨page, route⟩
  cases route with
  | top => rw [TypedCalls.same give merge.1 run]; rfl
  | outside => rw [TypedCalls.same give merge.2.1 run]; rfl
  | busy => rw [TypedCalls.same give merge.2.2.1 run]; rfl
  | join => rw [TypedCalls.same give merge.2.2.2 run]; rfl

theorem actions {vs cs} (calls : stack check vs cs) : stack action vs cs := by
  induction vs generalizing cs with
  | nil => cases cs <;> exact calls
  | cons _ _ ih =>
    cases cs with
    | nil => exact calls
    | cons c cs => exact ⟨performed calls.1, ih calls.2⟩

theorem last {d : Route} {cs} (a : Grid) (p : M1.Page)
    (done : d ≠ .join) (ok : stack action [⟨p, d⟩] cs) :
    execute a p cs = some (BitmapOps.put a p false, p) := by
  cases cs with
  | nil => exact False.elim ok
  | cons t ts =>
    have applied := (ok.1.2 a).1
    rw [ok.1.1.1] at applied
    cases ts with
    | cons => exact False.elim ok.2
    | nil =>
      rw [execute, applied, Option.bind_some]
      cases d with
      | join => exact False.elim (done rfl)
      | _ => rfl

theorem written {v cs} (walk : MergePlan.Path r a p v)
    (all : stack action v.visits cs) : execute a p cs = some (v.grid, v.block) := by
  induction walk generalizing cs with
  | top => exact last (d := .top) _ _ (by intro bad; cases bad) all
  | outside => exact last (d := .outside) _ _ (by intro bad; cases bad) all
  | busy => exact last (d := .busy) _ _ (by intro bad; cases bad) all
  | @join a p v below inside hit up ih =>
    cases cs with
    | nil => exact False.elim all
    | cons c cs =>
      have applied := (all.1.2 a).1
      rw [all.1.1.1] at applied
      rw [execute, applied, Option.bind_some]
      exact ih all.2

theorem seen (used : Bound r a p log) : Seen r a p log := by
  have all := actions used.steps
  exact ⟨entry.2 _ used.entry, all, written (compute used.fits.size).path all⟩

theorem release {n b xs} (arena : Arena) (ok : Release a n b xs) :
    BitmapPool.Release arena a n b xs := by
  obtain ⟨r, log, block, calls, computed, contents⟩ := ok
  rw [(seen calls).reply] at computed
  cases computed
  exact (MergePlan.law.2.2 arena _ _ _ _ calls.fits.size contents).1

theorem law : Law :=
  ⟨fun _ _ _ fit => ⟨available fit, fun _ => seen⟩,
    fun arena _ _ _ _ => release arena⟩

end MVCC.MergeFrames
