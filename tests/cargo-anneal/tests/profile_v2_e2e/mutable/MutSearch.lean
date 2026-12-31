-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutTreeSpec
import MutOpen
import LookupHeight
import ScanLaws

namespace MutCursor
open Spec
open Scan (Data absent ok)

variable {a : Profile} {i : Image} {g : Gap Bytes} {allow : Permit}
variable {pos : Data} {l r : List Entry} {e : Error} {log : List Event}

theorem Profile.route (a : Profile) (db : Store) (permit : Permit) :
    Scan.Routing a.cfg a.cmp (a.world db permit).search :=
  Scan.pointRouting a.fixed a.order

theorem At.rows (h : At a i pos l r) : i.rows = l ++ r := by
  cases h with
  | empty => rfl
  | live path => exact path.rows

theorem Arrived.ran (h : Arrived a allow g i pos log) (old : Data) :
    Body .seek (clean i.root old) [Scan.gap g] accepted (clean i.root pos) log := by
  cases h with
  | empty => exact vacant old g
  | live => exact seek _ _ old g _

theorem Denied.ran (h : Denied a allow g e i log) (old : Data) :
    Body .seek (clean i.root old) [Scan.gap g] e.result (clean i.root absent) log := by
  cases h with
  | root => exact failed_seek _ old .root
  | below => exact failed_seek _ old (.below _)

theorem Denied.unreliable (h : Denied a reliable g e i log) : False := by
  cases h with
  | root fail | below _ fail => cases fail

-- The count rules out overflowing the fixed path buffer. Run the same
-- descent used by immutable cursors, allowing a failure at any fetch.
theorem search (valid : Valid a i) (g : Gap Bytes) (allow : Permit) (e : Error) :
    (∃ pos l r log, Arrived a allow g i pos log ∧ At a i pos l r ∧
      Scan.Cut a.cmp g l r) ∨ ∃ log, Denied a allow g e i log := by
  rcases i with ⟨db, h, _ | t⟩
  · exact .inl ⟨_, _, _, _, .empty, .empty, fun _ mem => (by cases mem),
      fun _ mem => (by cases mem)⟩
  by_cases yes : allow [] t.root = true
  · let w := a.world db allow
    obtain ⟨left, right, x, cut, path, down⟩ :=
      Scan.seek (w := w) a.order (a.route _ _) valid.1 g
    have depth : ([] : List Scan.Frame).length + x.path.length ≤ 128 := by
      rw [List.length_nil, Nat.zero_add, path.length]
      exact Nat.le_of_lt (Point.height valid.1 valid.2)
    cases Scan.descend down [] [t.root] depth with
    | inl done =>
      obtain ⟨past, trace⟩ := done
      exact .inl ⟨_, _, _, _, .live yes down trace, .live path, cut⟩
    | inr failed =>
      obtain ⟨past, q, stack, no, trace⟩ := failed
      exact .inr ⟨_, .below yes no trace⟩
  · exact .inr ⟨_, .root (Bool.eq_false_iff.mpr yes)⟩

theorem recover (valid : Valid a i) (rows : i.rows = l ++ r)
    (cut : Scan.Cut a.cmp g l r) :
    ∃ pos log, Arrived a reliable g i pos log ∧ At a i pos l r := by
  cases search valid g reliable prior with
  | inr failed =>
    obtain ⟨_, failure⟩ := failed
    exact False.elim failure.unreliable
  | inl ok =>
    obtain ⟨p, left, right, events, reached, path, split⟩ := ok
    obtain ⟨rfl, rfl⟩ := cut.unique split (rows.symm.trans path.rows)
    exact ⟨_, _, reached, path⟩

theorem opening : Opening := by
  have finite : ∀ a i, Valid a i → ∀ high b allow e, Starts a i high b allow ∨
      ∃ log, Denied a allow (boundary high b) e i log ∧ Open high i.root b e.result log := by
    intro a i valid high b allow e
    cases search valid (boundary high b) allow e with
    | inl ok =>
      obtain ⟨p, left, right, events, reached, path, cut⟩ := ok
      exact .inl ⟨p, left, right, events, reached, path, ⟨path.rows, cut,
        fun _ _ eq other => other.unique cut (eq.symm.trans path.rows)⟩,
        opened high b (reached.ran absent)⟩
    | inr failed =>
      obtain ⟨events, failure⟩ := failed
      refine .inr ⟨events, failure, ?_⟩
      cases failure with
      | root => exact failed_open high b _ .root
      | below => exact failed_open high b _ (.below _)
  refine ⟨fun p v => (read p v).returns, ?_, fun a i h high b _ => finite a i h high b⟩
  intro a i h high b _
  cases finite a i h high b reliable prior with
  | inl ok => exact ok
  | inr failed =>
    obtain ⟨_, failure, _⟩ := failed
    exact False.elim failure.unreliable

end MutCursor
