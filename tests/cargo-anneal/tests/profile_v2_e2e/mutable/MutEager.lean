-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutThreshold
import MutRunClient

namespace MutCursor.Threshold
open Spec RunClient

-- One byte above the value limit. A live cursor reports ValueTooLarge
-- and stays live. A failed cursor reports PreviousIo before checking
-- the same input. Use the length lemma without constructing 3 GiB.
theorem oversized {p} (checked : Ordered.specs.property p) (s : State) (d : Side) :
    let v : Bytes := List.replicate 3221225473 0
    let args := insertArgs (row 1 v)
    Public (insert d) s args (tooLarge 3221225473).insert s false
      (checks 1 v.length) ∧
    Returns (insert d) (publicArgs s true args) prior.insert [s.failed] [] := by
  have api := checked.2.2.2.2.1.edits.wrappers
  let v : Bytes := List.replicate 3221225473 0
  have len : v.length = 3221225473 := List.length_replicate
  have over : limits (row 1 v) = some (tooLarge 3221225473) := by
    change invalid 1 v.length = _
    rw [len]
    rfl
  exact ⟨(api.insert d s (row 1 v)).1 _ over,
    (api.blocked s).2 (insert d) (by cases d <;> simp [insert]) [1] v⟩

variable {xs : List Entry} {v : Bytes} {err : Error} {len : v.length = 524287}

private theorem denied {j pos log desc}
    (done : Resumed (writes err len) (writes err len).eager origin vacantHome desc xs
      j pos log) : False := by
  cases done with
  | found paid read _ =>
    cases read with
    | live bad => cases bad
    | empty =>
      have empty := paid.target.2.2.2
      apply paid.pending.nonempty
      cases desc <;> simpa [Image.rows, Home.live, vacantHome, Home.back,
        InsertRun.State.rows, InsertRun.State.before, InsertRun.State.after] using empty.symm

def first (d : Side) (v : Bytes) := if descending d then row 2 v else row 1 v
def second (d : Side) (v : Bytes) := if descending d then row 1 v else row 2 v

private theorem allowed (len : v.length = 524287) (k : Nat) : limits (row k v) = none := by
  change invalid 1 v.length = none
  rw [len]
  rfl

private theorem order (d : Side) (v : Bytes) :
    FitsAt slices.cfg (front d [first d v]) (back d [first d v]) (second d v).1 := by
  cases d with
  | left =>
    refine ⟨?_, fun _ m => nomatch m⟩
    intro y m
    cases List.eq_of_mem_singleton m
    rfl
  | right =>
    refine ⟨(fun _ m => nomatch m), ?_⟩
    intro y m
    cases List.eq_of_mem_singleton m
    rfl

private theorem installed {d : Side} {post log image why}
    (fail : Interrupted (writes err len) (writes err len).eager origin vacantHome
      (descending d) (RunClient.extend d [first d v] (second d v)) why post log image) :
    why = err ∧ ∃ j, image = some j := by
  cases fail with
  | seek => exact ⟨rfl, _, rfl⟩
  | splice _ denied =>
    obtain ⟨_, paid⟩ := grant err len origin
    cases d <;> change (writes err len).allocate origin vacantHome (pair v) = _ at denied <;>
      rw [paid] at denied <;> cases denied

-- The first insert returns success. At exactly one MiB the second
-- insert reports the failed search, yet both entries are in the tree.
theorem stop {p} (checked : Ordered.specs.property p) (err : Error)
    (len : v.length = 524287) (d : Side) :
    let plan := writes err len
    let xs := [first d v]
    let e := second d v
    ∃ y post log j,
      Call plan origin (stage d []) (front d []) (back d []) (.insert d (first d v))
        origin (stage d xs) (front d xs) (back d xs) y ∧ y.out = accepted ∧
      Failure plan origin (stage d xs) (front d xs) (back d xs) (.insert d e)
        err post log (.stored j (some e)) ∧
      Public (insert d) (stage d xs) (insertArgs e) err.insert post true log ∧ Blocked post ∧
      Kept slices post j (pair v) ∧ Extra [] j.rows [y] e ∧
      lookup e.1 j.rows = some v ∧ j.rows.length = 2 := by
  have laws : Law := checked.2.2.2.2.1.edits
  have start : Ready slices origin (stage d []) (front d []) (back d []) := by
    cases d <;> exact .resting trivial .empty
  have typed (e : Entry) : Typed slices e :=
    ⟨(fun h => nomatch h), fun h => nomatch h⟩
  have one : RunClient.extend d [] (first d v) = [first d v] := by cases d <;> rfl
  have two : RunClient.extend d [first d v] (second d v) = pair v := by cases d <;> rfl
  have ok : limits (first d v) = none := by cases d <;> exact allowed len _
  have ok' : limits (second d v) = none := by cases d <;> exact allowed len _
  have empty : FitsAt slices.cfg (front d []) (back d []) (first d v).1 := by
    cases d <;> exact ⟨(fun _ m => nomatch m), fun _ m => nomatch m⟩
  have beginRun := RunClient.push laws (writes err len) rfl start (typed _) ok empty
  dsimp only at beginRun
  rw [one] at beginRun
  rcases beginRun with ⟨_, y, call, out, edit⟩ | ⟨full, _⟩
  · rcases RunClient.push laws (writes err len) rfl call.next (typed _) ok' (order d v) with
      small | failed
    · have lt := small.1
      rw [two] at lt
      change 1 + v.length + (1 + v.length + 0) < threshold at lt
      rw [len] at lt
      exact False.elim (Nat.lt_irrefl threshold lt)
    rcases failed.2 with
      ⟨_, _, _, resumed⟩ | ⟨why, post, log, _, _, stopped, fail, ran, blocked⟩
    · exact False.elim (denied resumed)
    obtain ⟨same, j, rfl⟩ := installed stopped
    subst why
    have effect := laws.afterError _ _ _ _ _ _ _ _ _ _ _ (.step call .done) call.next
      _ _ _ _ _ _ fail (writes err len)
    obtain ⟨_, kept, extra⟩ := effect
    have rows : front d [first d v] ++ second d v :: back d [first d v] = pair v := by
      cases d <;> rfl
    rw [rows] at kept
    have originRows : front d [] ++ back d [] = [] := by cases d <;> rfl
    rw [originRows] at extra
    have value := (extra.2.2 (second d v).1).trans (ite_eq_left rfl)
    have count := extra.2.1
    simp only [tally, edit] at count
    have actual : (second d v).2 = v := by cases d <;> rfl
    rw [actual] at value
    exact ⟨y, _, _, j, call, out, fail, ran, blocked, kept, extra, value, count⟩
  · have small : size [first d v] < threshold := by
      cases d <;> change 1 + v.length + 0 < threshold <;> rw [len] <;> decide
    exact False.elim ((Nat.not_le_of_lt small) full)

end MutCursor.Threshold
