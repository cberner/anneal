-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepTrace
import PreSweepProof

namespace MVCC.Isolation.Driver.Loops
open Reclaim

theorem capture (e : ReturnCode.Early) (p : ReturnCode.Repair)
    (possible : e.possible p = true) :
    seen e p = some (atScan e.mode (stage e)) := by
  cases e with
  | repair => cases p <;> cases possible <;> rfl
  | checksum => cases p <;> rfl
  | _ => rfl

theorem carry : Carry := ⟨rfl, rfl, rfl, rfl⟩

theorem breaks : Breaks := ⟨rfl, rfl, rfl⟩

theorem pushed (m : Durability) (f : Family) (pending different : Bool) :
    pushId m f pending different =
      some (match m, f with
      | .immediate, _ => .accept different
      | .deferred, .data => .accept true
      | .deferred, .system => if pending then .accept different else .skip) := by
  cases m <;> cases f <;> cases pending <;> cases different <;> rfl

theorem get (b : Bool) : getPart b = some b := by cases b <;> rfl

theorem reached (found : Nat → Bool) (n : Nat) :
    gets found n = some (allParts found n) := by
  induction n with
  | zero => exact get _
  | succ n ih =>
    rw [gets, ih, allParts]
    cases allParts found n with
    | false => rfl
    | true => exact get _

theorem visited (m : Durability) (f : Family) (table : List Row) (k : Key) :
    fetch m f table k = some (visits m f table k) := by
  cases m with
  | immediate => rfl
  | deferred =>
    cases f with
    | data => rfl
    | system => exact reached _ _

theorem released (m : Durability) (f : Family) (hit tracked last : Bool) :
    freed m f hit tracked last = some (match m with
      | .immediate => true
      | .deferred => hit) := by
  cases m with
  | immediate => rfl
  | deferred =>
    rw [freed, claim]
    cases f <;> cases hit <;> rfl

variable {M : Type} {x : World M} {m : Durability} {f : Family}
  {table : List Row} {info : Tracking} {b : Flush}

theorem drained (ps : List Nat) :
    drain m f (claimable x m) info ps = some (ps.filter (claimable x m)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hit : freed m f (claimable x m p) (info p).1 (info p).2 =
        some (claimable x m p) := by rw [released]; cases m <;> rfl
    rw [drain, hit, ih, List.filter_cons]
    cases claimable x m p <;> rfl

def chunk (x : World M) (m : Durability) (f : Family) (table : List Row) (r : Row) :=
  if visits m f table r.key then r.pages.filter (claimable x m) else []

theorem stepEq (last : Option Nat) (r : Row) :
    step x m f table info (upper x m) last r =
      some (if candidate x m f r.key.id ∧ r.key.id < upper x m then
        Step.visit (decide (¬(last = some r.key.id ∧ grouped m f = true)))
          (chunk x m f table r)
        else Step.skip) := by
  simp only [step, pushed, visited, drained]
  by_cases low : r.key.id < upper x m
  · simp only [low, true_and, and_true, chunk]
    cases m with
    | immediate => simp [candidate, inWindow, grouped, visits]
    | deferred =>
      cases f with
      | data =>
        cases h : decide (Reclaim.low x.window (upper x .deferred) ≤ r.key.id) <;>
          simp [candidate, inWindow, grouped, visits, h]
      | system =>
        cases h : decide (Reclaim.low x.window (upper x .deferred) ≤ r.key.id) <;>
          by_cases j : r.key.id ∈ x.window.work <;>
          simp [candidate, inWindow, grouped, h, j]
        split <;> rfl
  · simp [low]

def chunks (x : World M) (m : Durability) (f : Family) (table : List Row) :
    List Row → List (List Nat)
  | [] => []
  | r :: rs =>
    if r.key.id < upper x m then chunk x m f table r :: chunks x m f table rs
    else chunks x m f table rs

def batch (x : World M) (m : Durability) (f : Family) (table : List Row)
    (last : Option Nat) (rs : List Row) : Batch :=
  let rows := candidates x m f rs
  ⟨chunks x m f table rows, reportedIds (grouped m f) (upper x m) last rows⟩

theorem run (last : Option Nat) (rs : List Row) :
    iterate x m f table info (upper x m) last rs = some (batch x m f table last rs) := by
  induction rs generalizing last with
  | nil => rfl
  | cons r rs ih =>
    rw [iterate, stepEq]
    cases take : candidate x m f r.key.id with
    | false => simp [batch, candidates, take, ih]
    | true =>
      by_cases low : r.key.id < upper x m
      · by_cases same : last = some r.key.id ∧ grouped m f = true <;>
          simp [batch, candidates, take, ih, chunks, low, reportedIds, same]
      · simp [batch, candidates, take, ih, chunks, low, reportedIds]

theorem flatten (rs : List Row) :
    (chunks x m f table rs).flatten =
      (collect (upper x m) (rs.filter fun r => visits m f table r.key)).filter
        (claimable x m) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases k : visits m f table r.key <;>
      by_cases low : r.key.id < upper x m <;>
      simp [chunks, chunk, k, low, ih, collect]

theorem done (x : World M) (m : Durability) (info : Tracking) (data system : List Row) :
    scan x m info data system = some (batch x m .data data none data,
      batch x m .system system none system) := by
  rw [scan, decoded, ← show upper x m =
    high x.window ((Pass.normal m).phase x.db.clock) from rfl]
  simp only [run, Option.bind_some, Option.map_some]

theorem emitted (x : World M) (m : Durability) (info : Tracking) (data system : List Row) :
    (scan x m info data system).map results =
      some (callbacks x m .data data ++ callbacks x m .system system,
        processed x m .data data ++ processed x m .system system) := by
  rw [done]
  simp only [Option.map_some, results, batch, flatten, callbacks, processed]

theorem extracted (x : World M) (hi : Nat) (info : Tracking) (table : List Row)
    (last : Option Nat) (rs : List Row) :
    ∃ out, iterate x .immediate .data table info hi last rs = some out ∧
      out.chunks.flatten = collect hi rs ∧ out.ids = ids hi last rs := by
  induction rs generalizing last with
  | nil => exact ⟨_, rfl, rfl, rfl⟩
  | cons r rs ih =>
    rw [iterate]
    by_cases low : r.key.id < hi
    · let ⟨out, applyRows, released, pushedIds⟩ := ih (some r.key.id)
      have take : step x .immediate .data table info hi last r =
          some (.visit (decide (last ≠ some r.key.id)) r.pages) := by
        simp only [step, pushed, visited, drained]
        simp [low, inWindow, visits, claimable]
      rw [take]
      refine ⟨⟨r.pages :: out.chunks,
        if last = some r.key.id then out.ids else r.key.id :: out.ids⟩, ?_, ?_, ?_⟩
      · simp [applyRows]
      · simp [collect, low, released]
      · rw [pushedIds]
        simp [ids, reportedIds, low]
    · have skip : step x .immediate .data table info hi last r = some .skip := by
        simp [step, low]
      rw [skip]
      let ⟨out, applyRows, released, pushedIds⟩ := ih last
      exact ⟨out, applyRows, by simp [collect, low, released],
        by rw [pushedIds]; simp [ids, reportedIds, low]⟩

theorem late (x : World M) (purge : Nat) (info : Tracking) (rs : List Row) :
    after x purge info rs = some (pages x.window purge rs,
      transactions x.window purge rs) := by
  let ⟨out, applyRows, released, ids⟩ :=
    extracted x (high x.window (.after purge)) info rs none rs
  simp only [after, decoded, Option.bind_some, applyRows, Option.map_some, released, ids,
    pages, transactions]

theorem executed : Executed x m b ↔ Complete x m b := by
  constructor
  · rintro ⟨data, system, info, tables, result⟩
    rw [emitted] at result
    have eq := Option.some.inj result
    exact ⟨data, system, tables, congrArg Prod.fst eq.symm, congrArg Prod.snd eq.symm⟩
  · rintro ⟨data, system, tables, pages, ids⟩
    refine ⟨data, system, fun _ => (false, false), tables, ?_⟩
    rw [emitted, pages, ids]

theorem cut {e : ReturnCode.Early} (hit : Stopped x e b) : Cut x e b := by
  unfold Stopped at hit
  unfold Cut
  cases err : stage e <;> rw [err] at hit
  · exact hit
  · let ⟨notMarked, data, system, info, d, s, tables, seen, before, after, part⟩ := hit
    refine ⟨notMarked, data, system, tables, ?_⟩
    rw [done] at seen
    cases seen
    have batches (f : Family) (rs : List Row) :
        callbacks x e.mode f rs =
          (batch x e.mode f rs none rs).chunks.flatten := (flatten _).symm
    dsimp only
    rw [batches, batches]
    cases mode : e.mode <;> rw [mode] at part
    · refine ⟨⟨after.flatten, ?_⟩, fun h => by cases h⟩
      rw [← List.flatten_append, part.1, List.flatten_append, part.2]
    · refine ⟨⟨after.flatten, ?_⟩, fun _ => ⟨_, part.2⟩⟩
      rw [part.1, List.flatten_append, part.2, List.append_assoc]
  · have full := executed.mp hit
    exact ⟨full, full.coverage⟩

theorem law : Law :=
  ⟨carry, breaks, capture, fun _ _ =>
    ⟨emitted _, late _, fun _ _ => executed, fun _ _ h => cut h⟩⟩

end MVCC.Isolation.Driver.Loops
