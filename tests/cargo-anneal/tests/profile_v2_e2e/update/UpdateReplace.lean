-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateExamples
import LeafEditProofs
import EntryDriven

namespace Direct.Example
open Spec TreeFlow TreeFlow.Cascade TreeEdit PageLog Dispatch

-- Replacing the contents with an empty value shrinks the occupied
-- area, preserves the one-row count, and gives back the old bytes.
noncomputable def onPage (buf : Bytes) : Tip :=
  ⟨⟨bc, far, buf, 999, 1, [], []⟩, true, true, true, ([], content), [], []⟩

noncomputable def tip := onPage image

def Replaced (s : Store) :=
  OldValue s ∧
  Update.Inserted false bc (present (header far 999 1)) [] []
    (Update.saved (some content)) ∧
  Update.Count false (present (header far 999 1)) 1 ∧
  ∃ g db level,
    Update.Public.Insert false bc Calls.insertBytes (present (header far 999 1))
      (present (header far 999 1)) [] [] (present g) ∧
    Update.Guard.Reads false g content ∧
    (∀ live, Update.Guard.value live g = some content) ∧
    PageLog.execute bc s [⟨far, tip.edit⟩] = some db ∧
    readKey bc db compareBytes (level + 1) (some far) [] = some (some [])

private theorem shrinks {s : Store} {buf : Bytes}
    (ok : leaf bc s far rows) (old : s far = some buf) :
    (onPage buf).x.CanEdit (onPage buf).a := by
  refine ⟨rfl, ?_⟩
  change LeafEdit.sufficientReplace bc 0 [] buf
  have len := (LeafEdit.positions ok old).2.1
  refine ⟨?_, ?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (len.symm ▸ (by decide : leafSize bc rows < 4294967296))
  · exact Int.le_trans (Int.sub_le_self _ (Int.natCast_nonneg _))
      (Int.natCast_nonneg _)

noncomputable def editCall := Reads.Path.leaf tip .edit

private theorem permit (s : Store) (ok : Present bc s current)
    (old : s far = some image) :
    editCall.Allowed (byteSeparator none) current s := by
  have live : tip.Open current s := by
    refine ⟨rfl, old, ⟨?_, ?_, by decide, by decide⟩, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro _ h
      cases h
    · intro _ h
      cases h
    · intro x member
      cases List.eq_of_mem_singleton member
      decide
    · intro _ h
      cases h
    · intro _ h
      cases h
    · intro h
      cases h
  have permitted := shrinks (ok far (.leaf rows) rfl) old
  exact ⟨live, fun _ => rfl, (fun h => by cases h), permitted⟩

private theorem allows (s : Store) (ok : Present bc s current)
    (old : s far = some image) :
    Put (byteSeparator none) current s tip.a true (Rebuild.result tip.x far none)
      [⟨far, tip.edit⟩] [far] := by
  obtain ⟨live, key, ordinary, permitted⟩ := permit s ok old
  exact .tip tip live (.fast ordinary permitted)
    ⟨key, fun _ _ someKey => by cases someKey⟩

theorem replaceOne (proof : Update.Production) {s} (ok : Created s) : Replaced s := by
  obtain ⟨known, _, old, t, name, items, base⟩ := ok
  obtain ⟨_, path, _, _, _, _, prior, _, call, observe, _, _, db, run, _, _, _, _, result⟩ :=
    (proof.2.2.2.2 cfg).2.1.2 current s 0 t _ _ _ _ _ _ base rfl name.symm
      (allows s known old) (.keep rfl)
  rw [items] at path prior call result observe
  obtain ⟨g, _, _, returned, reads, _, bytes⟩ := observe rfl
  obtain ⟨level, root, atRoot, _, _, count, clean⟩ := result
  have hit : lookup [] (Update.rows (some t)) = some content := by
    rw [Update.singleton, items]
    rfl
  have read := (Update.replace clean hit).2.2
  rw [atRoot] at read
  exact ⟨oldValue proof path, call, count, g, db, level, returned, reads,
    bytes, run, read⟩

-- Even the same drop action and span cannot justify a different
-- source. Reading an empty owned buffer cannot yield the old bytes.
theorem wrongPayload (db : Store) :
    Update.Guard.value db (Update.oldGuard (.tagged 2 [.page []])
      0 content.length absent) ≠ some content := by
  intro bad
  cases bad

theorem wrongSlot :
    ¬Update.Selected compareBytes [] true
      (.stop far image rows 1 far false) := by
  intro bad
  change some (0, true) = some (1, true) at bad
  cases bad

-- The same primitive answers must allow a complete run.
-- A replacement cannot finish with the return tuple of a fresh insert.
def ReturnsOld (s : Store) :=
  ∃ ps, Update.Frame.Issued true (Update.Guard.returned editCall content)
      current s editCall.tip editCall.base.2 editCall.up.a true
      editCall.up.ids editCall.up.rs ps ∧
    (∃ ys, Update.Frame.Reports ps ys) ∧
    ∀ (r : TreeFlow.Grow.Result) ys, r.old = none →
      ¬Update.Frame.Reports ps (success r.arg :: ys)

-- Exercise both operations with only local service inputs on the same
-- tracked store. Neither branch needs a new grant. The first ends with
-- the replacement value and the second ends with the empty tree.
def cache (s : Store) : Cache := ⟨s, fun p => mark (current p), true⟩

-- The same leaf borrowed from an earlier transaction cannot shrink
-- in place. A one-page rebuild reaches the continuation at block 226.
-- Replacing its saved guard with None would lose the previous bytes.
noncomputable def borrowed := { tip with own := false }

def fresh : Rebuild.Grant := ⟨⟨2, 0, 0⟩, List.replicate 64 0⟩

theorem elsewhere {p : Page} (diff : far.region ≠ p.region) :
    Fresh current p := by
  intro q node loc
  by_cases same : q.region = far.region
  · exact Or.inl (by rw [same]; exact Ne.symm diff)
  · change (if q.region = far.region ∧ q.index = far.index ∧ q.order = far.order
      then some (.leaf rows) else none) = some node at loc
    rw [ite_eq_right (fun h => same h.1)] at loc
    cases loc

noncomputable def rebuildCall := Reads.Path.leaf borrowed (.single fresh)

private theorem rebuildAllowed {s} (known : Present bc s current)
    (old : s far = some image) :
    rebuildCall.Allowed (byteSeparator none) current s := by
  have op := (permit s known old).1
  have opened : borrowed.Open current s :=
    ⟨op.whereAt, op.saved, op.input, op.pairs, op.gap, op.miss⟩
  have room : Fresh current fresh.p := elsewhere (by decide)
  have skip : ¬1 < borrowed.rows.length := by decide
  refine ⟨opened, fun _ => rfl, ⟨?_, ?_, ?_, ?_⟩, fun h => skip h.1,
    ⟨room, ⟨⟨by decide, by decide, by decide⟩, by decide,
      List.length_replicate, by decide, by decide⟩⟩, fun h => False.elim (skip h)⟩
  · intro bad; cases bad
  · intro bad; cases bad.1
  · intro _; decide
  · intro bad; cases bad

def Rebuilt (s : Store) :=
  let u := rebuildCall.up
  ∃ ps, Update.Frame.Issued true (Update.Guard.returned rebuildCall content)
      current s borrowed rebuildCall.base.2 u.a true u.ids u.rs ps ∧
    (∃ obs, Update.Call.inserting false Calls.insertBytes 1 u.a fresh.p ps obs) ∧
    ∀ obs, Update.Call.inserting false Calls.insertBytes 1 u.a fresh.p ps obs →
      obs.outer.value ≠ success absent ∧
      ∀ r : Grow.Result, r.old = none → obs.reply ≠ success r.arg

theorem rebuildReturnsOld (proof : Update.Native) {s} (ok : Created s) : Rebuilt s := by
  obtain ⟨known, _, old, t, name, items, base⟩ := ok
  have live : backend.Tracks (cache s) current := fun _ => rfl
  have runs := proof.2 cfg (Update.Output false bc compareBytes)
    (fun _ _ _ _ _ _ _ _ _ out => out)
  have inputs := (runs.1.1.2.2 Cache backend (cache s) current lawful live).2.1
    0 t rebuildCall fresh base rfl name.symm rfl (rebuildAllowed known old)
      (fun _ _ bad => by cases bad)
  unfold Update.Call.Inserted at inputs
  rw [items] at inputs
  obtain ⟨ps, sent, _, _, built, ⟨⟨visit, rs, y⟩, seen, decoded, ran⟩, all⟩ := inputs
  have matchWrites := Option.some.inj (decoded.symm.trans (built visit seen).2)
  change rs = _ at matchWrites
  subst rs
  refine ⟨ps, sent, ⟨visit, seen⟩, ?_⟩
  intro obs observed
  have actual := all ⟨obs, _, y⟩ ⟨observed, (built obs observed).2, ran⟩
  have delivered := actual.2.1
  constructor
  · intro missing
    have bad := delivered.2.2.2.2.2.2.2.2.symm.trans missing
    cases bad
  · intro r missing reported
    have eq := delivered.1.symm.trans reported
    unfold Grow.Result.arg Grow.Result.saved at eq
    rw [missing] at eq
    have slot := congrArg (fun x => match x with
      | .tagged _ [.fields [_, _, _, _, g]] => g
      | _ => unit) eq
    cases slot

theorem publicRun (proof : Update.Native) {s} (ok : Created s) :
    ∃ t : View, t.rows = rows ∧
      (∃ y, Run backend bc (cache s) [⟨far, tip.edit⟩] y ∧
        ReturnsOld s ∧
        Update.Guard.value y.read (Update.Guard.returned editCall content) =
          some content ∧
        Update.Output false bc compareBytes s 0 (some t) [] (some [])
          (some content) y.read (some (far, stale)) 1) ∧
      (∃ z y, Run backend bc (cache s) job.immediate z ∧
        Release backend bc z job y ∧
        Update.Guard.Held backend false Calls.deleteBytes bc job.start []
          999 1 job.reply.arg absent job (some content) z ∧
        Update.Output false bc compareBytes s 0 (some t) [] none
          (some content) y.read none 0) := by
  obtain ⟨known, _, old, t, name, items, base⟩ := ok
  have live : backend.Tracks (cache s) current := fun _ => rfl
  have runs := proof.2 cfg (Update.Output false bc compareBytes)
    (fun _ _ _ _ _ _ _ _ _ out => out)
  let unused : TreeFlow.Rebuild.Grant := ⟨far, []⟩
  refine ⟨t, items, ?_, ?_⟩
  · have answer := (runs.2.1 Cache backend (cache s) current lawful live).2
      0 t editCall unused base rfl name.symm rfl (permit s known old)
      (fun _ _ bad => by cases bad)
    obtain ⟨_, _, got, ⟨y, ran⟩, result⟩ := answer
    have output := (result y ran).2
    rw [items] at got output
    obtain ⟨_, ⟨ps, issued, progress, answers⟩, _, _, _, _, saved⟩ := got
    refine ⟨y, ran, ⟨ps, issued, progress, ?_⟩, saved _, output⟩
    intro r ys missing reported
    have eq := answers _ reported
    change some (success r.arg) = _ at eq
    unfold TreeFlow.Grow.Result.arg TreeFlow.Grow.Result.saved at eq
    rw [missing] at eq
    have slot := congrArg (fun x => match x with
      | some (.tagged _ [.fields [_, _, _, _, g]]) => g
      | _ => unit) eq
    cases slot
  · have seen : job.start.Open current s true := ⟨rfl, old, by decide, fun _ => by decide⟩
    have sample := (runs.1.1.1 _ _ _ _ job.start [] true base name.symm seen).mpr rfl
    have empty : job.reply = .empty := by
      rw [RemovePath.Job.reply, choice]
    have space : Cuts.Space bc (final current job.immediate) unused job.reply := by
      rw [empty]
      exact trivial
    have answer := (runs.2.2.2 Cache backend (cache s) current lawful live).2
      0 t job .leaf unused 999 [] base (fun h => nomatch h)
        rfl name.symm rfl rfl sample (ready old) space
    change (∃ z, Run backend bc (cache s)
      (job.immediate ++ (Cuts.install unused job.reply).2) z) ∧ _ at answer
    obtain ⟨⟨z, start⟩, guard⟩ := answer
    obtain ⟨got, ⟨y, drop⟩, done⟩ := guard z start
    have output := (done y drop).2.2.2.2
    have clear : Cuts.install unused job.reply = (none, []) := by rw [empty]; rfl
    rw [clear, List.append_nil] at start
    dsimp only [Cuts.Path.up] at got output
    rw [items, clear] at got output
    exact ⟨z, y, start, drop, got, output⟩

end Direct.Example
