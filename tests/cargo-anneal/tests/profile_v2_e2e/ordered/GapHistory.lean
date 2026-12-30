-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedSpec
import SpliceGrowth
import WordOrder
import Map
import Init.Data.List.TakeDrop
import Init.Data.List.Pairwise

namespace InsertRun.History
open Spec

-- The split is the number of earlier rows that precede the new leaf.
-- It affects the buffer representation, never the visible bounds.
structure Input where
  descending : Bool
  reopen : Bool
  split : Nat
  item : Entry

-- After a successful flush, a new leaf may start partway through
-- the old prefix. Reopen on each change in direction or when a
-- same-direction run has been closed. Only the logical split is
-- modeled here. The wrapper must preserve the gap through the flush.
def prepare (s : State) (a : Input) : State :=
  if a.descending = s.descending ∧ a.reopen = false then s
  else ⟨a.descending, s.before.take a.split, s.before.drop a.split, [], s.after⟩

theorem unchanged (s : State) (a : Input) :
    (prepare s a).before = s.before ∧ (prepare s a).after = s.after := by
  unfold prepare
  split
  · exact ⟨rfl, rfl⟩
  · cases a with
    | mk d _ n e =>
      cases d <;> simp [State.before, State.after, List.take_append_drop]

-- The accepted rows are recorded in request order, including reversals.
inductive Steps (tb fixed : Bool) : State → List Input → State → List Entry → Prop
  | nil {s} : Steps tb fixed s [] s []
  | declined {s a xs t ys}
      (reply : Rejects (program tb) fixed (prepare s a) a.item.1 true)
      (rest : Steps tb fixed (prepare s a) xs t ys) :
      Steps tb fixed s (a :: xs) t ys
  | accepted {s a xs t ys}
      (reply : Rejects (program tb) fixed (prepare s a) a.item.1 false)
      (rest : Steps tb fixed ((prepare s a).push a.item) xs t ys) :
      Steps tb fixed s (a :: xs) t (a.item :: ys)

def Valid (fixed : Bool) (c : Config) (s : State) :=
  ordered c s.rows ∧ ∀ e, e ∈ s.rows → Point.typed fixed e.1

def Result (fixed : Bool) (c : Config) (s t : State) (ys : List Entry) :=
  Valid fixed c t ∧ t.rows.length = s.rows.length + ys.length ∧
    (∀ e, e ∈ ys → lookup e.1 s.rows = none) ∧
    (ys.map Prod.fst).Nodup ∧
    ∀ q, lookup q t.rows = (lookup q ys).or (lookup q s.rows)

private theorem missing {k : Bytes} {ys : List Entry}
    (different : ∀ e, e ∈ ys → e.1 ≠ k) : lookup k ys = none := by
  induction ys with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨x, y⟩ := e
    have ne : k ≠ x := Ne.symm (different (x, y) (.head _))
    rw [lookup, ite_eq_right ne]
    exact ih (fun e m => different e (.tail _ m))

-- The client supplies the intended direction and the partition of the
-- prefix on reopening. It does not supply replies or an accepted list.
theorem run {p} (checked : Ordered.specs.property p)
    (tb fixed : Bool) (c : Config) (ord : KeyOrder c (cmp fixed))
    (s : State) (ok : Valid fixed c s) (xs : List Input)
    (each : ∀ a, a ∈ xs → Point.typed fixed a.item.1) :
    ∃ t ys, Steps tb fixed s xs t ys ∧ Result fixed c s t ys := by
  have law := checked.2.2.2.2.1.insertRun
  induction xs generalizing s with
  | nil =>
    exact ⟨s, [], .nil, ok, rfl, (fun _ h => nomatch h), .nil, fun _ => rfl⟩
  | cons a xs ih =>
    have same : (prepare s a).rows = s.rows := by
      rw [State.rows, (unchanged s a).1, (unchanged s a).2]
      rfl
    have v : Valid fixed c (prepare s a) := by
      unfold Valid
      rw [same]
      exact ok
    have next := fun a' (m : a' ∈ xs) => each a' (.tail a m)
    have typ := each a (.head _)
    obtain ⟨b, result, _, _, insert⟩ :=
      law.checks tb fixed c ord (prepare s a) v.1 v.2 a.item.1 typ
    cases b with
    | true =>
      obtain ⟨t, ys, step, res⟩ := ih (prepare s a) v next
      refine ⟨t, ys, .declined ((result true).mpr rfl) step, ?_⟩
      unfold Result at res
      rw [same] at res
      exact res
    | false =>
      have added : Inserted c (prepare s a) a.item := insert rfl a.item.2
      obtain ⟨_, _, rows, sorted, count, fresh, updates⟩ := added
      let u := (prepare s a).push a.item
      have valid : Valid fixed c u := by
        refine ⟨sorted, ?_⟩
        intro e m
        unfold u at m
        rw [rows] at m
        rcases List.mem_append.mp m with h | h
        · exact v.2 _ (List.mem_append_left _ h)
        · cases h with
          | head => exact typ
          | tail _ hh => exact v.2 _ (List.mem_append_right _ hh)
      obtain ⟨t, ys, step, after, size, absent, distinct, effect⟩ := ih u valid next
      have notEq : ∀ e, e ∈ ys → e.1 ≠ a.item.1 := by
        intro e m eq
        have h := absent e m
        rw [eq] at h
        unfold u at h
        rw [updates, ite_eq_left rfl] at h
        cases h
      refine ⟨t, a.item :: ys, .accepted ((result false).mpr rfl) step,
        after, ?_, ?_, ?_, ?_⟩
      · unfold u at size
        rw [size, count, same, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
      · intro e m
        rw [← same]
        cases m with
        | head => exact fresh
        | tail _ h =>
          have old := absent e h
          unfold u at old
          rw [updates, ite_eq_right (notEq e h)] at old
          exact old
      · apply List.nodup_cons.mpr
        refine ⟨?_, distinct⟩
        intro m
        obtain ⟨e, h, eq⟩ := List.mem_map.mp m
        exact notEq e h eq
      · intro q
        unfold u at effect
        rw [effect, updates, same]
        change (lookup q ys).or _ =
          (if q = a.item.1 then some a.item.2 else lookup q ys).or _
        by_cases eq : q = a.item.1
        · subst q
          rw [missing notEq]
          simp
        · simp [eq]

private theorem disagree {tb fixed s k}
    (yes : Rejects (program tb) fixed s k true)
    (no : Rejects (program tb) fixed s k false) : False := by
  unfold Rejects at yes no
  rw [yes] at no
  simp [flag] at no

-- A successful guard evaluation cannot return both flags. The
-- terminal state and accepted list are independent of the proof.
theorem unique {tb fixed s xs t ys u zs}
    (r : Steps tb fixed s xs t ys) (r' : Steps tb fixed s xs u zs) :
    t = u ∧ ys = zs := by
  induction r generalizing u zs with
  | nil => cases r' <;> exact ⟨rfl, rfl⟩
  | declined reply _ ih =>
    cases r' with
    | declined _ next => exact ih next
    | accepted h _ => exact False.elim (disagree reply h)
  | accepted reply _ ih =>
    cases r' with
    | declined h _ => exact False.elim (disagree h reply)
    | accepted _ next =>
      obtain ⟨same, equal⟩ := ih next
      exact ⟨same, congrArg (List.cons _) equal⟩

open Resume TreeEdit PageLog TreeFlow SpliceRun

-- Match the final pending run against a saved splice. Earlier
-- changes of direction use the logical reopening contract above.
theorem persisted {p} (checked : Ordered.specs.property p)
    (tb fixed : Bool) (b : Batch) (d : Directory) (db : Store) (g : Flush.Gap)
    (ord : KeyOrder b.c (cmp fixed)) (typed : Point.Types fixed b.c)
    (sep : Separates b.c b.sep) (input : b.Inputs d db) (gap : Flush.Cursor b d db g)
    (fits : b.SupplyFits d) (s t : State) (xs : List Input) (ys : List Entry)
    (ok : Valid fixed b.c s) (each : ∀ a, a ∈ xs → Point.typed fixed a.item.1)
    (actual : Steps tb fixed s xs t ys) (pending : t = live t.descending g) :
    (ys.map Prod.fst).Nodup ∧ (∀ e, e ∈ ys → lookup e.1 s.rows = none) ∧
    ∃ x, b.crown.nodes = [x] ∧ b.Installed x.p ∧
    ∃ after, PageLog.execute b.c db b.log = some after ∧
    ∃ v : View, v.root = x.p ∧
      readTree b.c after (Flush.height b + 1) x.p = some v ∧
      v.rows = t.before ++ t.after ∧ v.rows.length = s.rows.length + ys.length ∧
      (∀ q, lookup q v.rows = (lookup q ys).or (lookup q s.rows)) ∧
      Restores tb fixed b.c after (Flush.height b) v t := by
  obtain ⟨u, zs, steps, _, count, fresh, distinct, effect⟩ :=
    run checked tb fixed b.c ord s ok xs each
  obtain ⟨rfl, rfl⟩ := unique actual steps
  have law := checked.2.2.2.2.1.resume
  obtain ⟨x, crown, installed, _, _, after, ran, _, _, _, _, v, root, read, _,
    _, restored⟩ :=
    law fixed b d db g ord typed sep input gap fits
  obtain ⟨same, both⟩ := restored t.descending
  rw [← pending] at same both
  refine ⟨distinct, fresh, x, crown, installed, after, ran, v, root, read,
    same, ?_, ?_, both tb⟩
  · rw [same, count]
  · rw [same]
    exact effect

open Flush.Sample
open FillBounds.Sample (item)

-- The second attempt at key 3 must leave the first value intact.
-- Check the count and value on the root installed after growth.
theorem duplicate {p} (checked : Ordered.specs.property p) (tb : Bool) :
    seed.Installed (page 6 2) ∧
    ∃ db, PageLog.execute words blank seed.log = some db ∧
    ∃ v : View, readTree words db 3 (page 6 2) = some v ∧
      v.root = page 6 2 ∧ v.rows.length = 4 ∧
      lookup (little 8 3) v.rows = some (little 8 0) := by
  let s : State := ⟨false, [], [], [], []⟩
  let add := fun e => Input.mk false false 0 e
  let xs := [add (item 1), add (item 3), add (little 8 3, little 8 1),
    add (item 7), add (item 9)]
  have each : ∀ a, a ∈ xs → Point.typed true a.item.1 := by
    intro a m
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl <;> exact fun _ => rfl
  have trace : Steps tb true s xs (live false start) four := by
    cases tb <;> exact .accepted rfl (.accepted rfl (.declined rfl
      (.accepted rfl (.accepted rfl .nil))))
  obtain ⟨_, _, _, nodes, installed, db, ran, v, root, read, _, count, effect, _⟩ :=
    persisted checked tb true seed empty blank start (WordOrder.total base)
      ⟨rfl, rfl⟩ (MapProof.separator_law.2.1 _) initial cursor supply.1
      s _ xs four ⟨.nil, fun _ m => nomatch m⟩ each trace rfl
  rw [shape.2.2.2.2] at nodes
  cases nodes
  exact ⟨installed, db, ran, v, read, root, count, effect (little 8 3)⟩

end InsertRun.History
