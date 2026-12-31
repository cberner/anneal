-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushStoredSpec
import FlushSeek
import FlushClose
import BufferProgress
import TreeCheckVerify

namespace TableProgress.Flush
open Spec Point PageLog
open TreeFlow.SpliceRun (Batch)
open TreeEdit.Flush (Cursor Saved)

private theorem endpoint (xs : List Entry) (desc : Bool) (ne : xs ≠ []) :
    ∃ x, Selected xs desc x ∧ x ∈ xs := by
  induction xs with
  | nil => exact False.elim (ne rfl)
  | cons x xs ih =>
    cases desc with
    | true => exact ⟨x, ⟨xs, rfl⟩, .head _⟩
    | false =>
      cases xs with
      | nil => exact ⟨x, ⟨[], rfl⟩, .head _⟩
      | cons y ys =>
        obtain ⟨z, selected, mem⟩ := ih (fun h => nomatch h)
        obtain ⟨pre, split⟩ := (show ∃ pre, y :: ys = pre ++ [z] from selected)
        exact ⟨z, ⟨x :: pre, congrArg (x :: ·) split⟩, .tail _ mem⟩

private theorem stored {c d s h t v fs earlier later}
    (base : TreeEdit.Starts c d s h t) (saved : Saved c s h t 0 v fs earlier later) :
    leaf c s v.root v.rows := by
  cases saved with
  | root => exact base.2.1.2
  | child _ l v _ _ _ _ _ _ _ _ old _ =>
    exact (old v (List.mem_append.mpr (.inr (.head _)))).2

variable {b : Batch} {d : Directory} {s : Store} {g : TreeEdit.Flush.Gap}

private theorem prepare (gap : Cursor b d s g) (desc : Bool) :
    ∃ p, Prepared b s g desc p ∧ b.prior = prior p := by
  let ⟨_, _, eq, _, _, src⟩ := gap
  cases old : b.source with
  | none =>
    rw [old] at src
    obtain ⟨_, left, right, _⟩ := src
    refine ⟨none, ⟨old, left, right, ?_⟩, ?_⟩
    · rw [eq, TreeEdit.Flush.Gap.buffer, left, right, List.nil_append, List.append_nil]
    · rw [Batch.prior, old]; rfl
  | some o =>
    rw [old] at src
    obtain ⟨t, v, base, _, _, root, rows, saved⟩ := src
    obtain ⟨page, live, fields⟩ := Fields.leaf_fields (stored base saved)
    rw [rows] at fields
    rw [root] at live
    let p : Place := ⟨o, page, g.left.length, g.left.length + g.right.length⟩
    refine ⟨some p, ⟨old, live, fields, rfl, rfl, ?_, Buffer.completed _ _ _ _ _ _ rfl⟩, ?_⟩
    · cases desc <;> exact Buffer.completed _ _ _ _ _ _ (Nat.zero_add _)
    · rw [Batch.prior, old]; rfl

private theorem build (input : b.Inputs d s) (gap : Cursor b d s g) (desc opening prev) :
    ∃ p x, Buffered b s g p ⟨desc, opening, prev, x, b.add⟩ := by
  obtain ⟨p, prep, same⟩ := prepare gap desc
  obtain ⟨x, choose, mem⟩ := endpoint g.run desc gap.1
  have count := gap.2.1
  have rows := gap.2.2.1
  have active : b.add ≠ 0 := by
    rw [count]
    intro zero
    exact gap.1 (List.eq_nil_of_length_eq_zero zero)
  have hit : x ∈ b.entries := by
    rw [rows, TreeEdit.Flush.Gap.buffer]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr mem)))
  have ⟨width, size⟩ := input.legal x hit
  have legal : Scan.Legal b.c (.included x.1) :=
    ⟨Nat.lt_of_le_of_lt size (by decide), width⟩
  refine ⟨p, x, ready _, choose, ?_, prep, same, active, rfl, count, rows, ?_⟩
  · cases desc <;> exact legal
  · rw [Batch.initial, same, rows]

private theorem retirement : Retirement := by
  constructor
  · intro c immediate q ps
    induction ps generalizing q with
    | nil =>
      change Retires c immediate q [] (q ++ [])
      rw [List.append_nil]
      exact .done _
    | cons p ps ih =>
      rw [List.map_cons, List.filter_cons]
      cases free : immediate p with
      | true => exact .now free (ih q)
      | false =>
        have step := ih (q ++ [TreeFlow.num p])
        rw [List.append_assoc] at step
        exact .later free step
  · intro a x k same immediate q
    rw [TreeFlow.SpliceRun.Frame.direct]
    simp only [same, Bool.false_eq_true, ite_false, List.map_nil]
    exact .done _

private theorem published (batches : TreeFlow.SpliceRun.Progress.Law)
    {f cmp a p r} (ord : KeyOrder b.c cmp) (sep : Separates b.c b.sep)
    (input : b.Inputs d s) (gap : Cursor b d s g) (buffer : Buffered b s g p r)
    (enough : b.SupplyFits d) : Published f cmp b d s g a p r := by
  have preserve := (TreeCheck.production.2.2.1 _ _ ord _ sep).2
  obtain ⟨_, _, old, count, small, x, crown, install, commit⟩ :=
    preserve b d s g rfl rfl input gap enough
  let ⟨_, _, legal, _, _, active, _⟩ := buffer
  obtain ⟨verified, protect, db, ran, images, disjoint, kept, live⟩ := commit
  refine ⟨batches.1 b d s input enough, old, count,
    x, crown, install, verified, protect, db, ran, images, disjoint, kept, live, ?_⟩
  obtain ⟨t, root, rows, treeOk, _⟩ := live
  refine ⟨t, root, rows, treeOk, ?_⟩
  intro immediate u
  refine ⟨retirement.1 b.c immediate a.pool.retired b.releases, ?_,
    applied _ _ _ _ _ _ active, finalize .., ?_⟩
  · rw [rootAt, root, rows, count]; rfl
  intro allow fault w
  have below : t.rows.length < 2 ^ 64 := by
    rw [rows]; exact Nat.lt_trans small (by decide)
  obtain ⟨z, seek⟩ := refocus (w := w) ord (Scan.pointRouting f ord) treeOk below
    r.gap legal (u.apply a).pool 999 fault
  exact ⟨z, seek, applied _ _ _ _ _ _ active⟩

theorem law (batches : TreeFlow.SpliceRun.Progress.Law) : Law := by
  refine ⟨retirement, reset, quiet, ?_⟩
  intro f cmp b d s g _ ord sep input gap pool _ desc opening prev a
  obtain ⟨p, x, buffer⟩ := build input gap desc opening prev
  refine ⟨p, x, buffer, ?_, published batches ord sep input gap buffer⟩
  intro e
  have active := buffer.2.2.2.2.2.1
  exact ⟨batches.2.1 b e input.live, fun _ => applied _ _ _ _ _ _ active, finalize ..⟩

end TableProgress.Flush
