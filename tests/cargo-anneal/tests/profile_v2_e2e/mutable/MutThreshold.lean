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
import SpliceRedirect
import Map

namespace MutCursor.Threshold
open Spec PageLog TreeFlow SpliceRun
open TreeEdit.Flush.Sample (page Below empty)

-- One key byte and 524287 value bytes contribute 512 KiB per entry.
-- Each oversized leaf needs an order-eight allocation. The separator
-- above the two leaves fits on one base page.
def config : Config := ⟨4096, none, none, fun _ _ => False⟩
noncomputable def slices : Profile :=
  ⟨false, byteKeys config, ⟨rfl, rfl⟩, ByteKeys.total config⟩

def row (k : Nat) (v : Bytes) : Entry := ([k], v)
def pair (v : Bytes) := [row 1 v, row 2 v]
def place (i n : Nat) : Rebuild.Grant := ⟨page i n, List.replicate (4096 * 2 ^ n) 0⟩
noncomputable def batch (v : Bytes) : Batch :=
  ⟨slices.cfg, pair v, byteSeparator none, fun i => place i 8, fun _ _ => place 2 0, 2, none⟩

variable {v : Bytes}

private theorem inputs (len : v.length = 524287) (db : Store) : (batch v).Inputs empty db := by
  refine ⟨⟨(by decide : 4096 < 4294967296), (fun _ bad => nomatch bad),
      (fun _ bad => nomatch bad)⟩,
    (fun _ _ _ _ bad => nomatch bad), (fun _ _ bad => nomatch bad), List.cons_ne_nil _ _,
    (by decide : 2 < 2 ^ 62),
    ⟨(by decide : 2 < 2 ^ 63), ?_, ?_,
      fun _ _ _ eq => (by cases eq), fun _ _ _ eq => (by cases eq)⟩,
    ?_, TreeEdit.Flush.Variable.encoder, (by decide : 0 < 2 ^ 63), ⟨[], trivial, rfl⟩,
    ⟨[], pair v, [], rfl, rfl⟩, (fun _ m => nomatch m), (fun _ m => nomatch m), .nil⟩
  · intro x m
    change x ∈ pair v at m
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> change 1 + v.length ≤ BuilderBudget.storedLimit <;>
      rw [len] <;> decide
  · refine .cons ?_ (.cons (fun _ m => nomatch m) .nil)
    intro x m
    cases List.eq_of_mem_singleton m
    rfl
  · intro x m
    refine ⟨fun _ eq => (by cases eq), ?_⟩
    change x ∈ pair v at m
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> change 1 ≤ BuilderBudget.fieldLimit <;> decide

private theorem one (len : v.length = 524287) (k : Nat) :
    leafSize slices.cfg [row k v] = 524300 := by
  simp [leafSize, Spec.payload, row, len]
  rfl

private theorem split (len : v.length = 524287) :
    (batch v).plan = [[row 1 v], [row 2 v]] := by
  have large : slices.cfg.pageSize < leafSize slices.cfg (pair v) := by
    simp [leafSize, Spec.payload, pair, row, len]
    decide
  have enough : ¬leafSize slices.cfg [row 2 v] < Nat.div slices.cfg.pageSize 3 := by
    rw [one len]
    decide
  change Splice.balance slices.cfg (Splice.leaves slices.cfg [] [row 1 v, row 2 v]) = _
  rw [Splice.leaves, ite_eq_right (fun h => Nat.lt_irrefl 1 h.1), Splice.leaves,
    ite_eq_left ⟨(by decide : 1 < 2), Or.inl large⟩]
  change Splice.balance slices.cfg [[row 1 v], [row 2 v]] = _
  rw [Splice.balance, ite_eq_right enough]

private theorem leaf {i d} (small : i < 1048576) (free : Below d i)
    (len : v.length = 524287) (k : Nat) :
    (place i 8).Fits slices.cfg d [row k v] ∧
      Below (PageLog.advance d ((place i 8).make [row k v])) (i + 1) := by
  refine ⟨⟨⟨free.fresh 8, ⟨⟨small, (by decide : 8 ≤ 20), (by decide : 1 * 2 ^ 8 ≤ 1048576)⟩,
    (by decide : 0 < 4096),
    List.length_replicate, ?_, ?_⟩⟩, fun bad => False.elim (Nat.lt_irrefl 1 bad)⟩,
    free.step _ rfl⟩
  · simp only [place, List.length_replicate]
    decide
  · simp only [place, List.length_replicate, one len]
    decide

private theorem fits (len : v.length = 524287) : (batch v).SupplyFits empty := by
  have fresh : Below empty 0 := fun _ _ eq => nomatch eq
  obtain ⟨a, d⟩ := leaf (by decide) fresh len 1
  obtain ⟨b, f⟩ := leaf (by decide) d len 2
  unfold Batch.SupplyFits
  simp only [Batch.spine, Batch.made, Batch.requests, Batch.leaves, split len]
  refine ⟨⟨a, b, trivial⟩, trivial, fun _ => ⟨⟨⟨f.fresh 0,
    ⟨⟨(by decide : 2 < 1048576), (by decide : 0 ≤ 20), (by decide : 1 ≤ 1048576)⟩,
      (by decide : 0 < 4096), List.length_replicate, ?_, ?_⟩⟩,
    fun bad => False.elim (Nat.lt_irrefl 1 bad), trivial⟩,
    fun bad => False.elim (Nat.lt_irrefl 1 bad)⟩⟩
  · change (place 2 0).buf.length < 2 ^ 63
    simp only [place, List.length_replicate]
    decide
  · change 61 ≤ (place 2 0).buf.length
    simp only [place, List.length_replicate]
    decide

private noncomputable def allocate (len : v.length = 524287)
    (i : Image) (h : Home) (xs : List Entry) : Allocation slices i h xs :=
  match h with
  | ⟨none, [], [], [], [], []⟩ =>
    if eq : xs = pair v then
      .grant (batch v) empty ⟨rfl, MapProof.separator_law.1 config,
        by rw [eq]; rfl, by rw [eq]; rfl, trivial, inputs len i.db, fits len⟩
    else .failed prior Scan.absent
  | _ => .failed prior Scan.absent

-- Grant the split, then deny the first fetch from the new root.
noncomputable def writes (err : Error) (len : v.length = 524287) : MutCursor.Storage slices :=
  ⟨allocate len, fun _ _ _ _ => .failed prior Scan.absent, ⟨reliable, prior⟩,
    ⟨reliable, prior⟩, ⟨reliable, prior⟩, ⟨fun _ _ => false, err⟩⟩

theorem grant (err : Error) (len : v.length = 524287) (i : Image) :
    ∃ g, (writes err len).allocate i vacantHome (pair v) = .grant (batch v) empty g := by
  refine ⟨⟨rfl, MapProof.separator_law.1 config, rfl, rfl, trivial,
    inputs len i.db, fits len⟩, ?_⟩
  change allocate len i vacantHome (pair v) = _
  simp [vacantHome, allocate]

end MutCursor.Threshold
