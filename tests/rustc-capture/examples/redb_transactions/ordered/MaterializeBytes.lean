-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MaterializeBatch
import PageListProof

namespace MVCC.Materialize.Batch
open Reclaim Isolation Isolation.Driver PageListCodec

-- The example uses order-zero page numbers in the first region,
-- with two significant bytes. Write all eight bytes to the table.
def block (p : Nat) : Blob :=
  [UInt8.ofNat p, UInt8.ofNat (p / 256), 0, 0, 0, 0, 0, 0]

theorem read (p : Nat) (rest : Blob) (small : p < 401) :
    word 8 (block p ++ rest) = p := by
  change p % 256 + 256 * (p / 256 % 256 + 256 * 0) = p
  have low : p / 256 < 256 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr (Nat.lt_trans small (by decide))
  rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt low, Nat.mod_add_div]

theorem canonical (p : Nat) (small : p < 401) : normalize p = p := by
  have lo : p < 1048576 := Nat.lt_trans small (by decide)
  have hi : p < 576460752303423488 := Nat.lt_trans small (by decide)
  rw [normalized, Pages.canonical]
  change p / 576460752303423488 * _ + (p / 1048576 % 1048576) * _ +
    p % (1048575 / 2 ^ (p / 576460752303423488) + 1) = p
  rw [Nat.div_eq_of_lt hi, Nat.div_eq_of_lt lo]
  change 0 + p % 1048576 = p
  rw [Nat.zero_add, Nat.mod_eq_of_lt lo]

theorem decode (ps : List Nat) (small : ∀ p, p ∈ ps → p < 401) :
    chunks ps.length (ps.flatMap block) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons, List.flatMap_cons, chunks,
      read _ _ (small p (.head _)), canonical _ (small p (.head _))]
    exact congrArg (List.cons p) (ih (fun q mem => small q (.tail _ mem)))

theorem size (ps : List Nat) : (ps.flatMap block).length = 8 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
      Nat.mul_succ, Nat.add_comm]
    rfl

def key (n : UInt8) : Blob := [1, 0, 0, 0, 0, 0, 0, 0, n, 0, 0, 0, 0, 0, 0, 0]

-- The final reservation still has room for 400 pages. Use nonzero
-- padding to check that the u16 count limits the read.
def tail := List.replicate (8 * 399) (99 : UInt8)

def file : QueueIndex.File :=
  [(key 0, 144 :: 1 :: (List.range 400).flatMap block),
   (key 1, 1 :: 0 :: (block 400 ++ tail))]

theorem first (ps : List Nat) (len : ps.length = 400) (small : ∀ p, p ∈ ps → p < 401) :
    PageListCodec.pages (144 :: 1 :: ps.flatMap block) = some ps := by
  rw [PageListCodec.pages]
  change (if 2 + 8 * 400 ≤ _ then some (chunks 400 (ps.flatMap block)) else none) = _
  rw [List.length_cons, List.length_cons, size, len]
  change some (chunks 400 (ps.flatMap block)) = some ps
  rw [← len, decode ps small]

theorem last (pad : Blob) :
    stored (key 1) (1 :: 0 :: (block 400 ++ pad)) = some ⟨⟨1, 1⟩, [400]⟩ := by
  rw [stored, ite_eq_left (show (key 1).length = 16 from rfl), PageListCodec.pages]
  have fit : 2 + 8 * word 2 (1 :: 0 :: (block 400 ++ pad)) ≤
      (1 :: 0 :: (block 400 ++ pad)).length := by
    rw [List.length_cons, List.length_cons, List.length_append]
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_right 8 _))
  rw [ite_eq_left fit, Option.map_some]
  change some (Row.mk ⟨1, 1⟩ [normalize (word 8 (block 400 ++ pad))]) = _
  rw [read _ _ (by decide), canonical _ (by decide)]

theorem loaded : QueueIndex.load file = some rs := by
  have row : stored (key 0) (144 :: 1 :: (List.range 400).flatMap block) =
      some ⟨⟨1, 0⟩, List.range 400⟩ := by
    rw [stored, ite_eq_left (show (key 0).length = 16 from rfl), first _ List.length_range
      (fun p mem => Nat.lt_succ_of_lt (List.mem_range.mp mem))]
    rfl
  rw [file, QueueIndex.load, row, QueueIndex.load, last]
  rfl

def source : QueueIndex.Input := ⟨file, vs, []⟩

theorem checked (law : Law) :
    QueueIndex.Loaded (numbered writer rs) .immediate source rs [] ∧
    DurableRows.Bound (numbered writer rs) source rs := by
  apply (law _ _ _ ready).2.2.1 source [] rfl loaded rfl
  refine ⟨rfl, fun p => ?_⟩
  rw [QueueIndex.expected, QueueIndex.retired, released]
  split <;> rfl

end MVCC.Materialize.Batch
