-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteRun
import PageInputProofs

namespace Write
open Trusted.MirAst Trusted.MirSemantics Spec PageInput
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec

theorem word_ok {n : Nat} (h : n < 18446744073709551616) :
    checkValV2 (word n) sizeTy = true :=
  unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) h)

theorem small_word {n : Nat} (h : n < 65536) :
    (BitVec.ofNat 128 n).toNat = n :=
  toNat_bvOfNat_128 (Nat.lt_of_lt_of_le h (intWidthModulus_le_2_128 .i16))

theorem four {old : Bytes} (h : 4 ≤ old.length) :
    ∃ a b c d tail, old = [a, b, c, d] ++ tail := by
  match old with
  | a :: b :: c :: d :: tail => exact ⟨a, b, c, d, tail, rfl⟩
  | [] => cases h
  | [_] => exact False.elim (Nat.not_le_of_gt (by decide : 1 < 4) h)
  | [_, _] => exact False.elim (Nat.not_le_of_gt (by decide : 2 < 4) h)
  | [_, _, _] => exact False.elim (Nat.not_le_of_gt (by decide : 3 < 4) h)

theorem started {a pad x y : BitVec 8} {tail : Bytes} {count : Nat}
    (tag : BitVec 8) (v : Val) (h : 4 + tail.length < isizeMaxBytes)
    (fit : count < 65536) :
    let src := [a, pad, x, y] ++ tail
    let dst := [tag, pad] ++ little 2 count ++ tail
    start (supplied .mut src) base (UInt64.ofNat src.length)
      tag count v = some (.returned ⟨v, supplied .mut dst⟩) ∧
    Reads (supplied .mut dst) (view src) dst := by
  intro src dst
  have len : src.length = 4 + tail.length := List.length_append
  have same : dst.length = src.length := rfl
  have small : src.length < isizeMaxBytes := len ▸ h
  have n := toNat_uint64_ofNat_lt (Nat.lt_trans small (by decide))
  have room : 4 ≤ src.length := len ▸ Nat.le_add_right _ _
  have pos : 0 < src.length := Nat.lt_of_lt_of_le (by decide) room
  refine ⟨?_, (supply .mut (xs := dst) (same ▸ small)).2.2.1⟩
  unfold start
  rw [n, ite_eq_right (Nat.ne_of_gt pos)]
  have first : put (supplied .mut src) base 0 [tag] =
      some (supplied .mut ([tag, pad, x, y] ++ tail)) := rfl
  rw [first]
  dsimp only [Bind.bind, Option.bind]
  rw [ite_eq_left (And.intro room fit)]
  rfl

-- The count conversion occurs after the page tag store and before
-- the first table or data write. Preserve the rest of the allocation.
theorem tooMany {old : Bytes} {count : Nat} (tag : BitVec 8) (v : Val)
    (room : 4 ≤ old.length) (small : old.length < isizeMaxBytes)
    (over : 65536 ≤ count) :
    start (supplied .mut old) base (UInt64.ofNat old.length) tag count v =
      some (.aborted (supplied .mut (tag :: old.drop 1))) := by
  have n := toNat_uint64_ofNat_lt (Nat.lt_trans small (by decide))
  have pos : 0 < old.length := Nat.lt_of_lt_of_le (by decide) room
  unfold start
  rw [n, ite_eq_right (Nat.ne_of_gt pos)]
  have first : put (supplied .mut old) base 0 [tag] =
      some (supplied .mut (tag :: old.drop 1)) := by
    obtain ⟨_, _, _, _, _, rfl⟩ := four room
    rfl
  rw [first]
  dsimp only [Bind.bind, Option.bind]
  rw [ite_eq_right (fun h => Nat.not_lt_of_ge over h.2)]
  rfl

theorem countWord {n : Nat} (h : n < 2^64) :
    (BitVec.ofNat 128 n).toNat = n :=
  toNat_bvOfNat_128 (Nat.lt_of_lt_of_le h (intWidthModulus_le_2_128 .isize))

end Write
