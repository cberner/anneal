-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageWordClient
import TableBytesProof

namespace MVCC.PageWord
open Pages TableBytes

private theorem divisor {d : Nat} (small : d ≤ 20) :
    1048575 / 2 ^ d + 1 = 1048576 / 2 ^ d ∧ 1048576 / 2 ^ d ∣ 1048576 := by
  have divides : 2 ^ d ∣ 1048576 := Nat.pow_dvd_pow 2 small
  have exactBytes := Nat.div_mul_cancel divides
  have pos : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have lo : 1048575 / 2 ^ d < 1048576 / 2 ^ d :=
    (Nat.div_lt_iff_lt_mul pos).mpr (exactBytes.symm ▸ (by decide : 1048575 < 1048576))
  have hi : 1048575 < (1048575 / 2 ^ d + 1) * 2 ^ d :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  refine ⟨Nat.le_antisymm lo ?_, ⟨2 ^ d, exactBytes.symm⟩⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [exactBytes]
  exact hi

theorem encode {p : Spec.Page} (valid : p.valid) : Encoded p := by
  have same : page (number p) = localPage p :=
    congrArg localPage (TableBytes.address valid)
  have room : p.index < 1048576 / 2 ^ p.order :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr valid.2.2
  have small := Nat.lt_of_lt_of_le room (Nat.div_le_self _ _)
  refine ⟨same, same.symm ▸ valid, ?_, ?_⟩
  · have index : number p % 1048576 = p.index := congrArg M1.Page.index same
    have key : number p % (1048575 / 2 ^ p.order + 1) = p.index := by
      obtain ⟨limit, dvd⟩ := divisor valid.2.1
      rw [limit, ← Nat.mod_mod_of_dvd _ dvd, index, Nat.mod_eq_of_lt room]
    unfold canonical
    rw [same]
    change p.order * 576460752303423488 + p.region * 1048576 +
      number p % (1048575 / 2 ^ p.order + 1) = number p
    rw [key, number, Nat.mul_comm p.order, Nat.mul_comm p.region,
      Nat.add_comm (576460752303423488 * _), Nat.add_assoc,
      Nat.add_comm (576460752303423488 * _), ← Nat.add_assoc,
      Nat.add_comm (1048576 * _)]
  · have bound := Nat.add_le_add (Nat.add_le_add (Nat.le_of_lt small)
      (Nat.mul_le_mul_left 1048576 (Nat.le_of_lt valid.1)))
      (Nat.mul_le_mul_left 576460752303423488 valid.2.1)
    exact Nat.lt_of_le_of_lt bound (by decide)

theorem law : Law := by
  refine ⟨fun _ => encode, ?_⟩
  intro g n z i located
  have enc := encode located.valid
  refine ⟨⟨located.positive, enc.valid, congrArg M1.Page.order enc.indices,
    enc.indices.symm ▸ located.fits, enc.indices.symm ▸ located.limit⟩, ?_⟩
  intro bs len
  exact ⟨enc.canonical, enc.valid, len.symm.trans (List.length_map UInt8.ofBitVec).symm⟩

end MVCC.PageWord
