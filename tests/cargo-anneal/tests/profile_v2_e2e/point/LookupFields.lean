-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LookupFieldsSpec
import FieldBounds
import Decode

namespace Point
open Spec Fields Dispatch

private theorem decodeChild {p : Page} {bs : Bytes}
    (valid : p.valid) (decoded : readNumber bs = p) :
    Trace GetMir.body_46 [.bytes bs] [] (number p) := by
  let n := readNat 8 bs
  have order : n / 576460752303423488 = p.order := congrArg Page.order decoded
  have shift : Nat.shiftRight n 59 % (2 ^ 8) = p.order := by
    have pos : Nat.shiftRight n 59 = n / 576460752303423488 :=
      Nat.shiftRight_eq_div_pow n 59
    rw [pos, order]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt valid.2.1 (by decide))
  have small : p.order < 64 := Nat.lt_of_le_of_lt valid.2.1 (by decide)
  have i : n % (2 ^ (20 - n / 576460752303423488)) = p.index :=
    congrArg Page.index decoded
  rw [order] at i
  have index : Nat.land n (Nat.shiftRight 1048575 p.order) = p.index := by
    rw [Decode.rightMask]
    exact (Anneal.NatBitwise.land_two_pow_sub_one_eq_mod n (20 - p.order)).trans i
  have guard : Nat.land n (Nat.shiftRight 1048575
      (Nat.shiftRight n 59 % (2 ^ 8))) < 2 ^ 32 := by
    rw [shift, index]
    have room : 2 ^ (20 - p.order) ≤ 1048576 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le 20 _)
    have bound : n % (2 ^ (20 - p.order)) < 2 ^ (20 - p.order) :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    rw [i] at bound
    exact Nat.lt_trans (Nat.lt_of_lt_of_le bound room) (by decide)
  have region : Nat.land (Nat.shiftRight n 20) 1048575 % (2 ^ 32) = p.region := by
    have eq : Nat.land (Nat.shiftRight n 20) 1048575 = p.region := by
      have bits := Anneal.NatBitwise.land_two_pow_sub_one_eq_mod (Nat.shiftRight n 20) 20
      have cut : Nat.shiftRight n 20 = n / 1048576 := Nat.shiftRight_eq_div_pow n 20
      have reg : n / 1048576 % 1048576 = p.region := congrArg Page.region decoded
      rw [cut] at bits ⊢
      exact bits.trans reg
    rw [eq, Nat.mod_eq_of_lt (Nat.lt_trans valid.1 (by decide))]
  have count : Nat.shiftRight n 59 % (2 ^ 8) < 64 := shift.symm ▸ small
  refine .jump rfl (.check rfl (by decide) (.check rfl count
    (.check rfl guard (.jump rfl (.check rfl (by decide) (.done rfl ?_))))))
  change Data.fields [.word (Nat.land (Nat.shiftRight n 20) 1048575 % (2 ^ 32)),
    .word (Nat.land n (Nat.shiftRight 1048575 (Nat.shiftRight n 59 % (2 ^ 8)))),
    .word (Nat.shiftRight n 59 % (2 ^ 8))] = number p
  rw [region, shift, index]
  rfl

theorem childDecoder : ChildDecoder :=
  ⟨rfl, rfl, .done rfl rfl, fun _ valid => decodeChild valid (by
    have h := Decode.page valid []
    rw [List.append_nil] at h
    exact h)⟩

private theorem count {page tag n} (h : Header page tag n) :
    Nat.mod (readNat 2 ((page.drop 2).take (4 - 2))) (2 ^ 64) = n := by
  rw [h.count.read_slice]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h.count.fits (by decide))

private theorem readKey {c : Config} {n i lo hi : Nat} {page k : Bytes}
    (pos : Slice page lo hi k) (vs ve : Nat) :
    LeafRead (leafArgs c page n) i k lo hi vs ve := by
  have start : lo ≤ hi := pos.size ▸ Nat.le_add_right _ _
  constructor
  · exact .call rfl (.jump rfl (.call rfl (.jump rfl
      (.check rfl ⟨start, pos.bound⟩ (.done rfl (congrArg Data.bytes pos.bytes))))))
  · exact .call rfl (.jump rfl (.jump rfl (.call rfl
      (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl)))))))

theorem opened {c page xs} (fields : LeafFields c page xs) :
    OpenLeaf c page xs := by
  have h := fields.header.count
  have slice : 2 ≤ 4 ∧ 4 ≤ page.length := ⟨by decide, h.bound⟩
  refine ⟨?_, .done rfl rfl, ?_⟩
  · exact .jump rfl (.jump rfl (.check rfl slice
      (.check rfl (slice_length h.bound) (.jump rfl (.jump rfl
      (.done rfl (congrArg (leafArgs c page) (count fields.header))))))))
  · intro i hi
    have both := fields.entry hi
    exact ⟨both.2, readKey both.1 _ _⟩

private theorem separator {r : Snapshot} {lo hi n i k} (c : Config)
    (pos : Slice r.image lo hi k) (inside : i < n) :
    BranchKey (branchArgs c r.page r.image n) r n i lo hi k := by
  have start : lo ≤ hi := pos.size ▸ Nat.le_add_right _ _
  exact .call rfl (.no rfl (Nat.not_le_of_gt inside)
    (.call rfl (.call rfl (.jump rfl (.jump rfl (.call rfl
    (.check rfl ⟨start, pos.bound⟩ (.jump rfl (.done rfl
      (congrArg (fun bs => present (.bytes bs)) pos.bytes))))))))))

-- The concrete arithmetic uses checksum bytes first, then eight
-- bytes per page number. Bound each operation by the end of the
-- selected slot, including when the rightmost child is chosen.
private theorem link (c : Config) (r : Snapshot) {n i p}
    (pos : ChildAt r.image n i p) (inside : i ≤ n)
    (small : r.image.length < 18446744073709551616) :
    BranchChild (branchArgs c r.page r.image n) r n i p := by
  let a := 16 * (n + 1)
  let b := 8 + a
  let d := 8 * i
  let off := childPos n i
  have endLt : off + 8 < 2 ^ 64 := Nat.lt_of_le_of_lt pos.bound small
  have offLt := Nat.lt_of_le_of_lt (Nat.le_add_right off 8) endLt
  have bLt := Nat.lt_of_le_of_lt (Nat.le_add_right b d) offLt
  have aLt := Nat.lt_of_le_of_lt (Nat.le_add_left a 8) bLt
  have dLt := Nat.lt_of_le_of_lt (Nat.le_add_left d b) offLt
  have span := And.intro (Nat.le_add_right off 8) pos.bound
  have len : off + 8 - off = 8 := Nat.add_sub_cancel_left _ _
  have eight : ((r.image.drop off).take (off + 8 - off)).length = 8 := by
    rw [len]
    exact slice_length pos.bound
  have bytes : (r.image.drop off).take (off + 8 - off) = p.encode := by
    rw [len]
    exact pos.bytes
  unfold BranchChild
  rw [← bytes]
  exact .call rfl (.no rfl (Nat.not_le_of_gt (Nat.lt_succ_of_le inside))
    (.jump rfl (.call rfl (.check rfl (Nat.not_le_of_gt aLt)
    (.check rfl (Nat.not_le_of_gt bLt) (.call rfl
    (.check rfl (Nat.not_le_of_gt dLt) (.check rfl (Nat.not_le_of_gt offLt)
    (.call rfl (.call rfl (.check rfl (Nat.not_le_of_gt endLt)
    (.check rfl span (.check rfl eight (.jump rfl (.call rfl
    (.jump rfl (.done rfl rfl)))))))))))))))))

theorem openedBranch {c} (r : Snapshot) {used ps ks}
    (fields : BranchFields c r.image used ps ks) : OpenBranch c r ps ks := by
  have h := fields.header.count
  have slice : 2 ≤ 4 ∧ 4 ≤ r.image.length := ⟨by decide, h.bound⟩
  have small : ¬2 ^ 64 ≤ ks.length + 1 :=
    Nat.not_le_of_gt (Nat.lt_of_le_of_lt h.fits (by decide))
  refine ⟨?_, .done rfl rfl,
    .call rfl (.check rfl small (.done rfl rfl)), ?_, ?_⟩
  · exact .jump rfl (.jump rfl (.call rfl (.check rfl slice
      (.check rfl (slice_length h.bound) (.jump rfl (.jump rfl
      (.done rfl (congrArg (branchArgs c r.page r.image)
        (count fields.header)))))))))
  · intro i hi
    exact separator c (fields.keys.field i hi) hi
  · intro i hi
    let ⟨p, found, pos⟩ := fields.child i hi
    exact ⟨p, found, link c r pos hi fields.header.length⟩

theorem accessors : Accessors :=
  ⟨fun _ _ _ fields => opened fields, fun _ r _ _ _ fields => openedBranch r fields,
    .done rfl rfl, .done rfl rfl, .jump rfl (.done rfl rfl)⟩

end Point
