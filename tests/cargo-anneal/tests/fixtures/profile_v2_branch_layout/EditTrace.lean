-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditTraceSpec
import EditUpdate
import LeafEditProofs
import TailProofs
import InsertCursors

namespace EditTrace
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open Spec PageInput LeafEdit EditExec

-- Extract the intermediate page directly. The general equivalence
-- Option.bind_eq_some_iff also depends on quotient soundness.
private theorem bind_some {x : Option Bytes} {f : LeafEdit.Step} {out : Bytes}
    (done : x.bind f = some out) :
    ∃ mid, x = some mid ∧ f mid = some out := by
  cases x with
  | none => nomatch done
  | some mid => exact ⟨mid, rfl, done⟩

private theorem guard_some {p : Prop} [h : Decidable p]
    {x : Option Bytes} {out : Bytes}
    (done : (if p then x else none) = some out) :
    p ∧ x = some out := by
  cases h with
  | isTrue hp => exact ⟨hp, done⟩
  | isFalse _ => nomatch done

-- The model advances a cursor only for a stored table. The MIR update
-- skips the access for a fixed width, so its slot address has no effect.
private theorem update_pos (w : Option Nat) (base i : Nat) (d : Int)
    (page : Bytes) :
    updateEnd w (base + offsetBytes i w.isSome) d page =
      updateEnd w (base + 4 * i) d page := by
  cases w <;> rfl

private theorem key_step {c : Config} (keys : Bool) {page mid : Bytes}
    {i : Nat} {dk : Int} (hk : fits c.keyWidth) (hv : fits c.valueWidth)
    (small : page.length < 2 ^ 63) (idx : i < 2 ^ 64) (signed : Signed dk)
    (done : let kw := if keys then c.keyWidth else some 0
      updateEnd kw (4 + offsetBytes i kw.isSome) dk page = some mid) :
    mid.length = page.length ∧ count mid = count page ∧
      (if keys then Update true c.keyWidth c.valueWidth i dk page mid
       else page = mid) := by
  dsimp only at done
  rw [update_pos] at done
  cases keys with
  | false =>
    have eq : page = mid := Option.some.inj done
    subst mid
    exact ⟨rfl, rfl, rfl⟩
  | true =>
    exact EditUpdate.key _ _ page i dk mid hk hv small idx signed done

-- Every update preserves the header count. The next value call can
-- therefore locate its table using the page returned by the key call.
private theorem shift_calls {c : Config} (keys : Bool) {page out : Bytes}
    {i n : Nat} {dk dv : Int} (hk : fits c.keyWidth) (hv : fits c.valueWidth)
    (small : page.length < 2 ^ 63) (sk : Signed dk) (sv : Signed dv)
    (range : i + n ≤ count page) (limit : count page < 65536)
    (done : let kw := if keys then c.keyWidth else some 0
      shift kw c.valueWidth dk dv n (4 + offsetBytes i kw.isSome)
        (valueTable c (count page) + offsetBytes i c.valueWidth.isSome)
        page = some out) :
    out.length = page.length ∧ count out = count page ∧
      Calls keys c dk dv i n page out := by
  dsimp only at done
  induction n generalizing page i with
  | zero =>
    have eq : page = out := Option.some.inj done
    subst out
    exact ⟨rfl, rfl, .done _ _⟩
  | succ n ih =>
    rw [shift] at done
    let ⟨dst, row, tail⟩ := bind_some done
    let ⟨mid, key, value⟩ := bind_some row
    have next : i + 1 + n ≤ count page := by
      rw [Nat.add_right_comm, Nat.add_assoc]
      exact range
    have live : i < count page := Nat.le_trans (Nat.le_add_right _ _) next
    have idx : i < 2 ^ 64 := Nat.lt_trans live (Nat.lt_trans limit (by decide))
    let ⟨keyLen, keyCount, keyCall⟩ :=
      key_step (c := c) keys hk hv small idx sk key
    rw [update_pos, ← keyCount] at value
    let ⟨valueLen, valueCount, valueCall⟩ := EditUpdate.value _ _ mid i dv dst
      hk hv (by rw [keyLen]; exact small) idx sv value
    have len := valueLen.trans keyLen
    have num := valueCount.trans keyCount
    let ⟨lastLen, lastNum, rest⟩ := ih (page := dst) (i := i + 1)
      (by rw [len]; exact small) (by rw [num]; exact next)
      (by rw [num]; exact limit) (by
        rw [num, offset_add, offset_add, ← Nat.add_assoc, ← Nat.add_assoc]
        exact tail)
    exact ⟨lastLen.trans len, lastNum.trans num, .step keyCall valueCall rest⟩

theorem replacement {c : Config} {s : Store} {p : Page}
    {page v out : Bytes} {l r : List Entry} {k old : Bytes}
    (h : leaf c s p (l ++ (k, old) :: r)) (hp : s p = some page)
    (small : page.length < 2 ^ 63) (hk : fits c.keyWidth) (hv : fits c.valueWidth)
    (capacity : total c page + v.length ≤ page.length +
      (valueAt c page (l.length + 1) - valueAt c page l.length))
    (done : LeafEdit.replace c l.length v page = some out) :
    ∃ bs, Encoded c.keyWidth c.valueWidth page bs ∧
      Started 0 replaceName (EditInput.replace page bs l.length v) ∧
      Replacement c l.length v page out := by
  let ⟨bs, stored⟩ := EditRecord.pack _ _ _ hk hv small
  unfold LeafEdit.replace at done
  dsimp only at done
  let ⟨⟨hi, _, nonneg⟩, run⟩ := guard_some done
  let ⟨mid, shifted, moved⟩ := bind_some run
  have limit : count page < 65536 := by
    rw [(positions h hp).1]
    exact h.2.1
  have range := Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_of_lt hi))
  let ⟨_, _, _, stop, cap⟩ := cuts_le h hp (Nat.le_succ _) hi
  have widthBound := Nat.sub_le (valueAt c page (l.length + 1))
    (valueAt c page l.length)
  let ⟨_, len, _, lower, upper, _⟩ := delta_in_page widthBound stop cap capacity
  have fit := Nat.lt_trans hi (Nat.lt_trans limit (by decide : 65536 < 2 ^ 64))
  have size : Int.ofNat page.length < (2 ^ 63 : Int) :=
    (Int.ofNat_lt (m := 2 ^ 63)).mpr small
  let start := valueAt c page (l.length + 1)
  let oldLen := start - valueAt c page l.length
  let plan := EditTail.Plan.mk l.length (count page) start (total c page) oldLen v
  have signed : Signed (EditTail.diff plan) :=
    ⟨Int.le_trans (Int.neg_le_neg (Int.le_of_lt size)) lower,
      Int.lt_of_le_of_lt upper size⟩
  let ⟨bytes, _, calls⟩ := shift_calls (c := c) false hk hv small (dk := 0)
    ⟨by decide, by decide⟩ signed range limit shifted
  have storedMid := EditRecord.sameLength stored bytes
  refine ⟨bs, stored.encoded, EditStart.replace stored _ fit v
    (Nat.lt_of_le_of_lt len small), mid, calls, moved, bs, storedMid.encoded, ?_⟩
  unfold move at moved
  let ⟨⟨ord, last, width, dest⟩, hout⟩ := guard_some moved
  let pos := (Int.ofNat start + EditTail.diff plan).toNat
  have eq : Int.ofNat start + EditTail.diff plan = Int.ofNat pos := by
    unfold pos
    change Int.ofNat start + delta oldLen v.length =
      Int.ofNat (Int.ofNat start + delta oldLen v.length).toNat
    exact (Int.toNat_of_nonneg nonneg).symm
  rw [← Option.some.inj hout]
  exact EditTail.prove (a := plan) storedMid fit ⟨ord, last, width, dest⟩ signed eq

theorem replace : EditExec.ReplaceLaw := by
  intro c s p page l r k old v h hp small hk hv width room
  have space := (space_law.1 c s p page l r k old v h hp).mp room
  let ⟨out, done, edited⟩ := replace_law c s p page l r k old v
    ⟨h, hp, width, space⟩
  have hi : l.length < count page := by
    rw [(positions h hp).1, List.length_append, List.length_cons]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  let ⟨_, stop, cap, _⟩ := replace_bounds h hp hi room
  have widthBound := Nat.sub_le (valueAt c page (l.length + 1))
    (valueAt c page l.length)
  have capacity := (replace_guard cap (Nat.le_trans widthBound stop)).mp room
  let ⟨bs, encoded, started, actual⟩ :=
    replacement h hp small hk hv capacity.1 done
  exact ⟨bs, out, encoded, started, done, actual, edited⟩

theorem insert : EditExec.InsertLaw := by
  intro c s p page l r k v h hp small hk hv gap keyWidth valueWidth room
  have space := (space_law.2 c s p page l r k v h hp).mp room
  let ⟨out, done, edited⟩ := insert_law c s p page l r k v
    ⟨h, hp, gap, keyWidth, valueWidth, space.1⟩
  let ⟨bs, stored⟩ := EditRecord.pack _ _ _ hk hv small
  refine ⟨bs, out, stored.encoded, ?_, done, ?_, edited⟩
  · have index : l.length < 2 ^ 64 := by
      have size := h.2.1
      rw [List.length_append] at size
      exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) size)
        (by decide)
    have growth := (insert_end room (Nat.zero_le _)
      (Nat.le_refl (extra c + k.length + v.length))).1
    have bound : extra c + k.length + v.length < 2 ^ 63 :=
      Nat.lt_trans growth (by decide)
    exact EditStart.insert stored l.length index k v
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_add_right _ _)) bound)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound)
  unfold LeafEdit.insert at done
  dsimp only at done
  let ⟨⟨hi, limit, header⟩, run⟩ := guard_some done
  rw [Option.bind_map] at run
  let ⟨mid, both, moved⟩ := bind_some run
  let ⟨first, firstShift, secondShift⟩ := bind_some both
  have signed {d : Nat} (amount : d ≤ extra c + k.length + v.length) :
      Signed (Int.ofNat d) := by
    have bound := (insert_end room (Nat.zero_le _) amount).1
    exact ⟨Int.le_trans (by decide : -(2 ^ 63 : Int) ≤ 0)
      (Int.natCast_nonneg d),
      (Int.ofNat_lt (m := 2 ^ 63)).mpr (Nat.lt_trans bound (by decide))⟩
  have keyGrowth := Nat.le_add_right (extra c + k.length) v.length
  have slots := signed (Nat.le_trans (Nat.le_add_right _ _) keyGrowth)
  have key := signed keyGrowth
  have countFits := Nat.lt_of_succ_lt limit
  have zero (w : Option Nat) : offsetBytes 0 w.isSome = 0 := by
    cases w <;> rfl
  let ⟨firstLen, firstCount, left⟩ := shift_calls (c := c) true (out := first)
    (i := 0) (n := l.length) hk hv small slots key
    (by rw [Nat.zero_add]; exact hi) countFits (by
      dsimp only
      rw [zero, zero]
      exact firstShift)
  let ⟨midLen, _, right⟩ := shift_calls (c := c) true (page := first) (out := mid)
    (i := l.length) (n := count page - l.length) hk hv
    (by rw [firstLen]; exact small) key (signed (Nat.le_refl _))
    (by rw [firstCount]; exact Nat.le_of_eq (Nat.add_sub_of_le hi))
    (by rw [firstCount]; exact countFits)
    (by rw [firstCount]; exact secondShift)
  have size := midLen.trans firstLen
  have storedMid := EditRecord.sameLength stored size
  exact ⟨first, mid, left, right, moved, bs, storedMid.encoded,
    InsertTail.actual h hp hi limit (by rw [size]; exact header)
      storedMid moved⟩

end EditTrace
