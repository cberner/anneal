-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Pointee
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Cell
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Load

public section

/-!
# Stores through `&mut` references (`Anneal.AutoV2.Write`)

A valid `&mut` to an integer may overwrite it. The store changes only
positions that the frame may write, so the snapshot relation, and with it
every other reference that the frame holds, survives.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

theorem getElem?_append_lt {α : Type} : ∀ (xs ys : List α) (i : Nat),
    i < xs.length → Trusted.MirSemantics.getElem? (xs ++ ys) i =
      Trusted.MirSemantics.getElem? xs i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, h =>
    getElem?_append_lt xs ys i (Nat.lt_of_succ_lt_succ h)

theorem getElem?_append_add {α : Type} : ∀ (xs ys : List α) (i : Nat),
    Trusted.MirSemantics.getElem? (xs ++ ys) (xs.length + i) =
      Trusted.MirSemantics.getElem? ys i
  | [], ys, i => by rw [show ([] : List α).length + i = i from Nat.zero_add i]
                    rfl
  | x :: xs, ys, i => by
    rw [show (x :: xs).length + i = (xs.length + i) + 1 from
      Nat.succ_add _ _]
    exact getElem?_append_add xs ys i

theorem append_length {α : Type} : ∀ xs ys : List α,
    (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add _).symm
  | _ :: xs, ys => by
    rw [show (_ :: xs).length + ys.length = (xs.length + ys.length) + 1 from
      Nat.succ_add _ _, ← append_length xs ys]
    rfl

/-- Storing initialized bytes at positions in `w` is an evolution. -/
theorem splice_evolves {w : Nat → Prop} {a : Allocation} {off : Nat}
    {bs : List AllocByte} (hIn : off + bs.length ≤ a.bytes.length)
    (hInit : ∀ i, i < bs.length → InitAt bs i)
    (hw : ∀ i, i < bs.length → w (off + i)) :
    AllocEvolves w a (splice a off bs) := by
  have hOff : off ≤ a.bytes.length :=
    Nat.le_trans (Nat.le_add_right _ _) hIn
  have hTake : (a.bytes.take off).length = off :=
    length_take_of_le a.bytes off hOff
  have hTB : (a.bytes.take off ++ bs).length = off + bs.length := by
    rw [append_length, hTake]
  have hBytes : (splice a off bs).bytes =
      a.bytes.take off ++ bs ++ a.bytes.drop (off + bs.length) := rfl
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun i => ?_⟩
  · rw [hBytes, append_length, hTB, length_drop]
    exact Nat.add_sub_of_le hIn
  · rw [hBytes]
    induction Nat.lt_or_ge i (off + bs.length) with
    | inl h1 =>
      rw [getElem?_append_lt _ _ i (by rw [hTB]; exact h1)]
      induction Nat.lt_or_ge i off with
      | inl h2 =>
        rw [getElem?_append_lt _ _ i (by rw [hTake]; exact h2),
          getElem?_take a.bytes off i h2]
        exact .inl rfl
      | inr h2 =>
        have hE : i = off + (i - off) := (Nat.add_sub_of_le h2).symm
        have hLt : i - off < bs.length := by
          rw [hE] at h1
          exact Nat.lt_of_not_le fun hle =>
            absurd h1 (Nat.not_lt_of_le (Nat.add_le_add_left hle off))
        refine .inr ⟨?_, ?_⟩
        · rw [hE]
          exact hw _ hLt
        · refine (hInit _ hLt).congr ?_
          rw [getElem?_append_lt _ _ i (by rw [hTB]; exact h1)]
          have hE' : i = (a.bytes.take off).length + (i - off) := by
            rw [hTake]; exact hE
          rw [hE', getElem?_append_add, hTake, Nat.add_sub_cancel_left]
    | inr h1 =>
      have hE : i = off + bs.length + (i - (off + bs.length)) :=
        (Nat.add_sub_of_le h1).symm
      have hE' : i = (a.bytes.take off ++ bs).length +
          (i - (off + bs.length)) := by
        rw [hTB]; exact hE
      rw [hE', getElem?_append_add, getElem?_drop, hTB]
      exact .inl rfl

/-- The bytes of an integer are initialized. -/
theorem int_bytes_init (m : MemoryState) {w : IntWidth} {s : Bool} {v : Val}
    {bs : List AllocByte} (hLen : bs.length = (intLayout w).size)
    (h : decodeValV2 profileV2TargetEndian (.int w s) bs = .ok (some v)) :
    ∀ i, i < bs.length → InitAt bs i := by
  have hAll : (bs.drop 0).take (intLayout w).size = bs := by
    rw [← hLen]
    exact take_length bs
  have h1 := (decode_leaves m false bs (.int w s) 0
    [(0, .ints (intLayout w).size (intLayout w).alignLog2)] (intLayout w) v
    rfl rfl (by rw [Nat.zero_add, hLen]; exact Nat.le_refl _)
    (by rw [hAll]; exact h)).1 _ (.head _)
  intro i hi
  have h2 := h1.2 i (by rw [← hLen]; exact hi)
  rw [Nat.zero_add] at h2
  exact h2

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- A frame survives an update of the snapshot at positions that it may
write. -/
theorem FrameOk.write (h : FrameOk W B tys st ls m) {aid : AllocId}
    {a a' : Allocation} {m' : MemoryState} (ha : look m aid = some a)
    (hB : ∃ b, look B aid = some b) (hu : MemUpd m aid a' m')
    (hEv : AllocEvolves (W aid) a a') : FrameOk W B tys st ls m' := by
  refine ⟨⟨?_, Nat.le_trans h.ext.size hu.size⟩, ?_, h.wdom, ?_, h.len,
    h.fresh, h.apart⟩
  · intro i b hb
    exact match h.ext.keep i b hb with
    | ⟨c, hc, hbc⟩ => by
      cases Nat.decEq i aid with
      | isTrue he =>
        subst he
        rw [ha] at hc
        injection hc with hc
        subst hc
        exact ⟨a', hu.same, hbc.trans hEv⟩
      | isFalse hne => exact ⟨c, (hu.other i hne).trans hc, hbc⟩
  · refine h.wf.upd hu ?_
    rw [hEv.len]
    exact (h.wf aid a ha).2
  · intro k ty hty
    exact match h.slots k ty hty with
    | ⟨s, sl, hs, hl, hOk⟩ => by
      exact ⟨s, sl, hs, hl, hOk.keep fun aid' al hsl hal =>
        (hu.other aid' (fun he => by
          subst he
          subst hsl
          exact match hB with
          | ⟨b, hb⟩ => by
            rw [h.fresh k aid' 0 hl] at hb
            injection hb)).trans hal⟩

/-- The bytes behind a valid reference to an integer. -/
theorem PointsTo.int_bytes {mu : Bool} {w : IntWidth} {s : Bool} {aid : AllocId}
    {off : Nat} (h : PointsTo m W mu (.int w s) aid off) :
    ∃ bs, readBytes m ⟨aid, off⟩ (intLayout w).size (intLayout w).alignLog2 =
        .ok bs ∧ bs.length = (intLayout w).size ∧
      ∀ i, i < bs.length → InitAt bs i := by
  exact match h with
  | ⟨a, lay, lv, _, hpl, ha, hl, _, hal, hbd, hLeaf, _, _⟩ => by
    rw [pointeeLeaves_int] at hpl
    injection hpl with hpl
    injection hpl with h1 h2
    subst h1
    subst h2
    have hLen : ((a.bytes.drop off).take (intLayout w).size).length =
        (intLayout w).size := by
      refine length_take_of_le _ _ ?_
      rw [length_drop]
      exact le_sub_of_add_le hbd
    refine ⟨_, readBytes_ok ha hl hal hbd, hLen, fun i hi => ?_⟩
    rw [hLen] at hi
    have hI := (hLeaf _ (.head _)).2 i hi
    rw [Nat.zero_add] at hI
    exact hI.congr (getElem?_take _ _ i hi)

/-- Writing initialized bytes through a valid `&mut` to an integer. -/
theorem FrameOk.write_bytes (h : FrameOk W B tys st ls m) {w : IntWidth}
    {s : Bool} {aid : AllocId} {off : Nat} {bs : List AllocByte}
    (hp : PointsTo B W true (.int w s) aid off)
    (hLen : bs.length = (intLayout w).size)
    (hInit : ∀ i, i < bs.length → InitAt bs i) :
    ∃ m', writeBytes m ⟨aid, off⟩ (intLayout w).alignLog2 bs = .ok m' ∧
      FrameOk W B tys st ls m' := by
  exact match hp, (hp.ext h.ext).alloc with
  | ⟨b, _, _, _, hpl, hb, _, _, _, _, _, _, hAcc⟩,
    ⟨a, lay, hLay, hPos, ha, hl, hm, hal, hbd⟩ => by
    injection hLay with hLay
    subst hLay
    exact match writeBytes_ok (bs := bs) h.wf ha hl (hm rfl) hal
        (by rw [hLen]; exact hbd) with
    | ⟨m', hWrite, hOr⟩ => by
      refine ⟨m', hWrite, ?_⟩
      induction hOr with
      | inl hz =>
        rw [hLen] at hz
        rw [hz.1] at hPos
        exact absurd hPos (Nat.lt_irrefl 0)
      | inr hu =>
        refine h.write ha ⟨b, hb⟩ hu (splice_evolves
          (by rw [hLen]; exact hbd) hInit fun i hi => ?_)
        rw [pointeeLeaves_int] at hpl
        injection hpl with hpl
        injection hpl with _ hpl
        subst hpl
        have h1 := hAcc _ (.head _) rfl i (by rw [← hLen]; exact hi)
        rw [Nat.add_zero] at h1
        exact h1

/-- Storing an integer through a valid `&mut`. -/
theorem FrameOk.store_int (h : FrameOk W B tys st ls m) {w : IntWidth}
    {s : Bool} {aid : AllocId} {off : Nat} {v : Val}
    (hp : PointsTo B W true (.int w s) aid off)
    (hc : checkValV2 v (.int w s) = true) :
    ∃ m', storeIndirectV2 m (.int w s) ⟨aid, off⟩ v = .ok m' ∧
      FrameOk W B tys st ls m' := by
  exact match codec_int hc with
  | ⟨lay, bs, hLay, hE, hLen, hD⟩ => by
    injection hLay with hLay
    subst hLay
    exact match h.write_bytes hp hLen (int_bytes_init m hLen hD) with
    | ⟨m', hWrite, hF⟩ => by
      refine ⟨m', ?_, hF⟩
      unfold storeIndirectV2
      change (match encodeValV2 profileV2TargetEndian (.int w s) v with
        | .error k => Except.error k
        | .ok bytes =>
          writeBytes m ⟨aid, off⟩ (intLayout w).alignLog2 bytes) = _
      rw [hE]
      exact hWrite

end

end Anneal.AutoV2
