-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorZip

namespace Separator.Method

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {m : Method} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

open Anneal.Redb.KeyOrder (common)
open Anneal.Redb.BinarySearch (usize)

theorem common_le (xs ys : List UInt8) : common xs ys ≤ xs.length := by
  induction xs generalizing ys with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    cases ys with
    | nil => exact Nat.zero_le _
    | cons y ys =>
      rw [common]
      cases byteCmp x y
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih ys)
      · exact Nat.zero_le _

theorem bound {a : Key} (h : a.At s l xs) : a.len.toNat < isizeMaxBytes :=
  (sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem h.plain.valid)).2.1

theorem fits {i : Nat} (h : i < isizeMaxBytes) : Fits i :=
  Nat.lt_trans h (by decide)

theorem asWord {i : Nat} (h : Fits i) : usizeScalarVal i = usize i := by
  unfold usizeScalarVal
  rw [truncateBits_of_toNat_lt h.encoded]

theorem Ready.small (h : m.Ready s xs ys) : common xs ys < isizeMaxBytes :=
  Nat.lt_of_le_of_lt (common_le xs ys) (h.left.plain.size ▸ bound h.left)

abbrev parked (m : Method) (l r : TbTagVal) : Cursor :=
  ⟨m.k, m.setup [unset, unset, unset], m.tags 3 [], m.a, m.b, l, r⟩

abbrev counted (m : Method) (s : StateTb) (n : Nat) :=
  m.k.atPc s 3 10 0 (m.setup [unset, live (usize n), unset]) (m.tags 3 [])

private theorem finish (m : Method) (l r : TbTagVal) (s : StateTb)
    {i : Nat} (ok : Fits i) :
    (m.parked l r).site.finish s i = .step (m.counted s i) := by
  let c := m.parked l r
  have wr : writePlaceTb ByteMir.body_3.locals c.ls c.ts s (localPlace 12) uint
      (usize i) .none = .ok (m.setup [unset, live (usize i), unset], m.tags 3 [], s) :=
    write_at ok.valid rfl rfl rfl rfl
  unfold Anneal.Redb.KeyOrder.Prefix.Site.finish finishCallbackTb
  rw [asWord ok]
  erw [wr]
  rfl

private theorem beginCount {first : StateTb}
    (go : (m.parked l r).site.advance none (m.countAt s l r 2 dead dead) 0 true =
      .step first) :
    evalStepTbWith prog {} 0 (m.countAt s l r 2 dead dead) = .step first := by
  change continuing ((m.parked l r).site.advance none (m.countAt s l r 2 dead dead) 0 true) = _
  rw [go]
  rfl

theorem count (h : m.Ready s xs ys) :
    ∃ z, Steps prog (m.start s) (m.counted z (common xs ys)) ∧ Progress s z := by
  let ⟨t, lt, start, before, a⟩ := iterator h
  let ⟨u, rt, zip, after, b⟩ := zipStep (h.keep before) a
  have packed := package (a.keep after.toPreserve) b
  let q := m.countAt u lt rt 2 dead dead
  have view : Stable u q := overlay _ _
  let c := m.parked lt rt
  have prior := (before.trans after).trans view
  have ready := h.keep prior
  have src : Cursor.Source c q xs ys :=
    ⟨a.keep (after.trans view).toPreserve, b.keep view.toPreserve, ready.safe, ready.below⟩
  let post := fun last => ∃ z, last = m.counted z (common xs ys) ∧ Progress q z
  have done : ∀ z, Progress q z →
      ∃ last, c.site.finish z (0 + common xs ys) = .step last ∧ post last := by
    intro z hz
    rw [Nat.zero_add]
    exact ⟨_, finish m lt rt z (fits h.small), z, rfl, hz⟩
  let ⟨first, last, go, run, z, eq, clean⟩ :=
    Anneal.Redb.KeyOrder.Prefix.run (i := 0) (s := q) (xs := xs) (ys := ys)
      src.calls ((Nat.zero_add _).trans h.left.plain.size.symm)
      ((Nat.zero_add _).trans h.right.plain.size.symm) ⟨.refl _, rfl, rfl⟩ none post done
  subst last
  exact ⟨z, ((start.thenDo zip).thenDo packed).thenDo (Steps.move (beginCount go) run),
    (Progress.stable prior).trans clean⟩

end Separator.Method
