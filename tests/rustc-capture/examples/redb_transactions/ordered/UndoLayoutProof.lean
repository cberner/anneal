-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UndoLayoutClient
import LayoutReadProof

namespace MVCC.UndoLayout
open FileGrowth DeviceCall

variable {a : File} {q : UndoImage.Request} {M : Type}

theorem shorter (ok : Valid a) :
    a.saved.len a.format < a.current.len a.format ↔ a.grew := by
  have count {x y : Layout} (u : x.proper a.format) (v : y.proper a.format)
      (small : x.slots a.format ≤ y.slots a.format) : x.count ≤ y.count :=
    (columns u _).mpr (Nat.le_trans small ((columns v _).mp (Nat.le_refl _)))
  constructor
  · intro lt
    apply Nat.lt_of_not_ge
    intro no
    have lower := count ok.present.proper ok.saved.proper no
    have header := Nat.add_le_add_left (Nat.mul_le_mul_right a.format.header lower) 1
    exact Nat.not_le_of_lt lt (Nat.mul_le_mul_right _ (Nat.add_le_add header no))
  · intro grew
    have more := count ok.saved.proper ok.present.proper ok.order
    have header := Nat.add_le_add_left (Nat.mul_le_mul_right a.format.header more) 1
    exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_of_le_of_lt header grew)
      ok.present.positive

theorem sample (ok : Valid a) (io failed) :
    ∃ t : Option Sample, Entered a (a.query io failed) t := by
  cases io with
  | true => exact ⟨none, rfl⟩
  | false =>
    have old := (LayoutRead.law _ _ ok.saved).size
    have now := (LayoutRead.law _ _ ok.present).size
    obtain ⟨i, start⟩ := now.available
    obtain ⟨j, back⟩ := old.available
    have x := (DeviceCall.Client.outcome now start).1
    have y := (DeviceCall.Client.outcome old back).1
    by_cases h : a.saved.len a.format < a.current.len a.format
    · obtain ⟨k, again⟩ := old.available
      exact ⟨some ⟨i, j, some k⟩, rfl, start, back, x, y, h, again,
        (DeviceCall.Client.outcome old again).1⟩
    · exact ⟨some ⟨i, j, none⟩, rfl, start, back, x, y, h⟩

theorem measured {x : Layout} {n} {i : Read M} (ok : LayoutMath.Input a.format x)
    (call : Started (LayoutRead.length a.format x) i) (result : returnsAt i n) :
    n = x.len a.format :=
  LayoutOps.Cell.number.inj
    (result.symm.trans (DeviceCall.Client.outcome (LayoutRead.law _ _ ok).size call).1)

theorem law : Law := by
  intro a ok
  refine ⟨sample ok, ?_⟩
  intro M q t call
  cases t with
  | none =>
    have fault : q.io = true := call
    have skip : q.change = none := by simp [UndoImage.Request.change, fault]
    exact ⟨⟨fault, skip⟩, by simp [skip, File.resize, fault]⟩
  | some t =>
    obtain ⟨ready, first, second, x, y, size⟩ := call
    have now := measured (a := a) ok.present first x
    have saved := measured (a := a) ok.saved second y
    have cmp : q.original < q.current ↔ a.grew := by rw [now, saved, shorter ok]
    refine ⟨⟨ready, now, saved, ?_⟩, ?_⟩
    · cases eq : t.again <;> rw [eq] at size
      · exact fun grew => size (cmp.mpr grew)
      · exact ⟨cmp.mp size.1, saved ▸ size.2.2⟩
    · simp only [UndoImage.Request.change, File.resize, UndoRun.resize, cmp]

end MVCC.UndoLayout
