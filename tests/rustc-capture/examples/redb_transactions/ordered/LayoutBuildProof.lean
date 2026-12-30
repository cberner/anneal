-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LayoutBuildClient
import RegionBuildProof

namespace MVCC.LayoutBuild
open FileGrowth GrowMath LayoutOps LayoutMath DeviceCall

variable {f : Format} {x : Layout}

private theorem exactBytes (f : Format) {n : Nat} (pos : 0 < f.size) :
    n * f.size / f.size = n := Nat.mul_div_cancel n pos

private theorem small (ok : Checked f x) (zero : x.full = 0) :
    Passes (query f x (current f x) .small) 26 := by
  have eq : current f x = portion f x := by
    have bytes := ok.bytes
    rw [zero, Nat.zero_mul, Nat.zero_add] at bytes
    exact bytes.symm
  have upper := ok.upper
  rw [zero, Nat.one_mul] at upper
  have tail : x.tail ≠ 0 := by
    have pos := ok.input.proper.1
    rw [Layout.slots, zero, Nat.zero_mul, Nat.zero_add] at pos
    exact Nat.ne_of_gt pos
  have n : current f x / f.size = x.tail := by
    rw [eq, portion]
    exact exactBytes f ok.input.positive
  refine ⟨rfl, ?_, ?_, True.intro, upper⟩
  · change Cell.built ⟨full f, 0, some (part f (current f x / f.size))⟩ = .built (build f x)
    rw [n, build, zero, ite_eq_right tail]
  · exact congrArg (fun size => [Event.calculate size f, Event.create (full f)]) eq

private def decisionsOk (f : Format) (x : Layout) :=
  ((((True ∧ region f ≤ current f x) ∧ region f ≠ 0) ∧
    quotient f x * region f < word) ∧ quotient f x * region f ≤ current f x) ∧
    0 < quotient f x

private theorem division (ok : Checked f x) (pos : 0 < x.full) :
    decisionsOk f x ∧ quotient f x < 4294967296 := by
  have le : x.full ≤ x.count := by
    unfold Layout.count
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ _
  unfold decisionsOk
  rw [ok.parts.1]
  exact ⟨⟨⟨⟨⟨⟨True.intro, Nat.le_trans (Nat.le_mul_of_pos_left _ pos) ok.lower⟩,
    Nat.ne_of_gt ok.regionBytes.1⟩, Nat.lt_of_le_of_lt ok.lower ok.usable⟩, ok.lower⟩, pos⟩,
    Nat.lt_of_le_of_lt (Nat.le_trans le ok.input.count) (by decide)⟩

private theorem exactFit (ok : Checked f x) (pos : 0 < x.full) (zero : x.tail = 0) :
    Passes (query f x (current f x) .exactFit) 26 := by
  obtain ⟨due, size⟩ := division ok pos
  have gone : remainder f x ≤ 0 := by
    rw [ok.parts.2, portion, zero, Nat.zero_mul]
    exact Nat.zero_le _
  refine ⟨rfl, ?_, rfl, ⟨due, gone⟩, size⟩
  change Cell.built ⟨full f, quotient f x, none⟩ = .built (build f x)
  rw [ok.parts.1, build, ite_eq_left zero]

private theorem trailing (ok : Checked f x) (pos : 0 < x.full) (nonzero : x.tail ≠ 0) :
    Passes (query f x (current f x) .partialFit) 26 := by
  obtain ⟨due, size⟩ := division ok pos
  have left : 0 < remainder f x := by
    rw [ok.parts.2]
    exact Nat.mul_pos (Nat.pos_of_ne_zero nonzero) ok.input.positive
  have n : remainder f x / f.size = x.tail := by
    rw [ok.parts.2, portion]
    exact exactBytes f ok.input.positive
  refine ⟨rfl, ?_, ?_, ⟨⟨due, left⟩, rfl⟩, size⟩
  · change Cell.built ⟨full f, quotient f x,
      some (part f (remainder f x / f.size))⟩ = .built (build f x)
    rw [ok.parts.1, n, build, ite_eq_right nonzero]
  · exact congrArg (fun n => [Event.calculate n f, Event.create (full f)]) ok.parts.2

theorem constructed (input : LayoutMath.Input f x) : Constructed f x (current f x) := by
  have ok := LayoutMath.checked input
  have parts := RegionBuild.law _ _ input
  refine ⟨DeviceCall.law _ _ _ Links.law.allExtendMir.link_calculate 26 ?_, parts,
    fun tail => parts.partialRow _ tail input.proper.2⟩
  unfold branch
  split
  · exact small ok (by assumption)
  rename_i full
  split
  · exact exactFit ok (Nat.pos_of_ne_zero full) (by assumption)
  · exact trailing ok (Nat.pos_of_ne_zero full) (by assumption)

theorem law : Law := by
  refine ⟨fun _ _ => constructed, ?_⟩
  intro f x k ok stride
  have result := constructed (LayoutMath.law.2 _ _ _ ok stride).2
  rw [current, (GrowMath.law _ _ _ ok.math).expanded.slots] at result
  exact result

end MVCC.LayoutBuild
