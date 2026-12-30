-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LayoutReadClient
import RegionBuildProof

namespace MVCC.LayoutRead
open FileGrowth LayoutMath LayoutOps DeviceCall

variable {f : Format} {x : Layout}

theorem countPass (ok : LayoutMath.Checked f x) : Passes (count f x) 6 := by
  have small : x.count < 4294967296 := Nat.lt_of_le_of_lt ok.input.count (by decide)
  unfold count present Layout.count
  unfold Layout.count at small
  by_cases h : x.tail = 0
  · rw [decide_eq_false (fun neg => neg h), ite_eq_left h]
    exact ⟨rfl, rfl, rfl, True.intro, h⟩
  · rw [decide_eq_true h, ite_eq_right h]
    rw [ite_eq_right h] at small
    exact ⟨rfl, rfl, rfl, ⟨True.intro, Nat.pos_of_ne_zero h⟩, small⟩

theorem selected (ok : LayoutMath.Checked f x) : Passes (region f x) 9 := by
  unfold region present width
  by_cases h : x.tail = 0
  · rw [decide_eq_false (fun neg => neg h), ite_eq_left h]
    exact ⟨rfl, rfl, rfl, ⟨True.intro, ok.last⟩, Nat.ne_of_lt (ok.position.1 h)⟩
  · rw [decide_eq_true h, ite_eq_right h]
    have pos := Nat.pos_of_ne_zero h
    exact ⟨rfl, rfl, rfl, ⟨⟨True.intro, ok.last⟩, ok.position.2 pos⟩, pos⟩

theorem usable (ok : LayoutMath.Checked f x) : Passes (bytes f x) 9 := by
  have limit := Nat.lt_of_le_of_lt ok.lower ok.usable
  exact ⟨rfl, congrArg Cell.number ok.bytes, rfl, ⟨True.intro, limit⟩,
    Nat.lt_of_le_of_lt (Nat.le_of_eq ok.bytes) ok.usable⟩

theorem address (ok : LayoutMath.Checked f x) : Passes (offset f x) 11 := by
  have size : base f (index x) < GrowMath.word := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq ok.length)) ok.input.file
  exact ⟨rfl, rfl, rfl,
    ⟨⟨True.intro, ok.last⟩, Nat.lt_of_le_of_lt (Nat.le_add_left _ _) size⟩, size⟩

theorem total (ok : LayoutMath.Checked f x) : Passes (length f x) 8 :=
  ⟨rfl, congrArg Cell.number ok.length, rfl, ⟨True.intro, ok.regions⟩,
    Nat.lt_of_le_of_lt (Nat.le_of_eq ok.length) ok.input.file⟩

theorem law : Law := by
  intro f x input
  have ok := LayoutMath.checked input
  have a : Passes (template f x) 2 := ⟨rfl, rfl, rfl, True.intro⟩
  have b : Passes (number f x) 2 := ⟨rfl, rfl, rfl, True.intro⟩
  have c : Passes (tail f x) 3 := ⟨rfl, rfl, rfl, True.intro⟩
  have src := Links.law.allExtendMir
  exact ⟨⟨DeviceCall.law _ _ _ src.link_full _ a,
       DeviceCall.law _ _ _ src.link_count _ b,
       DeviceCall.law _ _ _ src.link_trailing _ c⟩,
    DeviceCall.law _ _ _ Links.law.allTrimMir.link_count _ (countPass ok),
    DeviceCall.law _ _ _ src.link_bytes _ (usable ok),
    DeviceCall.law _ _ _ src.link_base _ (address ok),
    DeviceCall.law _ _ _ src.link_region _ (selected ok),
    DeviceCall.law _ _ _ src.link_len _ (total ok),
    (RegionBuild.law _ _ input).full, RegionBuild.checked ok ok.extent.2⟩

end MVCC.LayoutRead
