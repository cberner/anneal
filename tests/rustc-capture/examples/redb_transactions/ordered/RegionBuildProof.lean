-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RegionBuildClient
import LayoutMathProof
import NativeWitness
import DeviceCallProof

namespace MVCC.RegionBuild
open FileGrowth LayoutOps DeviceCall LayoutMath GrowMath

variable {f : Format} {x : Layout} {n : Nat}

theorem rounded (f : Format) (n : Nat) : Passes (round f n) 5 :=
  ⟨rfl, rfl, rfl, True.intro, Nat.mul_mod_left _ _⟩

theorem calculated (ok : LayoutMath.Checked f x) (bound : n ≤ f.capacity) :
    Passes (RegionBuild.portion f n) 13 := by
  have div := Nat.mul_div_cancel n ok.input.positive
  have small : n * f.size / f.size < 4294967296 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq div) (Nat.le_trans bound ok.input.capacity))
      (by decide)
  refine ⟨rfl, ?_, rfl, ⟨⟨⟨⟨True.intro, ok.regionBytes.2⟩, Nat.mul_le_mul_right _ bound⟩,
    Nat.mul_mod_left _ _⟩, Nat.ne_of_gt ok.input.positive⟩, small⟩
  exact congrArg (fun j => Cell.row (part f j)) div

theorem bytes (ok : LayoutMath.Checked f x) (bound : n ≤ f.capacity) :
    Passes (space (part f n)) 5 := by
  have safe := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right f.size bound) ok.regionBytes.2
  have swap := Nat.mul_comm f.size n
  exact ⟨rfl, congrArg Cell.number swap, rfl, True.intro,
    Nat.lt_of_le_of_lt (Nat.le_of_eq swap) safe⟩

theorem checked (ok : LayoutMath.Checked f x) (bound : n ≤ f.capacity) :
    RegionBuild.Checked f n := by
  have limit : row f n < word := Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _) ok.input.stride
  have padding : f.header * f.size < word :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  have span : Passes (length (part f n)) 7 :=
    ⟨rfl, rfl, rfl, ⟨True.intro, padding⟩, limit⟩
  have getPages : Passes (pages (part f n)) 2 := ⟨rfl, rfl, rfl, True.intro⟩
  have getHeader : Passes (header (part f n)) 2 := ⟨rfl, rfl, rfl, True.intro⟩
  have getSize : Passes (size (part f n)) 2 := ⟨rfl, rfl, rfl, True.intro⟩
  have src := Links.law.allExtendMir
  exact ⟨DeviceCall.law _ _ _ src.link_round _ (rounded f n),
    DeviceCall.law _ _ _ src.link_portion _ (calculated ok bound),
    DeviceCall.law _ _ _ src.link_regionLen _ span,
    DeviceCall.law _ _ _ src.link_pages _ getPages,
    DeviceCall.law _ _ _ src.link_header _ getHeader,
    DeviceCall.law _ _ _ src.link_pageSize _ getSize,
    DeviceCall.law _ _ _ src.link_space _ (bytes ok bound)⟩

theorem law : Law := by
  intro f x ok
  have bounds := LayoutMath.checked ok
  have src := Links.law.allExtendMir
  have size : Passes (pageSize f) 4 := ⟨rfl, rfl, rfl, True.intro, ok.size⟩
  have stored : Passes (storedSize f) 2 := ⟨rfl, rfl, rfl, True.intro⟩
  have template : Passes (create f) 3 := ⟨rfl, rfl, rfl, True.intro, bounds.capacity⟩
  exact ⟨DeviceCall.law _ _ _ src.link_size _ size,
    DeviceCall.law _ _ _ src.link_headerSize _ stored,
    DeviceCall.law _ _ _ src.link_newRegion _ template,
    checked bounds (Nat.le_refl _), fun _ _ hi => checked bounds (Nat.le_of_lt hi)⟩

end MVCC.RegionBuild
