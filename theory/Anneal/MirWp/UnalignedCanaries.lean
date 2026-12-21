-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.CanariesV2
public import Anneal.MirWp.V2Memory.UnalignedTransfer

public section

namespace Anneal.MirWp.ArrayAccess

open Trusted.MirAst Trusted.MirSemantics

/-- Keep the minimal audit fixture independent of the transfer library.
Its example must still be exactly the baseline instance of this model. -/
theorem transfer_baseline (m : Mutability) (n : Nat) (w : IntWidth)
    (word : MirTy) (extra : List StatementKind) :
    transfer m n w word extra =
      Unaligned.transfer (if Mutability.beq m .mut then "store" else "load")
        .baseline m w n word extra :=
  rfl

/-- Place the marked byte just before the array or at its last address.
Both inputs validate as references, but only the first load succeeds. -/
theorem vector_load_boundary :
    let b := Unaligned.transfer "load" .avx2 .shared .i8 32
      (.simd (.int .i64 true) 4 5)
    let p := { (program .shared) with bodies := [b] }
    let source := fun (first last : Option Nat) =>
      { allocId := 1, alignLog2 := 0, mutability := .mut
        bytes := .init 31 first ::
          (List.replicate 31 (.init 0 none) ++ [.init 7 last]) : Allocation }
    let good : Query := ⟨[ptr], ⟨[source (some 1) none]⟩⟩
    let bad : Query := ⟨[ptr], ⟨[source none (some 1)]⟩⟩
    ValidEntryArgsV2 b good ∧ ValidEntryArgsV2 b bad ∧
      WellFormedV2 (entryProgForBody p 0) good ∧
      ¬ WellFormedV2 (entryProgForBody p 0) bad ∧
      ∀ safety, ¬ BodyVerifiedV2 p 0 b safety := by
  intro b p source good bad
  have hg : ValidEntryArgsV2 b good := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hb : ValidEntryArgsV2 b bad := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have domain : ∀ {q}, ValidEntryArgsV2 b q →
      (WellFormedV2 (entryProgForBody p 0) q ↔ Unaligned.noProvenance q 32) :=
    fun hv => Unaligned.load_wellFormed_iff
      (name := "load") (feature := .avx2) (w := .i8) (k := 32)
      (n := 4) (a := 5) rfl rfl rfl rfl rfl hv
  have reject : ¬ WellFormedV2 (entryProgForBody p 0) bad := by
    intro hw
    have badByte : true = false :=
      (domain hb).mp hw 1 1 (source none (some 1)) rfl rfl
    cases badByte
  refine ⟨hg, hb, (domain hg).mpr ?_, reject, ?_⟩
  · intro aid off alloc hPtr hFind
    injection hPtr with h _
    injection h with h
    injection h with ha ho _
    injection ha with ha
    subst aid
    subst off
    change some (source (some 1) none) = some alloc at hFind
    injection hFind with h
    subst alloc
    rfl
  · intro safety h
    exact reject (h.2.2 bad hb (by intro hUnsafe; cases hUnsafe))

/-- Full per-body verification also applies to the wider word-array store. -/
theorem vector_store_verified (specs : SpecsV2) :
    let b := Unaligned.transfer "store" .avx512f .mut .i64 8
      (.simd (.int .i64 true) 8 6)
    BodyVerifiedWithCallSafetyV2 { (program .mut) with bodies := [b] }
      0 b specs :=
  Unaligned.store_verified (name := "store") (feature := .avx512f)
    (w := .i64) (k := 8) (n := 8) (a := 6) specs rfl rfl rfl rfl rfl

end Anneal.MirWp.ArrayAccess

end
