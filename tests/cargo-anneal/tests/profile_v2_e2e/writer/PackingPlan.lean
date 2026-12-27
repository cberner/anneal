-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirSemantics.Boundary

-- Instantiate the real packing loop at Range<usize>, a stream of
-- increasing payload lengths. Decode exactly the initialized prefix of
-- the returned vector using its pointer, capacity and length.
namespace PackingPlan
open Trusted.MirAst Trusted.MirSemantics

private def elem : MirTy := .range (.int .isize false)

noncomputable def ranges (p : PtrVal) (cap len : UInt64)
    (cm : CallerMemory) : Option (List Val) :=
  match vecValidInMem (entryMemoryWithCaller cm) true ⟨elem, p, cap, len⟩ with
  | .error _ => none
  | .ok () =>
    if len.toNat = 0 then some []
    else match p.allocId with
      | none => none
      | some id =>
        match findAllocation id cm.allocations with
        | none => none
        | some a =>
          match decodeElemsV2 elem a.bytes 16 p.offsetBytes.toNat len.toNat with
          | .error _ => none
          | .ok items => some items

noncomputable def query (lo hi : UInt64) (k v : Option Nat)
    (page : Nat) : Query :=
  let width := fun w : Option Nat => Val.optionVal (w.map usizeScalarVal)
  ⟨[.range lo hi, width k, width v, usizeScalarVal page], ⟨[]⟩⟩

end PackingPlan
