-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanSpec
import ScanProgram
import ScanRead
import ScanIterate
import WordOrder
import ProbeBranch

namespace Scan
open Spec

theorem subjects : Subjects :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl,
    ⟨Mir.words55, rfl, rfl, rfl, rfl, rfl⟩, ⟨Mir.words56, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨Mir.words50, rfl, rfl, rfl, rfl, rfl⟩, ⟨Mir.words43, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨Mir.words2, rfl, rfl, rfl, rfl, rfl⟩, ⟨Mir.words49, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨Mir.words8, rfl, rfl, rfl, rfl, rfl⟩, ⟨Mir.words7, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨Mir.words37, rfl, rfl, rfl, rfl, rfl⟩, ⟨Mir.words0, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨Mir.slices55, rfl, rfl, rfl, rfl, rfl⟩, ⟨Mir.slices56, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨Mir.slices50, rfl, rfl, rfl, rfl, rfl⟩, ⟨Mir.slices43, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨Mir.slices2, rfl, rfl, rfl, rfl, rfl⟩, ⟨Mir.slices49, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨Mir.slices8, rfl, rfl, rfl, rfl, rfl⟩, ⟨Mir.slices7, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨Mir.slices37, rfl, rfl, rfl, rfl, rfl⟩, ⟨Mir.slices0, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem client {c : Config} {cmp : Compare} {q : Queries}
    (ord : KeyOrder c cmp) (width : c.keyWidth = c.valueWidth)
    (route : Routing c cmp q) : Client c cmp q :=
  fun store allow => laws (w := ⟨c, store, cmp, q, allow⟩) ord route width

theorem pointRouting (fixed : Bool) {c : Config} {cmp : Compare}
    (ord : KeyOrder c cmp) :
    Routing c cmp (probes fixed c cmp) := by
  let ⟨leaf, branch⟩ := Point.routing fixed ord
  constructor
  · intro page xs fields sorted k
    let ⟨i, hit, proof, _⟩ := leaf page xs fields sorted k
    exact ⟨i, hit, proof.1, proof.2.1, proof⟩
  · intro p page vs ks used fields part ne k
    let ⟨i, hit, v, slot, proof, _⟩ := branch p page vs ks used fields part ne k
    exact ⟨i, hit, v, slot, proof.1, proof.2.1, proof⟩

theorem family (fixed : Bool) {c : Config} {cmp : Compare}
    (ord : KeyOrder c cmp) (width : c.keyWidth = c.valueWidth) : Family fixed c cmp :=
  ⟨ord, pointRouting fixed ord, client ord width (pointRouting fixed ord),
    routing ord, client ord width (routing ord), fun _ => client ord width⟩

private theorem scanSeq :
    Dispatch.Embedded scanSlots [] GetSeq.program RangeSeq.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem scanMir :
    Dispatch.Embedded scanSlots [] GetMir.program RangeMir.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem claim : Claim :=
  ⟨⟨⟨subjects, Read.linked⟩, Read.law⟩, ⟨NativeView.both, ⟨scanSeq, scanMir⟩⟩,
    fun fixed _ _ types order => family fixed order (types.1.trans types.2.symm),
    fun c => family true (WordOrder.total { c with valueWidth := some 8 }) rfl,
    fun c => family false (ByteKeys.total { c with keyWidth := none, valueWidth := none }) rfl⟩

end Scan
