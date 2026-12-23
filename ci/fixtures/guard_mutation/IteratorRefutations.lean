-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.CoreContracts

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

-- The machine on which these guards are checked.
attribute [instance] littleEndian
attribute [instance] lp64Layout

theorem refute_range_iterator_guards :
    let m := MemoryState.empty
    let u : MirTy := .int .isize false
    let r := MirTy.range u
    let a := iteratorUsize 1
    let b := iteratorUsize 2
    let inc := MirTy.struct_ ⟨1, 24, 3, [0, 8, 16]⟩ [u, u, .bool]
    execCoreContractOpOutcome m .rangeInclusiveNew [(u, a), (u, b)] inc =
      .ok (.tuple [a, b, .bool false]) m ∧
    execCoreContractOpOutcome m .rangeRev [(r, .range 1 2)]
      (.struct_ ⟨2, 24, 3, [0]⟩ [inc]) = .fault .unsupported ∧
    execCoreContractOpOutcome m .rangeIntoIter [(r, .range 1 2)] inc = .fault .unsupported ∧
    execCoreContractOpOutcome m .rangeNext [(.ref .shared r, .ptr ⟨some 1, 0, .isize⟩)]
      (.option u) = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem refute_slice_iterator_guards :
    let m := MemoryState.empty
    let u : MirTy := .int .isize false
    let e : MirTy := .int .i8 false
    let t := MirTy.ref .shared (.slice e)
    let s := Val.slicePtr ⟨none, 1, .isize⟩ 0
    let r := Val.slicePtr ⟨none, 2, .isize⟩ 0
    let it := MirTy.struct_ ⟨4294967299, 16, 3, [0]⟩ [t]
    let mt := MirTy.struct_ ⟨4294967300, 16, 3, [0]⟩ [.ref .mut (.slice e)]
    let arg : MirTy × Val := (it, .tuple [s])
    let ordinary : MirTy × Val := (.struct_ ⟨3, 16, 3, [0]⟩ [t], .tuple [s])
    let zipped := MirTy.struct_ ⟨4294967302, 32, 3, [0, 16]⟩ [t, t]
    execCoreContractOpOutcome m .sliceEnumerate [ordinary]
      (.struct_ ⟨4294967301, 24, 3, [0, 16]⟩ [t, u]) = .fault .unsupported ∧
    execCoreContractOpOutcome m .sliceZip [ordinary, (t, r)] zipped = .fault .unsupported ∧
    execCoreContractOpOutcome m .sliceZip [arg, ordinary] zipped = .fault .unsupported ∧
    execCoreContractOpOutcome m .sliceZip [ordinary, arg] zipped = .fault .unsupported ∧
    execCoreContractOpOutcome m .sliceZip [arg, arg] zipped = .ok (.tuple [s, s]) m ∧
    execCoreContractOpOutcome m .sliceIter [(t, s)] mt = .fault .unsupported ∧
    execCoreContractOpOutcome m .sliceIntoIter [arg] mt = .fault .unsupported ∧
    execCoreContractOpOutcome m .sliceEnumerate [arg] (.struct_ ⟨4294967301, 24, 3, [0, 16]⟩ [t, u]) =
      .ok (.tuple [s, iteratorUsize 0]) m ∧
    execCoreContractOpOutcome m .sliceZip [arg, (t, r)] (.struct_ ⟨4294967302, 48, 3, [0, 16]⟩ [t, t]) =
      .ok (.tuple [s, r]) m ∧
    execCoreContractOpOutcome m .sliceChunksExact [(t, s), (u, iteratorUsize 0)]
      (.struct_ ⟨4294967303, 40, 3, [0, 16, 24]⟩ [t, u, .unit]) = .panicked ∧
    execCoreContractOpOutcome m .sliceChunksExact [(.unit, .unit), (u, iteratorUsize 0)]
      .unit = .fault .unsupported ∧
    execCoreContractOpOutcome m .sliceNext [(.ref .shared it, .ptr ⟨some 1, 0, .isize⟩)]
      (.option (.ref .shared e)) = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end GuardMutation
