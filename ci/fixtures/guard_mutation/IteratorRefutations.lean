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

end GuardMutation
