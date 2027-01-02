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

/-- Ranges over other integers. The bounds `-1..1` are ordered by value. -/
theorem refute_typed_range_iterator_guards :
    let m := MemoryState.empty
    let i : MirTy := .int .i8 true
    let u : MirTy := .int .i8 false
    let r := MirTy.struct_ ⟨5, 2, 0, [0, 1]⟩ [i, i]
    let mixed := MirTy.struct_ ⟨6, 2, 0, [0, 1]⟩ [i, u]
    let inc := MirTy.struct_ ⟨7, 3, 0, [0, 1, 2]⟩ [i, i, .bool]
    let lo := Val.scalar ⟨.i8, true, 255⟩
    let hi := Val.scalar ⟨.i8, true, 1⟩
    let v := Val.tuple [lo, hi]
    let cell : MemoryState := { nextAllocId := 2, allocations := [
      { allocId := 1, alignLog2 := 0, mutability := .mut, bytes := [.init 255, .init 1] }] }
    let recv : MirTy × Val := (.ref .mut r, .ptr ⟨some 1, 0, .isize⟩)
    intRangeIteratorNextValue v =
      .ok (.optionVal (some lo), .tuple [.scalar ⟨.i8, true, 0⟩, hi]) ∧
    execCoreContractOpOutcome m .rangeIntoIter [(mixed, v)] mixed = .fault .unsupported ∧
    execCoreContractOpOutcome m .rangeInclusiveNew [(u, lo), (i, hi)] inc =
      .fault .unsupported ∧
    execCoreContractOpOutcome cell .rangeNext [recv] (.option u) = .fault .unsupported ∧
    (match execCoreContractOpOutcome cell .rangeNext [recv] (.option i) with
     | .ok (.optionVal (some _)) m' => m'.allocations.map (fun a => a.bytes)
     | _ => []) = [[.init 0, .init 1]] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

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

/-- Guards `core_iterator_enumerate_chunks_state`,
`core_iterator_enumerate_chunks_zero`, `core_iterator_enumerate_chunks_width`,
`core_iterator_enumerate_chunks_item`, and
`core_iterator_enumerate_chunks_count`: over five bytes in chunks of two, an
enumerated `ChunksExact` yields `(0, [0..2])` and `(1, [2..4])` and stops with
one byte left. A struct that only looks like a `ChunksExact` has no
`enumerate`. -/
theorem refute_enumerate_chunks_guards :
    let m : MemoryState :=
      { allocations := [{
          allocId := 1
          alignLog2 := 0
          mutability := .shared
          bytes := [.init 1 none, .init 2 none, .init 3 none, .init 4 none,
            .init 5 none]
          live := true
        }], nextAllocId := 2 }
    let u : MirTy := .int .isize false
    let t := MirTy.ref .shared (.slice (.int .i8 false))
    let s (off len : UInt64) := Val.slicePtr ⟨some 1, off, .isize⟩ len
    let w := iteratorUsize 2
    let chunks (id : Nat) := MirTy.struct_ ⟨id, 40, 3, [0, 16, 24]⟩ [t, u, .unit]
    let counted := MirTy.struct_ ⟨4294967304, 48, 3, [0, 16, 24]⟩ [t, u, u]
    let next (off len : UInt64) (n : Nat) :=
      sliceNextValue m counted ⟨some 9, 0, .isize⟩
        (.tuple [s off len, w, iteratorUsize n])
    let item (n : Nat) (off : UInt64) :=
      Val.optionVal (some (.tuple [iteratorUsize n, s off 2]))
    execCoreContractOpOutcome m .sliceEnumerate
      [(chunks 4294967303, .tuple [s 0 5, w, .unit])] counted =
      .ok (.tuple [s 0 5, w, iteratorUsize 0]) m ∧
    execCoreContractOpOutcome m .sliceEnumerate
      [(chunks 3, .tuple [s 0 5, w, .unit])] counted = .fault .unsupported ∧
    next 0 5 0 = .ok (item 0 0, .tuple [s 2 3, w, iteratorUsize 1]) ∧
    next 2 3 1 = .ok (item 1 2, .tuple [s 4 1, w, iteratorUsize 2]) ∧
    next 4 1 2 = .ok (.optionVal none, .tuple [s 4 1, w, iteratorUsize 2]) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `iterator_make_fault`, `iterator_into_iter_fault`,
`iterator_next_fault`, `iterator_fault_scalars`, and `iterator_fault_items`: an
iterator over scalars that dangles is undefined behavior, and there is no
verdict about one over a slice of other items. -/
theorem refute_iterator_fault :
    let m : MemoryState :=
      { allocations := [{
          allocId := 1
          alignLog2 := 0
          mutability := .shared
          bytes := [.init 1 none, .init 2 none]
          live := true
        }], nextAllocId := 2 }
    let e : MirTy := .int .i8 false
    let pair := MirTy.struct_ ⟨6, 2, 0, [0, 1]⟩ [e, e]
    let slice (elem : MirTy) (aid : AllocId) : MirTy × Val :=
      (.ref .shared (.slice elem), .slicePtr ⟨some aid, 0, .isize⟩ 1)
    let iter (elem : MirTy) :=
      MirTy.struct_ ⟨4294967296, 16, 3, [0]⟩ [(slice elem 1).1]
    let cursor (elem : MirTy) (aid : AllocId) : MirTy × Val :=
      (iter elem, .tuple [(slice elem aid).2])
    let gives (op : CoreCallOp) (arg : MirTy × Val) (elem : MirTy) :=
      match execSliceIterator m op [arg] (iter elem) with
      | .fault k => some k
      | _ => none
    let next (elem : MirTy) :=
      sliceNextValue m (iter elem) ⟨some 2, 0, .isize⟩ (cursor elem 9).2
    gives .sliceIter (slice pair 1) pair = none ∧
    gives .sliceIter (slice pair 9) pair = some .unsupported ∧
    gives .sliceIter (slice e 9) e = some .undefined ∧
    gives .sliceIntoIter (cursor pair 1) pair = none ∧
    gives .sliceIntoIter (cursor pair 9) pair = some .unsupported ∧
    gives .sliceIntoIter (cursor e 9) e = some .undefined ∧
    next pair = .error .unsupported ∧ next e = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Sortedness compares overlapping pairs. A short tail yields no
window, while a zero width panics even on an empty slice. -/
theorem refute_page_plan_slice_windows :
    let m : MemoryState :=
      { allocations := [{
          allocId := 1, alignLog2 := 3, mutability := .shared,
          bytes := List.replicate 24 (.init 0 none), live := true }], nextAllocId := 2 }
    let u : MirTy := .int .isize false
    let t := MirTy.ref .shared (.slice u)
    let s (off len : UInt64) := Val.slicePtr ⟨some 1, off, .isize⟩ len
    let w := iteratorUsize 2
    let win := MirTy.struct_ ⟨4294967306, 24, 3, [0, 16]⟩ [t, .nonZero .isize false]
    let next (off len : UInt64) :=
      sliceNextValue m win ⟨some 2, 0, .isize⟩ (.tuple [s off len, w])
    let item (off : UInt64) := Val.optionVal (some (s off 2))
    execSliceIterator m .sliceWindows [(t, s 0 0), (u, iteratorUsize 0)] win =
      .panicked ∧
    next 0 3 = .ok (item 0, .tuple [s 8 2, w]) ∧
    next 8 2 = .ok (item 8, .tuple [s 16 1, w]) ∧
    next 16 1 = .ok (.optionVal none, .tuple [s 16 1, w]) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An empty range can have unequal bounds. Clone preserves those bounds. -/
theorem refute_page_plan_range :
    let word := fun (n : UInt8) => AllocByte.init n none :: List.replicate 7 (.init 0 none)
    let m : MemoryState :=
      { allocations := [{
          allocId := 1, alignLog2 := 3, mutability := .shared,
          bytes := word 5 ++ word 2, live := true }], nextAllocId := 2 }
    let u := MirTy.int .isize false
    let r := MirTy.range u
    let args := [(MirTy.ref .shared r, Val.ptr ⟨some 1, 0, .isize⟩)]
    execCoreContractOpOutcome m .rangeLen args u = .ok (iteratorUsize 0) m ∧
    execCoreContractOpOutcome m .rangeClone args r = .ok (.range 5 2) m :=
  ⟨rfl, rfl⟩

-- The two vectors have the right types when concatenated. Moving
-- the closure into the second cursor must still be refused, also if
-- every reference in the combined record is valid.
theorem refute_m2_chain_boundary :
    let word := MirTy.int .isize false
    let reader := MirTy.struct_ ⟨901, 32, 3, [0, 8, 16]⟩
      [.ref .shared (.opaqueHandle ⟨902, 1, 0, []⟩), word, .option word]
    let env := MirTy.struct_ ⟨903, 8, 3, [0]⟩ [.ref .shared reader]
    let empty := MirTy.struct_ ⟨904, 0, 0, []⟩ []
    let page := MirTy.struct_ ⟨905, 16, 3, [0, 8]⟩ [word, word]
    let bound := MirTy.struct_ ⟨906, 40, 3, [0, 16]⟩ [page, .vec (.int .i8 false)]
    let fields := [MirTy.range word, .ref .shared env]
    let rep := [MirTy.ref .shared (.slice bound), empty]
    let lhs := MirTy.struct_ ⟨4294967297, 24, 3, [0, 16]⟩ fields
    let rhs := MirTy.struct_ ⟨4294967298, 16, 3, [0, 16]⟩ rep
    let pair := MirTy.struct_ ⟨4294967299, 40, 3, [0, 16, 24, 40]⟩ (fields ++ rep)
    let it := Val.range 0 1
    let f := Val.ptr ⟨some 1, 0, .isize⟩
    let s := Val.slicePtr ⟨none, 8, .isize⟩ 0
    let cell := fun (aid : AllocId) (align : Nat) (bytes : List AllocByte) =>
      { allocId := aid, alignLog2 := align, mutability := .shared, bytes, live := true : Allocation }
    let ptr := fun (aid : AllocId) => List.replicate 8 (AllocByte.init 0 (some aid))
    let m : MemoryState :=
      { allocations := [cell 1 3 (ptr 2),
          cell 2 3 (ptr 3 ++ List.replicate 24 (.init 0 none)), cell 3 0 [.init 0 none]],
        nextAllocId := 4 }
    let call := fun x y => execCoreContractOpOutcome m .iterChain
      [(lhs, .tuple x), (rhs, .tuple y)] pair
    call [it] [f, s, .tuple []] = .fault .unsupported ∧
    call [it, f, s] [.tuple []] = .fault .unsupported ∧
    call [it, f] [s, .tuple []] = .ok (.tuple [it, f, s, .tuple []]) m :=
  ⟨rfl, rfl, rfl⟩

end GuardMutation
