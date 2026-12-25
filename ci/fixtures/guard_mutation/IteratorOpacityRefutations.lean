-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import GuardRefuteWf

/-!
# Negative Refutations for the Opacity of Iterator State

Exercises the guards of `ci/guard_mutation/mir_iterator_state.toml`: which types
are the private state of an iterator, and that a body treats a value of such a
type as opaque (`bodyIteratorsOpaqueV2`). Each refused use is admitted for an
ordinary struct with the same fields.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def opU8 : MirTy := .int .i8 false
private noncomputable def opUsize : MirTy := .int .isize false
private noncomputable def opSlice : MirTy := .ref .shared (.slice opU8)

/-- The state of a slice iterator if `id` is in its range
(`StructIdRangeV2.iteratorState`), and an ordinary struct otherwise. -/
private noncomputable def opIter (id : Nat) : MirTy :=
  .struct_ ⟨id, 16, 3, [0]⟩ [opSlice]

/-- The state of an `array::IntoIter` over `elem`, or an ordinary struct. -/
private noncomputable def opArray (id : Nat) (elem : MirTy := opU8) : MirTy :=
  .struct_ ⟨id, 24, 3, [0, 8, 16]⟩ [opUsize, opUsize, .array elem 1]

/-- The state of a `vec::IntoIter`, or an ordinary struct. -/
private noncomputable def opOwned (id : Nat) : MirTy :=
  .struct_ ⟨id, 32, 3, [0, 24, 32]⟩
    [.vec (.struct_ ⟨2, 1, 0, []⟩ []), opUsize, .array opU8 0]

/-- The state of a `vec::Drain`, or an ordinary struct. -/
private noncomputable def opDrain (id : Nat) : MirTy :=
  .struct_ ⟨id, 32, 3, [0, 8, 16, 24]⟩
    [.ref .mut (.vec opU8), opUsize, opUsize, opUsize]

/-- Guards `iterator_state_slice_id`, `iterator_state_array_id`,
`iterator_state_vec_id`, `iterator_state_drain_id`, `iterator_state_slice_end`,
`iterator_state_scalar_end`, `iterator_state_scalar_end_index`,
`iterator_state_scalar_end_zip`, `iterator_state_scalar_end_zip3`,
`iterator_state_array_end`, `iterator_state_owns_end`, `iterator_state_vec_end`,
and `iterator_state_drain_end`: neither a type of the crate, whose id has 32
bits, nor one of an owner of later ids is ever the private state of an iterator,
not even with the same fields. -/
theorem refute_iterator_state_id :
    let within (state : Nat → Bool) := [4294967295, 4294967296, 8589934591, 8589934592].map state
    let itsRange := [false, true, true, false]
    let slices := [[opSlice], [.ref .shared (.slice opUsize), .nonZero .isize false],
      [opSlice, opUsize], [opSlice, opUsize, .unit], [opSlice, opUsize, opUsize],
      [opSlice, opSlice], [opSlice, opSlice, opSlice]]
    let ranges := [MirTy.ref .shared (.slice (.range opUsize))]
    let withIds (state : MirTy → Bool) (fields : List MirTy) :=
      within (fun id => state (.struct_ ⟨id, 48, 3, []⟩ fields))
    slices.map (withIds isSliceIteratorState) = List.replicate 7 itsRange ∧
    (ranges :: slices).map (withIds isScalarIteratorState) = List.replicate 8 itsRange ∧
    within (fun id => (arrayIterItemsV2 (opArray id)).isSome) = itsRange ∧
    within (fun id => isOwningIteratorV2 (opArray id)) = itsRange ∧
    within (fun id => (vecIterItemV2 (opOwned id)).isSome) = itsRange ∧
    within (fun id => (drainItemV2 (opDrain id)).isSome) = itsRange ∧
    arrayIterItemsV2 (opArray 4294967296) = some (opU8, 1) ∧
    vecIterItemV2 (opOwned 4294967296) = some opU8 ∧
    drainItemV2 (opDrain 4294967296) = some opU8 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `iterator_state_array_data`: nothing drops the items that an
`array::IntoIter` has left, so no operation has one whose items own anything.
Its state is opaque all the same. -/
theorem refute_iterator_state_array_data :
    arrayIterItemsV2 (opArray 4294967296 (.box opU8)) = none ∧
    isOwningIteratorV2 (opArray 4294967296 (.box opU8)) = true ∧
    isOwningIteratorV2 (opArray 4294967295 (.box opU8)) = false :=
  ⟨rfl, rfl, rfl⟩

/-- A body without parameters that has local 1 of type `t`, local 2 of type
`&[u8]`, local 3 of type `usize`, and one block. -/
private noncomputable def opBody (t : MirTy) (stmts : List StatementKind)
    (term : TerminatorKind := .return_) : Body := {
  argumentCount := 0
  locals := [.unit, t, opSlice, opUsize]
  basicBlocks := [{ statements := stmts, terminator := term }]
}

/-- Whether a use is admitted of the state of a slice iterator, and of an
ordinary struct. -/
private noncomputable def opAdmits (body : MirTy → Body) : Bool × Bool :=
  (bodyIteratorsOpaqueV2 (body (opIter 4294967296)),
    bodyIteratorsOpaqueV2 (body (opIter 1)))

private noncomputable def opAssign (rv : Rvalue) : StatementKind :=
  .assign ⟨3, []⟩ rv

/-- Guards `iterator_opaque_projection`, `iterator_opaque_assign_dst`,
`iterator_opaque_drop`, `iterator_opaque_statements`, and
`iterator_opaque_terminators`: no statement or terminator reaches a field of the
state, in a local, in another struct, or behind a reference. -/
theorem refute_iterator_opaque_places :
    opAdmits (fun t => opBody t [.placeMention ⟨1, [.field 0 opSlice]⟩]) =
      (false, true) ∧
    opAdmits (fun t => opBody (.struct_ ⟨3, 24, 3, [0, 16]⟩ [t, opU8])
      [.placeMention ⟨1, [.field 0 t, .field 0 opSlice]⟩]) = (false, true) ∧
    opAdmits (fun t => opBody (.ref .mut t)
      [.placeMention ⟨1, [.deref, .field 0 opSlice]⟩]) = (false, true) ∧
    opAdmits (fun t => opBody t
      [.assign ⟨1, [.field 0 opSlice]⟩ (.use (.copy ⟨2, []⟩))]) =
      (false, true) ∧
    opAdmits (fun t => opBody t [] (.drop ⟨1, [.field 0 opSlice]⟩ 0 .continue_)) =
      (false, true) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Canary: a body moves, borrows, and stores the whole state, and may have a
block that capture has left out. -/
theorem canary_iterator_opaque_whole :
    opAdmits (fun t => opBody t [.assign ⟨1, []⟩ (.use (.move ⟨1, []⟩)),
      opAssign (.ref .mut ⟨1, []⟩), opAssign (.aggregateTuple [.move ⟨1, []⟩])]
      (.call 0 [.move ⟨1, []⟩] ⟨1, []⟩ (some 0) .continue_)) = (true, true) ∧
    opAdmits (fun t => opBody (.struct_ ⟨3, 24, 3, [0, 16]⟩ [t, opU8])
      [opAssign (.ref .mut ⟨1, [.field 0 t]⟩),
        opAssign (.use (.copy ⟨1, [.field 1 opU8]⟩))]) = (true, true) ∧
    opAdmits (fun t => opBody (.ref .mut t) []
      (.coreCall .sliceNext [.copy ⟨1, []⟩] ⟨3, []⟩ (some 0) .unreachable)) =
      (true, true) ∧
    opAdmits (fun t => opBody t [] .unsupported) = (true, true) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A function that takes a step of an iterator only after a block that capture
has left out. -/
private noncomputable def opLeftOut : Body :=
  let iter := opIter 4294967296
  { argumentCount := 0
    locals := [.unit, iter, .ref .mut iter, .option (.ref .shared opU8)]
    basicBlocks := [
      { statements := [], terminator := .unsupported },
      { statements := [.assign ⟨2, []⟩ (.ref .mut ⟨1, []⟩)]
        terminator :=
          .coreCall .sliceNext [.move ⟨2, []⟩] ⟨3, []⟩ (some 2) .unreachable },
      { statements := [], terminator := .return_ }]
    identity := "guard_mutation::left_out" }

private noncomputable def opLeftOutProg : Program := {
  scope := .crate
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [opLeftOut]
}

/-- Canary: a claim about a body with such a block says nothing about what lies
behind it. The body is admitted, but a run that reaches the block faults, so the
claim is false. -/
theorem canary_iterator_left_out_block :
    bodyIteratorsOpaqueV2 opLeftOut = true ∧
    BodyStaticAdmittedV2 opLeftOutProg opLeftOut = true ∧
    ¬ BodyVerifiedV2 opLeftOutProg 0 opLeftOut (fun _ => True) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  have fault : ReachesResultV2 opLeftOutProg ⟨[], ⟨[]⟩⟩ (.fault .unsupported) := by
    change ∃ s : State, ReachesV2 opLeftOutProg _ s ∧
      StepV2 opLeftOutProg s (.fault .unsupported)
    exact ⟨_, .refl _, 0, rfl, rfl⟩
  exact (h.2.2 ⟨[], ⟨[]⟩⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => trivial)).2 _ fault

/-- Guards `iterator_opaque_constant`, `iterator_opaque_nested_types`, and
`iterator_opaque_aggregate`: a body builds no state from a constant or from its
fields. -/
theorem refute_iterator_opaque_build :
    opAdmits (fun t => opBody t
      [.assign ⟨1, []⟩ (.use (.constant ⟨t, .zeroSized⟩))]) = (false, true) ∧
    opAdmits (fun t => opBody t
      [opAssign (.use (.constant ⟨.option (.ref .mut t), .zeroSized⟩))]) =
      (false, true) ∧
    opAdmits (fun t => opBody t
      [.assign ⟨1, []⟩ (.aggregateStruct t [.copy ⟨2, []⟩])]) = (false, true) :=
  ⟨rfl, rfl, rfl⟩

/-- A union of a slice and of the state. -/
private noncomputable def opUnion (t : MirTy) : MirTy :=
  .union_ ⟨4, 16, 3, [0, 0]⟩ [opSlice, t]

/-- Guards `iterator_opaque_union_field` and `iterator_opaque_union_type`: a
body reaches neither the state in a union nor the field beside it, in a local or
behind a reference, and builds no such union from the other field. It moves one
as a whole. -/
theorem refute_iterator_opaque_unions :
    opAdmits (fun t => opBody (opUnion t)
      [opAssign (.use (.copy ⟨1, [.field 0 opSlice]⟩))]) = (false, true) ∧
    opAdmits (fun t => opBody (opUnion t) [opAssign (.ref .mut ⟨1, [.field 1 t]⟩)]) =
      (false, true) ∧
    opAdmits (fun t => opBody (.ref .mut (opUnion t))
      [.assign ⟨1, [.deref, .field 0 opSlice]⟩ (.use (.copy ⟨2, []⟩))]) =
      (false, true) ∧
    opAdmits (fun t => opBody (opUnion t)
      [.assign ⟨1, []⟩ (.aggregateUnion (opUnion t) 0 (.copy ⟨2, []⟩))]) =
      (false, true) ∧
    opAdmits (fun t => opBody (opUnion t) [.assign ⟨1, []⟩ (.use (.move ⟨1, []⟩))]) =
      (true, true) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `iterator_state_raw_pointer`: a body with the state of an
`array::IntoIter`, which is plain data, has no raw pointer. One to the field
next to it in a struct would reach its bytes. -/
theorem refute_iterator_raw_pointer :
    let mixes (id : Nat) := bodyMixesRefsAndRawPtrsV2 {
      argumentCount := 0
      locals := [.unit, .struct_ ⟨3, 32, 3, [0, 24]⟩ [opArray id, opUsize],
        .rawPtr .shared opUsize]
      basicBlocks := [] }
    mixes 4294967296 = true ∧ mixes 1 = false :=
  ⟨rfl, rfl⟩

/-- Guards `iterator_opaque_cast`, `iterator_opaque_cast_target`,
`iterator_opaque_raw_pointer`, `iterator_opaque_union`,
`iterator_opaque_fat_pointer`, and `iterator_opaque_untyped_copy`: a body does
not show the bytes of the state, nor make one from other bytes. -/
theorem refute_iterator_opaque_bytes :
    opAdmits (fun t => opBody t
      [opAssign (.cast .transmute (.move ⟨1, []⟩) opSlice)]) = (false, true) ∧
    opAdmits (fun t => opBody t
      [.assign ⟨1, []⟩ (.cast .transmute (.copy ⟨2, []⟩) t)]) = (false, true) ∧
    opAdmits (fun t => opBody t [opAssign (.addressOf .mut ⟨1, []⟩)]) =
      (false, true) ∧
    opAdmits (fun t => opBody t
      [opAssign (.aggregateUnion (.union_ ⟨4, 16, 3, [0, 0]⟩ [opSlice, opSlice]) 1
        (.move ⟨1, []⟩))]) = (false, true) ∧
    opAdmits (fun t => opBody t
      [opAssign (.aggregateRawPtr t .mut (.copy ⟨3, []⟩) (.copy ⟨3, []⟩))]) =
      (false, true) ∧
    opAdmits (fun t => opBody t [.intrinsicCopyNonoverlapping t
      (.copy ⟨3, []⟩) (.copy ⟨3, []⟩) (.copy ⟨3, []⟩)]) = (false, true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `iterator_opaque_core_call`: a library contract that is not an
operation of the iterator takes no reference to the state. -/
theorem refute_iterator_opaque_core_call :
    opAdmits (fun t => opBody (.ref .mut t) []
      (.coreCall .vecLen [.copy ⟨1, []⟩] ⟨3, []⟩ (some 0) .unreachable)) =
      (false, true) :=
  rfl

/-- An external function that takes a `t`. -/
private noncomputable def opStub (t : MirTy) : Body := {
  argumentCount := 1
  locals := [.unit, t]
  basicBlocks := []
  isExternal := true
}

/-- A function that takes a `t`, or has it as a variable, and returns. -/
private noncomputable def opTakes (argumentCount : Nat) (t : MirTy) : Body := {
  argumentCount := argumentCount
  locals := [.unit, t]
  basicBlocks := [{ statements := [], terminator := .return_ }]
}

/-- Guards `iterator_opaque_stub`, `iterator_opaque_owning_signature`, and
`iterator_state_array_owns`: an external function takes no iterator with private
state, and no function takes an iterator that owns its items. -/
theorem refute_iterator_opaque_signature :
    opAdmits opStub = (false, true) ∧
    opAdmits (opTakes 1) = (true, true) ∧
    bodyIteratorsOpaqueV2 (opTakes 1 (opArray 4294967296)) = false ∧
    bodyIteratorsOpaqueV2 (opTakes 1 (opOwned 4294967296)) = false ∧
    bodyIteratorsOpaqueV2 (opTakes 1 (.ref .mut (opDrain 4294967296))) =
      false ∧
    bodyIteratorsOpaqueV2 (opTakes 0 (opOwned 4294967296)) = true ∧
    bodyIteratorsOpaqueV2 (opTakes 1 (opOwned 1)) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `iterator_opaque_counting_signature` and `iterator_state_counting`: a
function may return an `Enumerate`, a `ChunksExact`, or an `Enumerate` of one,
but takes none, because an argument could have any count and any width. It takes
a `Zip`, which has no number. -/
theorem refute_iterator_counting_signature :
    let state (id : Nat) (rest : List MirTy) :=
      MirTy.struct_ ⟨id, 48, 3, [0, 16, 24]⟩ (opSlice :: rest)
    let numbers := [[opUsize], [opUsize, .unit], [opUsize, opUsize]]
    let takes (id : Nat) (rest : List MirTy) :=
      bodyIteratorsOpaqueV2 (opTakes 1 (.ref .mut (state id rest)))
    let returns (rest : List MirTy) := bodyIteratorsOpaqueV2
      { opTakes 0 .unit with locals := [state 4294967296 rest] }
    numbers.map (takes 4294967296) = [false, false, false] ∧
    numbers.map (takes 1) = [true, true, true] ∧
    numbers.map returns = [true, true, true] ∧
    takes 4294967296 [opSlice] = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### `Enumerate`

The library's own methods run on the fields of an `Enumerate` over an iterator
that has no private state. Its count starts at 0. -/

/-- `Enumerate<Range<usize>>` if `id` is one from `5 * 2^32` up to
`6 * 2^32 - 1`, and another struct otherwise. -/
private noncomputable def opEnumerate (id : Nat) : MirTy :=
  .struct_ ⟨id, 24, 3, [0, 16]⟩ [.range opUsize, opUsize]

/-- Whether a use is admitted of an `Enumerate`, and of an ordinary struct. -/
private noncomputable def opCounts (body : MirTy → Body) : Bool × Bool :=
  (bodyIteratorsOpaqueV2 (body (opEnumerate 21474836480)),
    bodyIteratorsOpaqueV2 (body (opEnumerate 4294967295)))

/-- Guards `iterator_enumerate_id`, `struct_id_range_start`,
`struct_id_range_end`, and `iterator_enumerate_parameter`: no parameter holds an
`Enumerate`, in another type or behind a reference. A function may have one as a
variable. The ids of the views of Tree Borrows lie right below those of an
`Enumerate`. -/
theorem refute_enumerate_parameter :
    [21474836479, 21474836480, 25769803775, 25769803776].map
      (fun id => isEnumerateV2 (opEnumerate id)) = [false, true, true, false] ∧
    opCounts (opTakes 1) = (false, true) ∧
    opCounts (fun t => opTakes 1 (.ref .mut (.struct_ ⟨3, 32, 3, [0, 24]⟩ [t, opU8]))) =
      (false, true) ∧
    opCounts (opTakes 0) = (true, true) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `iterator_enumerate_opaque`: a body makes no `Enumerate` from other
bytes, by a cast, a constant, or a raw pointer, and an external function takes
none. A body may use the fields of one, as `Enumerate::next` does. -/
theorem refute_enumerate_bytes :
    opCounts (fun t => opBody t
      [.assign ⟨1, []⟩ (.cast .transmute (.copy ⟨2, []⟩) t)]) = (false, true) ∧
    opCounts (fun t => opBody t
      [.assign ⟨1, []⟩ (.use (.constant ⟨t, .zeroSized⟩))]) = (false, true) ∧
    opCounts (fun t => opBody t [opAssign (.addressOf .mut ⟨1, []⟩)]) =
      (false, true) ∧
    opCounts opStub = (false, true) ∧
    [21474836480, 1].map (fun id => bodyMixesRefsAndRawPtrsV2 {
      argumentCount := 0
      locals := [.unit, opEnumerate id, .rawPtr .shared opUsize]
      basicBlocks := [] }) = [true, false] ∧
    opCounts (fun t => opBody t
      [.assign ⟨1, [.field 1 opUsize]⟩ (.use (.copy ⟨3, []⟩))]) = (true, true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `iterator_enumerate_start` and `iterator_enumerate_start_zero`: a new
`Enumerate` has the constant count 0. -/
theorem refute_enumerate_start :
    let start (count : Operand) := opCounts (fun t => opBody t
      [.assign ⟨1, []⟩ (.aggregateStruct t
        [.copy ⟨1, [.field 0 (.range opUsize)]⟩, count])])
    let constant (n : Nat) := Operand.constant ⟨opUsize, .scalar (BitVec.ofNat 128 n)⟩
    start (constant 0) = (true, true) ∧
    start (constant 1) = (false, true) ∧
    start (.copy ⟨3, []⟩) = (false, true) :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `iterator_opaque_passed_constant`, `iterator_opaque_used_constant`,
`iterator_opaque_assumed_constant`, `iterator_opaque_copied_constant`,
`iterator_opaque_called_constant`, `iterator_opaque_tested_constant`, and
`iterator_opaque_asserted_constant`: a body neither passes a constant with the
state of an iterator to a function nor reads its bytes, in whatever statement or
terminator, even if none of its locals can hold one. -/
theorem refute_iterator_passed_constant :
    let admits (statements : Operand → List StatementKind)
        (terminator : Operand → TerminatorKind) := opAdmits (fun t =>
      let c := .constant ⟨t, .zeroSized⟩
      { argumentCount := 0
        locals := [.unit]
        basicBlocks := [{ statements := statements c, terminator := terminator c }] })
    let passed (c : Operand) := TerminatorKind.call 0 [c] ⟨0, []⟩ (some 0) .unreachable
    let uses (statement : Operand → StatementKind) :=
      admits (fun c => [statement c]) (fun _ => .return_)
    let place : Operand := .copy ⟨0, []⟩
    admits (fun _ => []) passed = (false, true) ∧
    uses (fun c => .assign ⟨0, []⟩ (.cast .transmute c .unit)) = (false, true) ∧
    uses (fun c => .assign ⟨0, []⟩ (.aggregateTuple [c])) = (false, true) ∧
    uses .intrinsicAssume = (false, true) ∧
    uses (.intrinsicCopyNonoverlapping .unit · place place) = (false, true) ∧
    [(.callIndirect .rust · [] ⟨0, []⟩ (some 0) .unreachable), (.switchInt · ⟨[], 0⟩),
      (.assert · true .overflowNeg 0 .unreachable)].map (admits (fun _ => [])) =
      [(false, true), (false, true), (false, true)] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What the guards `iterator_opaque_cast` and `iterator_opaque_cast_target`
keep out: the model transmutes the state of an `array::IntoIter`, whose fields
are plain data, and so would show the numbers that it has in their place. -/
theorem canary_transmute_shows_state :
    let word (n : Nat) := Val.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩
    let state := MirTy.struct_ ⟨4294967296, 24, 3, [0, 8, 16]⟩
      [opUsize, opUsize, .array opUsize 1]
    let words := MirTy.array opUsize 3
    let value := Val.tuple [word 0, word 1, .array [word 7]]
    let shown := Val.array [word 0, word 1, word 7]
    isOwningIteratorV2 state = true ∧
    evalTransmuteV2 MemoryState.empty state value words = .ok shown ∧
    evalTransmuteV2 MemoryState.empty words shown state = .ok value :=
  ⟨rfl, rfl, rfl⟩

end GuardMutation
