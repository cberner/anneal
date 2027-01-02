-- Copyright 2027 The Fuchsia Authors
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
# Negative Refutations for Pointers to Zero Bytes

Exercises the guards of `ci/guard_mutation/mir_empty_spans.toml`. The model
refuses a pointer to zero bytes with provenance into an allocation that is
unknown or dead, or that ends before the pointer. Rust accepts it, so no step
that refuses it may be undefined behavior. The guards of `Memory`,
`Step/PlacesV2`, `Step/RvaluesV2`, and `Step/AssignV2` have their theorems in
the fixtures for these modules.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Allocation 1 is live, and allocation 2 is dead. Both have two bytes. The
caller owns neither. -/
private noncomputable def esMem : MemoryState :=
  let two (aid : AllocId) (live : Bool) : Allocation := {
    allocId := aid
    alignLog2 := 0
    mutability := .mut
    bytes := [.init 1 none, .init 1 none]
    live := live
  }
  { allocations := [two 1 true, two 2 false], nextAllocId := 10 }

private noncomputable def esPtr (aid : AllocId) (off : UInt64 := 0) : PtrVal :=
  ⟨some aid, off, .isize⟩

private noncomputable def esByte : MirTy := .int .i8 false

private noncomputable def esBytes : MirTy := .ref .shared (.slice esByte)

private noncomputable def esSlice (aid : AllocId) (len : UInt64) : Val :=
  .slicePtr (esPtr aid) len

/-- `[[u8; 0]; 2]`, which has no bytes. -/
private noncomputable def esEmpty : MirTy := .array (.array esByte 0) 2

private noncomputable def esFault {α : Type} : Except FaultKind α → Option FaultKind
  | .ok _ => none
  | .error k => some k

/-- Guards `empty_spans_tb_unknown` and `empty_spans_tb`: a reference to zero
bytes that Tree Borrows retags has no verdict there. -/
theorem refute_empty_span_tb :
    esFault (checkRefAllocTb esMem 9 0 0 none .shared) = some .unsupported ∧
    esFault (checkRefAllocTb esMem 2 0 0 none .shared) = some .unsupported ∧
    esFault (checkRefAllocTb esMem 2 0 1 none .shared) = some .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `empty_spans_pointer_unknown`, `empty_spans_pointer`,
`empty_spans_ref_unknown`, `empty_spans_ref`, `empty_spans_dyn_unknown`, and
`empty_spans_dyn`: nor has a reference to a value of zero bytes. -/
theorem refute_empty_span_refs :
    let dyn (aid : AllocId) :=
      refValidInMem esMem .shared (.dynTrait 0) (.dynPtr (esPtr aid) 0)
    let ref (pointee : MirTy) (aid : AllocId) :=
      refValidInMem esMem .shared pointee (.ptr (esPtr aid))
    let stored (pointee : MirTy) (aid : AllocId) :=
      ptrValidInMemFromV2 esMem false [] pointee (esPtr aid)
    esFault (stored esEmpty 9) = some .unsupported ∧
    esFault (stored esEmpty 2) = some .unsupported ∧
    esFault (stored esByte 2) = some .undefined ∧
    esFault (ref esEmpty 9) = some .unsupported ∧
    esFault (ref esEmpty 2) = some .unsupported ∧
    esFault (ref esByte 2) = some .undefined ∧
    esFault (dyn 9) = some .unsupported ∧
    esFault (dyn 2) = some .unsupported ∧
    esFault (dyn 1) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `empty_spans_values`, `empty_spans_args`, `empty_spans_ref_fault`,
`empty_spans_iterator`, `empty_spans_payload`, `empty_spans_return`, and
`empty_spans_return_values`: a step that finds values not valid has no verdict
if one of them has such a reference, and neither has a return of one to zero
bytes of a local. -/
theorem refute_empty_span_values :
    let iter := MirTy.struct_ ⟨4294967296, 16, 3, [0]⟩ [esBytes]
    let dyn := MirTy.ref .shared (.dynTrait 0)
    let object : Val := .dynPtr (esPtr 2) 0
    let vtable (size : Nat) : List VTableDesc :=
      [⟨0, .array esByte size, size, 0, []⟩]
    valuesFaultV2 [] esMem [.bool, esBytes] [.bool true, esSlice 2 0] =
      .unsupported ∧
    valuesFaultV2 [] esMem [esBytes] [esSlice 2 1] = .undefined ∧
    argsFaultV2 [] esMem [esBytes] [esSlice 2 0] = .unsupported ∧
    argsFaultV2 [] esMem [esBytes] [esSlice 2 1] = .undefined ∧
    refFaultV2 esMem esBytes (esSlice 2 0) = .unsupported ∧
    refFaultV2 esMem esBytes (esSlice 2 1) = .undefined ∧
    iteratorFaultV2 esMem iter (.tuple [esSlice 2 0]) = .unsupported ∧
    iteratorFaultV2 esMem iter (.tuple [esSlice 2 1]) = .undefined ∧
    payloadFaultV2 (vtable 0) esMem dyn object false = .unsupported ∧
    payloadFaultV2 (vtable 1) esMem dyn object false = .undefined ∧
    returnFaultV2 [] ⟨[]⟩ esMem esBytes (esSlice 1 0) = .unsupported ∧
    returnFaultV2 [] ⟨[]⟩ esMem esBytes (esSlice 1 1) = .undefined ∧
    returnFaultV2 [] ⟨esMem.allocations⟩
      { esMem with allocations := [] } esBytes (esSlice 1 0) = .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `fn main() { callee(); }`, and a `callee` that returns a reference to its
own `[u8; len]`. -/
private noncomputable def esProgram (len : Nat) : Program :=
  let array := MirTy.array esByte len
  let ref := MirTy.ref .shared array
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 2
    bodies := [{
      argumentCount := 0
      locals := [.unit, ref]
      basicBlocks := [
        { statements := [], terminator := .call 1 [] ⟨1, []⟩ (some 1) .continue_ },
        { statements := [], terminator := .return_ }]
      identity := "guard_mutation::empty_spans_main"
    }, {
      argumentCount := 0
      locals := [ref, array]
      basicBlocks := [{
        statements := [
          .assign ⟨1, []⟩ (.repeat_
            (.constant ⟨esByte, .scalar (BitVec.ofNat 128 9)⟩) esByte len),
          .assign ⟨0, []⟩ (.ref .shared ⟨1, []⟩)]
        terminator := .return_
      }]
      identity := "guard_mutation::empty_spans_callee"
    }] }

/-- The fault of the run of the body `entry` of `esProgram len`. -/
private noncomputable def esRun (len : Nat) (entry : DefId) : Option FaultKind :=
  let p := { esProgram len with entryDefId := entry }
  let rec go : Nat → State → Option FaultKind
    | 0, _ => none
    | fuel + 1, s =>
      match evalStepV2 p s with
      | .step s' => go fuel s'
      | .fault k => some k
      | .done _ => none
  match initStateV2 p { args := [] } with
  | .ok s => go 9 s
  | .error k => some k

/-- Guards `empty_spans_done` and `empty_spans_returned`: neither has the return
of a reference to zero bytes of a local, from the function of a claim or from a
callee. -/
theorem refute_empty_span_return :
    esRun 0 1 = some .unsupported ∧
    esRun 1 1 = some .undefined ∧
    esRun 0 0 = some .unsupported ∧
    esRun 1 0 = some .undefined :=
  ⟨rfl, rfl, rfl, rfl⟩

end GuardMutation
