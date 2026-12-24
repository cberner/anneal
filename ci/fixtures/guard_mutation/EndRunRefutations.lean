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
import Trusted.MirSemantics.Step
import RunEndTbSanity

/-!
# Negative Refutations for the Steps That End a Tree Borrows Run

The machine asks `tbCallerSafe` at every end of a watched run, with the
arguments of the run and with every body that it has entered.
`RunEndTbRefutations` has the rules of `tbCallerSafe` itself. The probes in
`tests/differential/tests/differential_oracle/run_end_tb_probes.rs` run Rust
functions that end in the ways that these rules refuse.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

attribute [local instance] watchedRuns

/-! ## The ends of a run -/

/-- Return `value` with the tag `tag` at the end of the run. -/
private noncomputable def returnEnd (byte : UInt8) (ret : MirTy := .unit)
    (value : Val := .unit) (tag : TbTagVal := .none) : RunEnd :=
  endOf (evalTerminatorTb (endProgram ret) {} (endBody ret)
    { statements := [], terminator := .return_ }
    { frameId := 1
      frame := {
        defId := 0
        blockIdx := 0
        stmtIdx := 0
        locals := [.immediate (some value), .immediate (some (endPtr 1))] }
      localTags := [tag, .none] } []
    (flagState byte) .unwind false false)

/-- Guard `end_run_program`: no body of a program goes unnoticed. -/
theorem refute_end_run_program :
    programMayBreakRefsTb (endProgram .unit) = true ∧
      programMayBreakRefsTb { endProgram .unit with
        bodies := [endBody .unit] } = false :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_checked` and `end_run_return`: a `bool` is 0 or 1. -/
theorem refute_end_run_return :
    returnEnd 0 = .returned ∧ returnEnd 2 = .unsupported :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_unwind` and `end_run_unwound`: a caller that catches a panic
has the same references. -/
theorem refute_end_run_unwind :
    let unwinds (byte : UInt8) :=
      endOf (propagateUnwindTb (endProgram .unit) (flagState byte) [])
    unwinds 1 = .unwound ∧ unwinds 2 = .unsupported :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_aborted`, `end_run_abort`, `end_run_abort_caller`, and
`end_run_abort_arc`: nobody can use what a run leaves when it aborts, here the
byte 2 in `flag: &mut bool`. But the run may not have used the byte next to
`*flag`, if there is one. It can abort in its own body, in a function that does
not let a panic through, and in `Arc::clone`. -/
theorem refute_end_run_abort :
    let ends (beside : Bool) : List RunEnd :=
      let arc : MirTy := .struct_
        { id := 8589934593, size := 16, alignLog2 := 3, fieldOffsets := [0] }
        [.rawPtr .shared (.slice endByte)]
      let empty := (endMemory 0 (List.replicate 8 0)).bytes
      -- An empty `Arc<[u8]>`, and its counters: 2^63, and 1.
      let memory := [endMemory 1 (if beside then [2, 1] else [2]),
        { endSlot 2 3 with bytes := endPtrBytes 3 ++ empty },
        { endSlot 3 3 with bytes := (endMemory 0
            [0, 0, 0, 0, 0, 0, 0, 128, 1, 0, 0, 0, 0, 0, 0, 0]).bytes }]
      let st := { endState [endMut .bool] [endPtr 1] memory memory with
        nextFrameId := 2 }
      let program := endProgram .unit
      let body := endBody .unit
      let frame (locals : List (LocalSlot × TbTagVal)) : FrameTb :=
        { frameId := 1
          frame := {
            defId := 0, blockIdx := 0, stmtIdx := 0
            locals := locals.map (·.1) }
          localTags := locals.map (·.2) }
      let calls : Body := { body with basicBlocks := [
        { statements := []
          terminator := .call 1 [] ⟨0, []⟩ none .terminate }] }
      let clones : Body := { body with locals := [arc, endShared arc] }
      [endOf (evalUnwindPanicTb program body (frame []) [] st .terminate),
        endOf (propagateUnwindTb { program with bodies := [calls] } st
          [frame []]),
        endOf (evalTerminatorTb { program with bodies := [clones] } {} clones
          { statements := []
            terminator := .coreCall .arcCloneBytes [.copy ⟨1, []⟩] ⟨0, []⟩
              (some 0) .continue_ }
          (frame [(.immediate none, .none),
            (.immediate (some (endPtr 2)), .ptrTag (some 2))]) [] st .unwind
          false false)]
    ends false = [.aborted, .aborted, .aborted] ∧
      ends true = [.unsupported, .unsupported, .unsupported] :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_returned_value`: a run may not return `flag` as a
`&mut u8`. -/
theorem refute_end_run_returned_type :
    let returns (ty : MirTy) :=
      returnEnd 1 (endMut ty) (endPtr 1) (.ptrTag (some 1))
    returns .bool = .returned ∧ returns endByte = .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_after_exit`: the caller goes on after the first frame has
gone. Until then, `flag` has a protector, and nobody may write to it through the
reference that `flag` was made from. -/
theorem refute_end_run_after_exit :
    let st := flagState 1
    let entry (tag : Nat) : MiriTagEntry := ⟨tag, ⟨.unique, true, .none⟩⟩
    endOf (evalTerminatorTb (endProgram (endMut .bool)) {}
      (endBody (endMut .bool)) { statements := [], terminator := .return_ }
      { frameId := 1
        frame := {
          defId := 0, blockIdx := 0, stmtIdx := 0
          locals := [.immediate (some (endPtr 1)),
            .immediate (some (endPtr 1))] }
        localTags := [.ptrTag (some 1), .ptrTag (some 2)] } []
      { st with
        tbState := {
          frames := [{ frameId := 1, protectedTags := [(1, 2)] }]
          allocTrees := [{
            allocId := 1
            tree := [⟨1, none, [2]⟩, ⟨2, some 1, []⟩]
            segments := [{
              offset := 0, size := 1, entries := [entry 1, entry 2] }] }] } }
      .unwind false false) = .returned :=
  rfl

/-- Guards `end_run_records_args`, `end_run_records_tags`, and
`end_run_records_unsafe`: a watched run starts with a record of its arguments
and their tags, and of whether its first body is unsafe. -/
theorem refute_end_run_records_args :
    (match initStateTbWith (endProgram .unit) {}
        ⟨[endPtr 1], ⟨[endMemory 1 [1]]⟩⟩ with
    | .ok st => some st.run
    | .error _ => none) =
      some { argTys := [endMut .bool], args := [endPtr 1]
             argTags := [.ptrTag (some 2)] } :=
  rfl

/-! ## Bodies that can break a reference -/

private def runBody (locals : List MirTy) (vtables : List VTableDesc := [])
    (statements : List StatementKind := [])
    (terminator : TerminatorKind := .return_) : Body :=
  { argumentCount := 1
    identity := "guard::end_run"
    locals := locals
    basicBlocks := [{ statements := statements, terminator := terminator }]
    vtables := vtables }

private def rawTy : MirTy := .rawPtr .mut (.int .i64 false)

private def runProgram (bodies : List Body) (vtables : List VTableDesc := []) :
    Program :=
  { scope := .unit
    bodies := bodies
    entryDefId := 0
    pointerWidthBits := 64
    mirProfileVersion := 3
    vtables := vtables }

/-- The `Arc` of a service with the number 1, whose value has 8 bytes. -/
private def serviceArc : MirTy := .struct_
  { id := 25769803777, size := 8, alignLog2 := 3, fieldOffsets := [0] }
  [.rawPtr .shared (.array endByte 24)]

/-- Guards `end_run_body_raw` and `end_run_body_arc`: a body with a raw pointer
anywhere in a local can break references, unless it is the one in a byte `Arc`.
The one in the `Arc` of a service counts, except in the loans of a transaction
(`isTxnLocal`), here `&Arc<_>`. -/
theorem refute_end_run_body_raw :
    let holder (ty : MirTy) : MirTy := .struct_
      { id := 1, size := 24, alignLog2 := 3, fieldOffsets := [0] } [ty]
    let slot (ty : MirTy) : MirTy := .struct_
      { id := 8589934593, size := 16, alignLog2 := 3, fieldOffsets := [0] } [ty]
    let arc := slot (.rawPtr .shared (.slice endByte))
    let has (tys : List MirTy) := bodyMayBreakRefsTb (runBody (.unit :: tys))
    (has [rawTy] && has [holder rawTy] && has [endShared (holder rawTy)] &&
      has [.vec rawTy] && has [slot rawTy] && has [arc, rawTy] &&
      has [holder arc, holder rawTy] && has [serviceArc] &&
      has [endShared (holder serviceArc)] && has [endShared serviceArc, rawTy])
      = true ∧
    (has [endMut endByte] || has [arc] || has [endShared (holder arc)] ||
      has [endShared serviceArc]) = false :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_body_slice` and `end_run_body_slice_mut`: so can a body that
makes a slice from a constant pointer. -/
theorem refute_end_run_body_slice :
    let calls (op : CoreCallOp) := bodyMayBreakRefsTb (runBody [.unit, .unit] []
      [] (.coreCall op [] ⟨0, []⟩ none .continue_))
    calls (.sliceFromRawParts endByte) = true ∧
      calls (.sliceFromRawPartsMut endByte) = true ∧ calls .sliceLen = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `end_run_body_transmute` and `end_run_body_transmute_fn`: and so can
a body that makes a reference, a `Box`, a `Vec`, or a function pointer with
`transmute`. -/
theorem refute_end_run_body_transmute :
    let makes (ty : MirTy) :=
      bodyMayBreakRefsTb (runBody [.unit, .unit, ty] []
        [.assign ⟨2, []⟩ (.cast .transmute (.copy ⟨1, []⟩) ty)])
    makes (endShared .bool) = true ∧ makes (.option (endShared .bool)) = true ∧
      makes (.box .bool) = true ∧ makes (.vec .bool) = true ∧
      makes (.fnPtr 1) = true ∧ makes (.int .isize false) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_first_body`: the first body of a run counts. -/
theorem refute_end_run_first_body :
    let breaks (locals : List MirTy) :=
      match initStateTbWith (runProgram [runBody locals]) { bodyMeta := [] }
          ⟨[.unit], ⟨[]⟩⟩ with
      | .ok st => some st.run.mayBreakRefs
      | .error _ => none
    breaks [.unit, .unit, rawTy] = some true ∧
      breaks [.unit, .unit] = some false :=
  ⟨rfl, rfl⟩

/-! ## Pointers with root tags -/

/-- Guards `end_run_roots_raw`, `end_run_roots_unsafe`, `end_run_roots_dyn`,
`end_run_stores_ref`, `end_run_stores_vec`, and `end_run_stores_box`: a stored
reference and a raw pointer keep the root tag, also the one in the `Arc` of a
service. The contract of an unsafe function says what it may use raw pointers
for, but not stored references. -/
theorem refute_end_run_roots :
    let keeps (ty : MirTy) (isUnsafe : Bool := false) :=
      tbNeedsTracking { runBody [] with isUnsafe := isUnsafe }
        { localFacts := [] } [.bool, ty]
    let ref := endShared .bool
    (keeps rawTy && keeps (endShared rawTy) && keeps (endMut (.dynTrait 0)) &&
      keeps (endMut ref) && keeps (endShared (.slice ref)) &&
      keeps (.vec ref) && keeps (.box ref) &&
      keeps (endShared (.unsafeCell rawTy)) && keeps (.array rawTy 1) &&
      keeps (endShared serviceArc) &&
      keeps (endMut (endMut rawTy)) (isUnsafe := true)) = true ∧
    (keeps rawTy (isUnsafe := true) || keeps ref || keeps (.tuple [ref, ref]) ||
      keeps (endShared (.vec .bool)) || keeps (endMut (.box .bool))) = false :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_roots_pinned`, `end_run_roots_pinned_field`,
`end_run_roots_unpin`, and `end_run_roots_unsafe_unpin`: so does a mutable
reference to a type that is not `Unpin`. -/
theorem refute_end_run_roots_pinned :
    let keeps (tmeta : TbTypeMeta) :=
      tbNeedsTracking (runBody []) tmeta [endMut .bool]
    keeps { localFacts := [(1, { isUnpin := false })] } = true ∧
      keeps { localFacts := [(1, { isUnsafeUnpin := false })] } = true ∧
      keeps { localFacts := []
              structFieldFacts := [((1, 0), { isUnpin := false })] } = true ∧
      keeps { localFacts := [(1, { isFreeze := false })] } = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- How a run of `fn(p: *mut bool, x: &mut &mut bool)` starts. `p` and `*x`
point to the two bytes of allocation 1, whose root has the tag 1, and `x` points
to allocation 2, whose root has the tag 2. -/
private noncomputable def trackedStart : Option StateTb :=
  let body := { runBody [.unit, .rawPtr .mut .bool, endMut (endMut .bool)] with
    argumentCount := 2 }
  match initStateTbWith (runProgram [body]) { bodyMeta := [] }
      ⟨[endPtr 1, endPtr 2], ⟨[endMemory 1 [1, 1], endSlot 2 1 1]⟩⟩ with
  | .ok st => some st
  | .error _ => none

/-- Guards `end_run_track`, `end_run_track_args`, `end_run_track_memory`,
`end_run_track_locals`, `end_run_track_state`, `end_run_track_records`, and
`end_run_records_memory`: no two pointers that a run gets have the same tag, and
none has a root tag. -/
theorem refute_end_run_track :
    trackedStart.map (fun st => (st.frames.map (·.localTags), st.memTags,
        st.run.argTags, st.run.memTags, st.run.tracked)) =
      some ([[.none, .ptrTag (some 4), .ptrTag (some 3)]], [⟨2, 0, 5⟩],
        [.ptrTag (some 4), .ptrTag (some 3)], [⟨2, 0, 5⟩], [(1, 5), (1, 4)]) :=
  rfl

/-- Guards `end_run_track_cell` and `end_run_track_shared`: each of these tags
permits every access, whatever a run has done through the others. -/
theorem refute_end_run_track_permission :
    trackedStart.map (tbPermits 1 0 2 [(some 4, true), (some 5, true),
      (some 1, true), (some 4, false), (some 4, true)]) = some true :=
  rfl

/-- Guards `end_run_track_some`, `end_run_track_seq`, and `end_run_track_each`:
that goes for all pointers in a value. A tag that is not a root tag stays, and
so does the one of a pointer to freed memory. The next new tag is 10. -/
theorem refute_end_run_track_parts :
    let st := endState [] [] [] [endMemory 1 [1], endMemory 2 [1],
      endMemory 3 [1] (live := false)]
    let ptr (tag : Nat) : TbTagVal := .ptrTag (some tag)
    let track (tag : TbTagVal) := (tbTrackVal st tag).2
    track (.some (ptr 2)) = .some (ptr 10) ∧
      track (.seq [ptr 1, .none, .seq [ptr 2], ptr 1]) =
        .seq [ptr 10, .none, .seq [ptr 11], ptr 12] ∧
      track (.seq [ptr 3, ptr 7, .ptrTag none]) =
        .seq [ptr 3, ptr 7, .ptrTag none] :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `end_run_track_freed`: the same goes for pointers in memory. The run
records nothing for the one to freed memory, so it can end. -/
theorem refute_end_run_track_freed :
    let st := endState [] [] [] [endMemory 1 [1], endMemory 3 [1]
      (live := false)]
    let st := tbTrackPointers { st with run := { st.run with
      memTags := [⟨1, 0, 1⟩, ⟨1, 8, 3⟩, ⟨1, 16, 7⟩] } }
    st.memTags = [⟨1, 0, 10⟩, ⟨1, 8, 3⟩, ⟨1, 16, 7⟩] ∧
      st.run.tracked = [(1, 10)] :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_track_failed`: if a pointer to live memory got no new tag, it
would keep the root tag, which counts as used for every byte. This does not
happen in a run. Here the next tag is not a new one. -/
theorem refute_end_run_track_failed :
    let st := { endState [] [] [] [endMemory 1 [1]] with nextTag := 1 }
    let track := tbTrackVal st (.ptrTag (some 1))
    track.2 = .ptrTag (some 1) ∧ track.1.run.tracked = [(1, 1)] ∧
      tbOnlyUsed track.1 1 0 0 1 = false :=
  ⟨rfl, rfl, rfl⟩

/-! ## Bodies that a run enters later -/

/-- A state in which no body that can break a reference was entered yet. -/
private noncomputable def safeState : StateTb :=
  let cm : CallerMemory := ⟨[{
    allocId := 1, alignLog2 := 2, mutability := .mut
    bytes := List.replicate 4 (.init 7 none), live := true }]⟩
  { frames := [], nextFrameId := 2, nextTag := 2
    tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 4
    memTags := [], allocRootTags := [(1, 1)], callerMem := cm
    mem := entryMemoryWithCaller cm }

/-- Guards `end_run_enter` and `end_run_enter_keeps`: a called body counts too,
also after it has returned. -/
theorem refute_end_run_enter :
    let breaks (locals : List MirTy) (before : Bool) :=
      (tbEnterBody (runBody locals) { safeState with
        run := { mayBreakRefs := before } }).run.mayBreakRefs
    breaks [.unit, .unit, rawTy] false = true ∧
      breaks [.unit, .unit] true = true ∧
      breaks [.unit, .unit] false = false :=
  ⟨rfl, rfl, rfl⟩

/-- The frame of body 0 with the arguments `vals` and no result yet. -/
private def runFrame (vals : List (Val × TbTagVal)) : FrameTb :=
  { frameId := 1
    frame := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals := .immediate none :: vals.map fun x => .immediate (some x.1)
    }
    localTags := .none :: vals.map (·.2) }

private def breaksAfter {out : Type} : StepResult StateTb out → Option Bool
  | .step st => some st.run.mayBreakRefs
  | _ => none

private def wordTy : MirTy := .int .i32 false

/-- Guards `end_run_push`, `end_run_call`, and `end_run_call_indirect`: both
kinds of calls record what the callee can do. -/
theorem refute_end_run_call :
    let callee := runBody [.unit, wordTy, rawTy]
    let caller := runBody [.unit, .fnPtr 1, wordTy]
    let args : List (Val × TbTagVal) :=
      [(.ptr ⟨some 0, 2, .isize⟩, .none), (.scalar ⟨.i32, false, 7⟩, .none)]
    let prog := runProgram [caller, callee]
    let frame := runFrame args
    breaksAfter (evalCallTb { bodyMeta := [] } prog caller frame [] safeState 1
        [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0) .continue_) = some true ∧
      breaksAfter (evalCallIndirectTb { bodyMeta := [] } prog caller frame []
        safeState .rust (.copy ⟨1, []⟩) [.copy ⟨2, []⟩] ⟨0, []⟩ (some 0)
          .continue_) = some true :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_call_virtual`: a call through a trait object does too. -/
theorem refute_end_run_call_virtual :
    let self : MirTy := .struct_
      { id := 1, size := 4, alignLog2 := 2, fieldOffsets := [0] } [wordTy]
    let vtable : VTableDesc :=
      { traitId := 0, concreteTy := self, size := 4, alignLog2 := 2
        methods := [{ slotIdx := 0, callee := 1, requiresMut := true }] }
    let callee := runBody [.unit, .ref .mut self, rawTy] [vtable]
    let caller := runBody [.unit, .ref .mut (.dynTrait 0)] [vtable]
    let frame := runFrame [(.dynPtr ⟨some 1, 0, .isize⟩ 0, .ptrTag (some 1))]
    breaksAfter (evalVtableCallTb { bodyMeta := [] }
      (runProgram [caller, callee] [vtable]) caller frame [] safeState 0 0
        [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_) = some true :=
  rfl

end GuardMutation
