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
import Trusted.MirSemantics.RunEndTb
import RunEndTbSanity

/-!
# Negative Refutations for Writes to Places That the Caller Shares

The tag of a reference that is stored in memory permits every access, and a
shared reference to a `Vec` does not restrict the pointer in it. So the machine
itself accepts some writes to a place that the caller shares, for example
through a `&mut T` behind a `&`. Safe code of the caller can have another
reference to the place, and such a write ends it. Nor does the machine refuse an
access that goes around a mutable reference in memory, and that ends this one.
Each theorem refuses such a run, and accepts a similar run that is sound. The
kernel evaluates some of these runs much faster than `rfl`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- The state `st` before the caller has its witnesses. -/
private noncomputable def bare (st : StateTb) : StateTb :=
  { st with run := { st.run with witnesses := [] } }

/-- A run with the arguments `args` after it has accessed byte `off` of
allocation `aid` through the pointer that is stored in another allocation. -/
private noncomputable def after (args : List (MirTy × Val))
    (memory : List Allocation) (aid : AllocId) (kind : MiriAccessKind)
    (off : Nat := 0) : Except FaultKind StateTb :=
  let st := memory.foldl tbWitness (tbTrackPointers
    (bare (endState (args.map (·.1)) (args.map (·.2)) memory memory)))
  tbAccessMem st (some aid) (tbLookupRootTag aid st.run.tracked) off 1 kind

/-- Whether that run used the pointers of its caller as it may. -/
private noncomputable def kept : Except FaultKind StateTb → Bool
  | .ok st => tbUsesKept [] st
  | .error _ => false

/-- Whether it wrote to no place that its caller shares. -/
private noncomputable def readOnly : Except FaultKind StateTb → Bool
  | .ok st => (tbPlacesBefore [] st st.run.argTys).all (tbReadOnlyKept st)
  | .error _ => false

private def vecTy : MirTy := .vec endByte

/-- Allocation 1 with a `Vec` that has the capacity `cap` and a pointer to
allocation 2, which has four bytes. -/
private noncomputable def vector (cap : UInt64 := 4) (len : UInt64 := 2) :
    List Allocation :=
  [{ allocId := 1, alignLog2 := 3, mutability := .mut
     bytes := encodeVecHandleV2 .little ⟨some 2, 0, .isize⟩ cap len },
    endMemory 2 [1, 1, 1, 1]]

/-- Guards `shared_run_checked`, `shared_run_owned`, `shared_run_read`,
`shared_run_unique`, and `shared_run_witness_frozen`: a run may write to the
buffer of a `Vec` only if its reference to that is mutable. It may always read
there. -/
theorem refute_shared_run_buffer :
    let ends (ref : Mutability) (kind : MiriAccessKind) :=
      kept (after [(.ref ref vecTy, endPtr 1)] vector 2 kind)
    ends .shared .read = true ∧ ends .shared .write = false ∧
      ends .mut .write = true := by
  decide +kernel

/-- Guard `shared_run_stored`: a run may write behind two references only if
both are mutable. It may always read there. -/
theorem refute_shared_run_write :
    let ends (outer inner : Mutability) (kind : MiriAccessKind) :=
      kept (after [(.ref outer (.ref inner endByte), endPtr 1)]
        [endSlot 1 2, endMemory 2 [1]] 2 kind)
    ends .shared .mut .read = true ∧ ends .shared .mut .write = false ∧
      ends .mut .shared .read = true ∧ ends .mut .shared .write = false ∧
      ends .mut .mut .write = true := by
  decide +kernel

/-- Every reference on the way to a place counts, also one that is not the last
one or that is in a struct. -/
theorem refute_shared_run_deep :
    let holder : MirTy := .struct_
      { id := 1, size := 8, alignLog2 := 3, fieldOffsets := [0] }
      [endMut endByte]
    let ends (middle : Mutability) (aid : AllocId) :=
      kept (after [(endMut (.ref middle holder), endPtr 1)]
        [endSlot 1 2, endSlot 2 3, endMemory 3 [1]] aid .write)
    ends .shared 3 = false ∧ ends .shared 2 = false ∧ ends .mut 3 = true := by
  decide +kernel

/-- Guards `shared_run_offset` and `shared_run_size`: that goes for every byte
of the buffer, also for those after the elements. -/
theorem refute_shared_run_range :
    [0, 1, 2, 3].any (fun off => readOnly (after
      [(endShared vecTy, endPtr 1)] vector 2 .write (off := off))) = false := by
  decide +kernel

/-- Guard `shared_run_empty`: a `Vec` without a buffer shares nothing. No run
shows that. Its place has no bytes, so a write next to it is fine for
`tbReadOnlyKept` in any case. Only a place whose size this model does not know
makes a difference, and `tbPointersKept` refuses a run with one. So the last two
parts are about such a place alone. -/
theorem refute_shared_run_empty :
    let ends (cap : UInt64) := readOnly (after [(endShared vecTy, endPtr 1)]
      (vector cap 0) 2 .write)
    let unknown (empty : Bool) := tbReadOnlyKept (endState [] [] [] [])
      { path := { unique := false, owned := true, empty := empty }
        span := none, ty := .slice .unsupported }
    ends 4 = false ∧ ends 0 = true ∧ unknown false = false ∧
      unknown true = true := by
  decide +kernel

/-- Guards `shared_run_empty_ref` and `shared_run_empty_box`: that is said only
of the buffer itself, and not of what a value in it leads to. -/
theorem refute_shared_run_empty_behind :
    let places (v : Val) (ty : MirTy) :=
      (tbValuePlaces [] [] (fun _ _ => []) { owned := true, empty := true } v ty
        (.ptrTag (some 1)) (fun _ => false) { isFreeze := true } none).map
          (·.path.empty)
    places (endPtr 1) (endMut endByte) = [false] ∧
      places (.boxPtr ⟨some 1, 0, .isize⟩ none) (.box endByte) = [false] :=
  ⟨rfl, rfl⟩

/-- Guards `shared_run_cell` and `shared_run_cell_other`: a run may write to a
byte in an `UnsafeCell`, but not to the byte next to it. -/
theorem refute_shared_run_cell :
    let ends (cell : Nat) :=
      match after [(endShared vecTy, endPtr 1)] vector 2 .write with
      | .ok st => tbReadOnlyKept st
          { path := { unique := false, owned := true }, span := some (2, 0, 2)
            ty := .array endByte 2
            facts := { isFreeze := false, freezeSpans := [
              ⟨cell, 1, false⟩, ⟨1 - cell, 1, true⟩] } }
      | .error _ => false
    ends 0 = true ∧ ends 1 = false := by
  decide +kernel

/-- Guard `shared_run_passed`: the machine itself refuses a write behind a
shared reference that is an argument. So the caller of such a run has no
witness, and needs none. -/
theorem refute_shared_run_passed :
    let memory := [endMemory 1 [1]]
    readOnly (.ok (bare (endState [endShared endByte] [endPtr 1] memory
      memory))) = true :=
  rfl

/-- Guards `shared_run_unknown`, `shared_run_no_witness`, and
`shared_run_borrow_stored`: a run is refused if the model does not know a place
that the caller shares, or if there is no witness for it. That does not matter
for the buffer of a `Vec` that only the caller can use. -/
theorem refute_shared_run_unknown :
    let st := bare (endState [] [] [endMemory 1 [1]] [endMemory 1 [1]])
    let kept (unique : Bool) (span : Option (AllocId × Nat × Nat)) :=
      tbReadOnlyKept st { path := { unique := unique, owned := true }
                          span := span, ty := endByte }
    kept true (some (1, 0, 1)) = true ∧ kept false none = false ∧
      kept false (some (1, 0, 1)) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `shared_run_readable`, `shared_run_readable_entry`,
`shared_run_readable_tree`, and `shared_run_readable_span`: the caller can read
a byte if its reference has a tag in the tree of the allocation that no write to
this byte has disabled. The witness for allocation 2 has the tag 13 here. -/
theorem refute_shared_run_readable :
    let reads (aid : AllocId) (off tag : Nat) :=
      match after [(endShared vecTy, endPtr 1)] vector 2 .write (off := 1) with
      | .ok st => tbReadable st aid off 1 tag
      | .error _ => false
    reads 2 1 13 = false ∧ reads 2 2 13 = true ∧ reads 2 2 9 = false ∧
      reads 3 2 13 = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A run with a shared reference to the two bytes of allocation 2 and a mutable
one to allocation 1, which has a mutable reference to the first of them. It has
accessed byte `off` through the former, or through the latter if `stored`. -/
private noncomputable def beside (stored : Bool) (kind : MiriAccessKind)
    (off : Nat := 0) : Except FaultKind StateTb :=
  let memory := [endSlot 1 2, endMemory 2 [1, 1]]
  let st := tbTrackPointers (bare (endState
    [endShared (.tuple [endByte, endByte]), endMut (endMut endByte)]
    [endPtr 2, endPtr 1] memory memory))
  let passed := (st.run.argTags.head?).bind tbExtractPtrTag?
  tbAccessMem st (some 2)
    (if stored then tbLookupMemTag 1 0 st.memTags else passed) off 1 kind

/-- Guards `shared_run_borrow`, `shared_run_through_root`,
`shared_run_through_unused`, and `shared_run_through_span`: a run may use the
place of a mutable reference in memory only through this reference. A read
through another one counts too. The byte next to the place does not. -/
theorem refute_shared_run_borrow :
    readOnly (beside true .write) = true ∧
      readOnly (beside true .read) = true ∧
      readOnly (beside false .write) = false ∧
      readOnly (beside false .read) = false ∧
      readOnly (beside false .write (off := 1)) = true := by
  decide +kernel

/-- Guard `shared_run_through_made`: a pointer that the run made from the
reference is as good as the reference. -/
theorem refute_shared_run_borrow_made :
    (match beside true .read with
      | .error _ => false
      | .ok st =>
        match tbReborrowOnePtr st none .default_ false .mutable false
            ⟨some 2, 0, .isize⟩ (.ptrTag (tbLookupMemTag 1 0 st.memTags))
            { isFreeze := true } 1 with
        | .ok (st, .ptrTag tag) =>
          readOnly (tbAccessMem st (some 2) tag 0 1 .write)
        | _ => false) = true := by
  decide +kernel

/-- Guards `shared_run_borrow_unknown` and `shared_run_through_tree`: a run is
refused if the model does not know the place of such a reference, its tag, or
the tree of the allocation. -/
theorem refute_shared_run_borrow_unknown :
    let st := bare (endState [] [] [endMemory 1 [1]] [endMemory 1 [1]])
    let kept (span : Option (AllocId × Nat × Nat)) (tag : Option Nat) :=
      tbReadOnlyKept st { path := { borrowed := true, stored := true }
                          span := span, ty := endByte, tag := tag }
    kept (some (1, 0, 1)) (some 1) = true ∧ kept none (some 1) = false ∧
      kept (some (1, 0, 1)) none = false ∧
      kept (some (2, 0, 1)) (some 1) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `shared_run_needed`: a type can have the `Vec` in a slice, and the
reference inside another type. -/
theorem refute_shared_run_needed :
    [endShared vecTy, endShared (.slice vecTy), .option (endShared vecTy),
        .tuple [endShared vecTy, endByte], endMut (endShared vecTy)].all
      tyNeedsWitnessTb = true ∧
      [vecTy, endMut vecTy, endShared endByte].any tyNeedsWitnessTb = false :=
  ⟨rfl, rfl⟩

/-- Guard `shared_run_needed_stored`: also if the reference is in a `Vec`, and
whatever it leads to. -/
theorem refute_shared_run_needed_stored :
    [endMut (endShared endByte), endShared (endMut endByte),
      .vec (endMut endByte)].all tyNeedsWitnessTb = true :=
  rfl

/-- Guard `shared_run_object`: a run that can break references may not get a
trait object, whose type can have an `UnsafeCell` anywhere. -/
theorem refute_shared_run_object :
    let vtable : VTableDesc :=
      { traitId := 0, concreteTy := endByte, size := 1, alignLog2 := 0
        methods := [] }
    let kept (breaks : Bool) :=
      let st := endState [endShared (.dynTrait 0)]
        [.dynPtr ⟨some 1, 0, .isize⟩ 0] [endMemory 1 [1]] [endMemory 1 [1]]
      let st := tbTrackPointers
        { st with run := { st.run with mayBreakRefs := breaks } }
      (tbPointersKept [vtable] st, tbUsesKept [vtable] st)
    kept false = (true, true) ∧ kept true = (true, false) := by
  decide +kernel

/-- Guard `shared_run_witness_size`: the witness is no access. Otherwise, the
run could not write any more through the tag 10 here, which the last write went
through. -/
theorem refute_shared_run_witness_size :
    let memory := [endMemory 1 [1]]
    let st := endState [endMut endByte] [endPtr 1] memory memory
    (match tbReborrowOnePtr st none .default_ false .mutable false
        ⟨some 1, 0, .isize⟩ (.ptrTag (some 1)) { isFreeze := true } 1 with
      | .error _ => false
      | .ok (st, _) =>
        match tbAccessMem st (some 1) (some 10) 0 1 .write with
        | .error _ => false
        | .ok st =>
          match tbAccessMem (tbWitness st (endMemory 1 [1])) (some 1) (some 10)
              0 1 .write with
          | .ok _ => true
          | .error _ => false) = true := by
  decide +kernel

/-- Guard `shared_run_witness_none`: if the allocation has no tag from which the
caller can get a reference, it has no witness there. -/
theorem refute_shared_run_witness_none :
    let reads (roots : List (AllocId × Nat)) :=
      let st := bare (endState [] [] [endMemory 1 [1]] [endMemory 1 [1]])
      let st := tbWitness { st with allocRootTags := roots } (endMemory 1 [1])
      tbReadOnlyKept st { path := { unique := false, owned := true }
                          span := some (1, 0, 1), ty := endByte }
    reads [(1, 1)] = true ∧ reads [] = false := by
  decide +kernel

/-- Guard `shared_run_witnesses`: if a run gets a `Vec` behind a shared
reference, it starts with a witness for each allocation of its caller. -/
theorem refute_shared_run_witnesses :
    let program (ty : MirTy) : Program :=
      { scope := .unit
        entryDefId := 0
        pointerWidthBits := 64
        mirProfileVersion := 3
        hasLocalPanicHandler := false
        bodies := [{
          argumentCount := 1
          identity := "guard::shared_run"
          locals := [.unit, ty]
          basicBlocks := [{ statements := [], terminator := .return_ }] }] }
    let witnesses (ref : Mutability) :=
      match initStateTbWith (runs := watchedRuns) (program (.ref ref vecTy)) {}
          ⟨[endPtr 1], ⟨vector⟩⟩ with
      | .ok st => some (st.run.witnesses.map (·.1))
      | .error _ => none
    witnesses .shared = some [2, 1] ∧ witnesses .mut = some [] := by
  decide +kernel

end GuardMutation
