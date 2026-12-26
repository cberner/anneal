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

A reference that is stored in memory gets the root tag of its allocation, which
permits every access. So the machine itself accepts a write to a place that the
caller shares, for example through a `&mut T` behind a `&`. Safe code of the
caller can have another reference to the place, and such a write ends it. Each
theorem refuses the end of a run that wrote to such a place, and accepts a
similar run that is sound.

The kernel evaluates these runs much faster than `rfl`. If one is false,
`exact rfl` gives the diagnostic that the guard runner expects from a failed
proof.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- A body with the parameters `tys` that uses raw pointers if `raw`. -/
private def sharedBody (tys : List MirTy) (raw : Bool := true) : Body :=
  { argumentCount := tys.length
    identity := "guard::shared_run"
    locals := .unit :: tys ++ if raw then [.rawPtr .mut endByte] else []
    basicBlocks := [] }

/-- The state of a run with the arguments `args` after it entered such a
body. -/
private noncomputable def sharedState (args : List (MirTy × Val))
    (memory : List Allocation) (raw : Bool := true) : StateTb :=
  let tys := args.map (·.1)
  tbEnterBody (sharedBody tys raw)
    (endState tys (args.map (·.2)) memory memory)

/-- Whether that run may end after it has accessed byte `off` of allocation
`aid` through the pointer that is stored in another allocation. -/
private noncomputable def endsAfter (args : List (MirTy × Val))
    (memory : List Allocation) (aid : AllocId) (kind : MiriAccessKind)
    (raw : Bool := true) (off : Nat := 0) : Bool :=
  match tbAccessMem (sharedState args memory raw) (some aid) (some aid) off 1
      kind with
  | .ok st => tbPlacesKept [] st none ⟨memory⟩
  | .error _ => false

/-- Guards `shared_run_checked`, `shared_run_watched`, `shared_run_frozen`,
`shared_run_read`, and `shared_run_unique`: a run may write behind two
references only if both are mutable. It may always read there. -/
theorem refute_shared_run_write :
    let ends (outer inner : Mutability) (kind : MiriAccessKind) :=
      endsAfter [(.ref outer (.ref inner endByte), endPtr 1)]
        [endSlot 1 2, endMemory 2 [1]] 2 kind
    ends .shared .mut .read = true ∧ ends .shared .mut .write = false ∧
      ends .mut .shared .read = true ∧ ends .mut .shared .write = false ∧
      ends .mut .mut .write = true := by
  first | decide +kernel | exact rfl

/-- Every reference on the way to a place counts, also one that is not the last
one or that is in a struct. -/
theorem refute_shared_run_deep :
    let holder : MirTy := .struct_
      { id := 1, size := 8, alignLog2 := 3, fieldOffsets := [0] }
      [endMut endByte]
    let ends (middle : Mutability) (aid : AllocId) :=
      endsAfter [(endMut (.ref middle holder), endPtr 1)]
        [endSlot 1 2, endSlot 2 3, endMemory 3 [1]] aid .write
    ends .shared 3 = false ∧ ends .shared 2 = false ∧ ends .mut 3 = true := by
  first | decide +kernel | exact rfl

/-- Guards `shared_run_offset` and `shared_run_size`: the run may write next to
such a place, but to no byte of it. -/
theorem refute_shared_run_range :
    let ends (off : Nat) :=
      endsAfter [(endShared (endMut (.array endByte 2)), endPtr 1)]
        [endSlot 1 2 1, endMemory 2 [1, 1, 1, 1]] 2 .write (off := off)
    ends 0 = true ∧ ends 1 = false ∧ ends 2 = false ∧ ends 3 = true := by
  first | decide +kernel | exact rfl

/-- Guard `shared_run_gate`: a run without raw pointers cannot write to such a
place, and is not watched. -/
theorem refute_shared_run_gate :
    let args := [(endShared (endMut endByte), endPtr 1)]
    let memory := [endSlot 1 2, endMemory 2 [1]]
    endsAfter args memory 2 .read (raw := false) = true ∧
      (sharedState args memory (raw := false)).run.watched = [] := by
  first | decide +kernel | exact rfl

/-- Guard `shared_run_stored`: the machine itself refuses a write behind a
shared reference that is an argument, so such a run is not watched either. -/
theorem refute_shared_run_stored :
    let args := [(endShared endByte, endPtr 1)]
    let memory := [endMemory 1 [1]]
    endsAfter args memory 1 .read = true ∧
      (sharedState args memory).run.watched = [] := by
  first | decide +kernel | exact rfl

/-- Guards `shared_run_behind_ref`, `shared_run_behind_vec`, and
`shared_run_behind_box`: a reference is stored in memory if it is behind another
one, or in the buffer of a `Vec` or `Box`. -/
theorem refute_shared_run_types :
    let ref := endShared endByte
    tyStoresRefTb (endMut ref) = true ∧ tyStoresRefTb (.vec ref) = true ∧
      tyStoresRefTb (.box ref) = true ∧ tyStoresRefTb ref = false ∧
      tyStoresRefTb (.tuple [ref, endShared (.vec endByte)]) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `shared_run_no_access`: watching a run is no access. The run can still
write through `x: &mut u8`, which nothing else may read before it returns. -/
theorem refute_shared_run_no_access :
    let memory := [endMemory 1 [1], endSlot 2 3, endMemory 3 [1]]
    let tys := [endMut endByte, endShared (endMut endByte)]
    let st := endState tys [endPtr 1, endPtr 2] memory memory
    let writes (off : Nat) : Option Bool :=
      match miriBeginFrame st.tbState 1 with
      | .err _ _ => none
      | .ok tb =>
        match tbReborrowOnePtr { st with tbState := tb } (some 1) .fnEntry false
            .mutable false ⟨some 1, 0, .isize⟩ (.ptrTag (some 1)) {} 1 with
        | .ok (st, .ptrTag tag) =>
          match tbAccessMem (tbEnterBody (sharedBody tys) st) (some 1) tag off
              1 .write with
          | .ok _ => some true
          | .error _ => some false
        | _ => none
    writes 0 = some true ∧ writes 1 = some false := by
  first | decide +kernel | exact rfl

/-- Guards `shared_run_unknown` and `shared_run_unwatched`: a run may not end if
the model does not know a place behind a stored reference, nor if it did not
watch one that the caller shares. -/
theorem refute_shared_run_unknown :
    let st := endState [] [] [endMemory 1 [1]] [endMemory 1 [1]]
    let kept (unique : Bool) (span : Option (AllocId × Nat × Nat)) :=
      tbReadOnlyKept st
        { path := { unique := unique }, span := span, ty := endByte }
    kept true (some (1, 0, 1)) = true ∧ kept true none = false ∧
      kept false (some (1, 0, 1)) = false :=
  ⟨rfl, rfl, rfl⟩

end GuardMutation
