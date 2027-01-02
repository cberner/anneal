-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import GuardRefuteBase

/-!
# Negative Refutations for `Trusted.MirSemantics.Boundary` Soundness Guards

Exercises every top-level verification-judgment and static-admission guard in
`Trusted/MirSemantics/Boundary.lean`:

- `WellFormed`: forbids reachable faults.
- `SatisfiesPost`: requires `WellFormed` and enforces `post` on terminal output.
- `BodyStaticAdmitted`: all 9 unconditional single-body static-admission
  conjuncts (`singleBodyStaticAdmitted` in `Trusted/MirSemantics/State.lean`,
  tested with uninhabited `MirTy.never` parameter bodies so `ValidEntryArgs`
  is empty and `BodyStaticAdmitted` is the sole line of defense).
- `BodyVerified`: binds `body` to `p.bodies[defId]`, requires
  `BodyStaticAdmitted`, and ignores `safetyPre` on safe functions.
- `ProgramVerified`: non-empty `bodies`, `entryDefId < bodies.length`,
  `bodiesHaveUniqueIdentities`, universal per-body `BodyVerified`, and
  `specs.property`.
- `CrateTheorem` and `UnitTheorem`: enforce `.crate` vs `.unit` scope.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `boundary_wellformed_forbids_faults`: a program that immediately hits
`TerminatorKind.unreachable` must refute `WellFormed`. -/
theorem refute_boundary_wellformed_forbids_faults :
    ¬ WellFormed (mkSingleBlockProg 0 [.unit] [] .unreachable) queryEmpty :=
  fun hWf => hWf.2 .undefined (reachesResult_of_execFault (fuel := 1) rfl)

/-- Safe (`isUnsafe = false`) body that executes `TerminatorKind.unreachable`.
-/
noncomputable def safeUnreachableBody : Body := {
  argumentCount := 0
  locals := [.unit]
  basicBlocks := [{ statements := [], terminator := .unreachable }]
  isUnsafe := false
  identity := "guard_mutation::safe_unreachable"
}

/-- Program wrapping `safeUnreachableBody`. -/
noncomputable def safeUnreachableProg : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [safeUnreachableBody]
}

/-- Guard `boundary_safe_fn_ignores_safety_pre`: a safe (`isUnsafe = false`)
faulty body must still refute `BodyVerified` even when `safetyPre` is `False`.
-/
theorem refute_boundary_safe_fn_ignores_safety_pre :
    ¬ BodyVerified safeUnreachableProg 0 safeUnreachableBody (fun _ => False) :=
  fun hVer =>
    have hWf : WellFormed (entryProgForBody safeUnreachableProg 0)
        { args := [] } :=
      hVer.2.2 [] rfl (fun hFalse => Bool.noConfusion hFalse)
    hWf.2 .undefined (reachesResult_of_execFault (fuel := 1) rfl)

/-- Uninhabited (`MirTy.never`) parameter body with an out-of-bounds
`StorageLive 9` annotation, which fails `BodyStaticAdmitted`. -/
noncomputable def badNeverBody : Body := {
  argumentCount := 1
  locals := [.unit, .never]
  basicBlocks := [{ statements := [.storageLive 9], terminator := .unreachable }]
  isUnsafe := false
  identity := "guard_mutation::bad_never"
}

/-- Program wrapping `badNeverBody`. -/
noncomputable def badNeverProg : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [badNeverBody]
}

/-- Guard `boundary_body_static_admitted`: a body failing `BodyStaticAdmitted`
must refute `BodyVerified` even when `ValidEntryArgs` is empty. -/
theorem refute_boundary_body_static_admitted :
    ¬ BodyVerified badNeverProg 0 badNeverBody (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Safe zero-argument Profile v2 body that faults with `.unreachable`. -/
noncomputable def bodyUnreachableV2 : Body := {
  argumentCount := 0
  locals := [.unit]
  basicBlocks := [{ statements := [], terminator := .unreachable }]
  isUnsafe := false
  identity := "guard_mutation::unreachable_v2"
}

/-- Profile v2 program wrapping `bodyUnreachableV2`. -/
noncomputable def progUnreachableV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [bodyUnreachableV2]
}

/-- Reachability of `.fault .undefined` on `progUnreachableV2`. -/
theorem reaches_fault_unreachable_v2 :
    ReachesResultV2 progUnreachableV2 queryEmpty (.fault .undefined) := by
  unfold ReachesResultV2
  change ∃ s : State, ReachesV2 progUnreachableV2 _ s ∧
    StepV2 progUnreachableV2 s (.fault .undefined)
  exact ⟨_, ReachesV2.refl _, ⟨0, rfl, rfl⟩⟩

/-- Guard `boundary_v2_wellformed_forbids_faults`: `WellFormedV2` must be
refuted by a reachable `.fault .undefined`. -/
theorem refute_boundary_v2_wellformed_forbids_faults :
    ¬ WellFormedV2 progUnreachableV2 queryEmpty :=
  fun hWf => hWf.2 .undefined reaches_fault_unreachable_v2

/-- Guard `boundary_v2_safe_fn_ignores_safety_pre`: `BodyVerifiedV2` must reject
a faulting safe function even when `safetyPre := fun _ => False`. -/
theorem refute_boundary_v2_safe_fn_ignores_safety_pre :
    ¬ BodyVerifiedV2 progUnreachableV2 0 bodyUnreachableV2 (fun _ => False) :=
  fun hVer =>
    refute_boundary_v2_wellformed_forbids_faults
      (hVer.2.2 queryEmpty ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun h => Bool.noConfusion h))

/-- Uninhabited (`MirTy.never`) parameter Profile v2 body with an out-of-bounds
`StorageLive 9` annotation, failing `BodyStaticAdmittedV2`. -/
noncomputable def badNeverBodyV2 : Body := {
  argumentCount := 1
  locals := [.unit, .never]
  basicBlocks := [{ statements := [.storageLive 9], terminator := .unreachable }]
  isUnsafe := false
  identity := "guard_mutation::bad_never_v2"
}

/-- Profile v2 program wrapping `badNeverBodyV2`. -/
noncomputable def badNeverProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [badNeverBodyV2]
}

/-- Guard `boundary_v2_body_static_admitted`: a body failing
`BodyStaticAdmittedV2` must refute `BodyVerifiedV2` even when `ValidEntryArgsV2`
is empty. -/
theorem refute_boundary_v2_body_static_admitted :
    ¬ BodyVerifiedV2 badNeverProgV2 0 badNeverBodyV2 (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Profile v2 body whose locals mix a shared reference and a raw pointer but
otherwise pass `BodyStaticAdmittedV2`. -/
noncomputable def mixedRefRawBodyV2 : Body := {
  argumentCount := 2
  locals :=
    [.unit, .ref .shared (.int .i8 false), .rawPtr .shared (.int .i8 false)]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  isUnsafe := true
  identity := "guard_mutation::mixed_ref_raw_v2"
}

/-- Profile v2 program wrapping `mixedRefRawBodyV2`. -/
noncomputable def mixedRefRawProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [mixedRefRawBodyV2]
}

/-- Guard `boundary_v2_rejects_mixed_refs_and_raw_ptrs`: Profile v2 has no
aliasing model, so a body mixing reference and raw-pointer locals must refute
`BodyVerifiedV2` regardless of its safety precondition. -/
theorem refute_boundary_v2_rejects_mixed_refs_and_raw_ptrs :
    ¬ BodyVerifiedV2 mixedRefRawProgV2 0 mixedRefRawBodyV2 (fun _ => False) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Profile v2 program wrapping a single body. -/
noncomputable def singleBodyProgV2 (body : Body) : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [body]
}

/-- Profile v2 body with a function-pointer parameter (which may hold a reified
pointer with reserved symbolic provenance `some 0`) and a raw-pointer parameter,
but no reference locals. -/
noncomputable def fnPtrArgRawBodyV2 : Body := {
  argumentCount := 2
  locals := [.unit, .fnPtr 0, .rawPtr .shared (.int .i8 false)]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  isUnsafe := true
  identity := "guard_mutation::fn_ptr_arg_raw_v2"
}

/-- Guard `boundary_v2_rejects_fn_ptr_prov_and_raw_ptrs`: a raw-pointer body
that can obtain a provenance-carrying function pointer (here, from a parameter)
must refute `BodyVerifiedV2`, since it could store a reified pointer in
raw-addressable memory and read its bytes back as an integer. -/
theorem refute_boundary_v2_rejects_fn_ptr_prov_and_raw_ptrs :
    ¬ BodyVerifiedV2 (singleBodyProgV2 fnPtrArgRawBodyV2) 0 fnPtrArgRawBodyV2
      (fun _ => False) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Profile v2 raw-pointer body that reifies function item `0` into a
function-pointer local. -/
noncomputable def reifyRawBodyV2 : Body := {
  argumentCount := 1
  locals := [.unit, .rawPtr .shared (.int .i8 false), .fnPtr 0]
  basicBlocks := [{
    statements := [
      .assign ⟨2, []⟩ (.reifyFnPtr 0 (.constant ⟨.fnDef 0, .zeroSized⟩) (.fnPtr 0))
    ]
    terminator := .return_
  }]
  isUnsafe := true
  identity := "guard_mutation::reify_raw_v2"
}

/-- Guard `boundary_v2_reify_fn_ptr_is_prov_source`: `Rvalue.reifyFnPtr`
produces a pointer with reserved symbolic provenance `some 0`, so a raw-pointer
body containing it must refute `BodyVerifiedV2`. -/
theorem refute_boundary_v2_reify_fn_ptr_is_prov_source :
    ¬ BodyVerifiedV2 (singleBodyProgV2 reifyRawBodyV2) 0 reifyRawBodyV2
      (fun _ => False) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Profile v2 raw-pointer body that transmutes its raw-pointer parameter into
a function pointer, which would carry the parameter's data provenance. -/
noncomputable def transmuteToFnRawBodyV2 : Body := {
  argumentCount := 1
  locals := [.unit, .rawPtr .shared (.int .i8 false), .fnPtr 0]
  basicBlocks := [{
    statements := [
      .assign ⟨2, []⟩ (.cast .transmute (.copy ⟨1, []⟩) (.fnPtr 0))
    ]
    terminator := .return_
  }]
  isUnsafe := true
  identity := "guard_mutation::transmute_to_fn_raw_v2"
}

/-- Guard `boundary_v2_transmute_to_fn_ptr_is_prov_source`: a `transmute` into
a type containing a function pointer copies the source bytes' provenance into
the function pointer, so a raw-pointer body containing it must refute
`BodyVerifiedV2`. -/
theorem refute_boundary_v2_transmute_to_fn_ptr_is_prov_source :
    ¬ BodyVerifiedV2 (singleBodyProgV2 transmuteToFnRawBodyV2) 0
      transmuteToFnRawBodyV2 (fun _ => False) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Profile v2 body of a function that returns its `usize` argument as a
function pointer, which it reads through a raw pointer. -/
noncomputable def returnedFnRawBodyV2 : Body := {
  argumentCount := 1
  locals := [.fnPtr 0, .int .isize false, .rawPtr .shared (.int .isize false),
    .rawPtr .shared (.fnPtr 0)]
  basicBlocks := [{
    statements := [
      .assign ⟨2, []⟩ (.addressOf .shared ⟨1, []⟩),
      .assign ⟨3, []⟩
        (.cast .ptrToPtr (.copy ⟨2, []⟩) (.rawPtr .shared (.fnPtr 0))),
      .assign ⟨0, []⟩ (.use (.copy ⟨3, [.deref]⟩))
    ]
    terminator := .return_
  }]
  isUnsafe := false
  identity := "guard_mutation::returned_fn_raw_v2"
}

/-- Guard `boundary_v2_rejects_returned_fn_ptr_and_raw_ptrs`: safe code could
call the function pointer, which need not point to a function. So the body must
refute `BodyVerifiedV2`. -/
theorem refute_boundary_v2_rejects_returned_fn_ptr_and_raw_ptrs :
    ¬ BodyVerifiedV2 (singleBodyProgV2 returnedFnRawBodyV2) 0
      returnedFnRawBodyV2 (fun _ => False) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Anti-overreach canary: a raw-pointer body whose function pointers can only
come from integer bits (an integer parameter, a raw pointer to a function
pointer, and a function-pointer local, with no reification, function-pointer
constant, function-pointer parameter, call, or transmute) stays admitted. -/
theorem positive_boundary_v2_raw_fn_ptr_bits_body_admitted :
    BodyStaticAdmittedV2
      (singleBodyProgV2 {
        argumentCount := 1
        locals := [.int .isize false, .int .isize false,
          .rawPtr .mut (.fnPtr 0), .fnPtr 0]
        basicBlocks := [{ statements := [], terminator := .return_ }]
        isUnsafe := true
        identity := "guard_mutation::raw_fn_ptr_bits_v2" })
      { argumentCount := 1
        locals := [.int .isize false, .int .isize false,
          .rawPtr .mut (.fnPtr 0), .fnPtr 0]
        basicBlocks := [{ statements := [], terminator := .return_ }]
        isUnsafe := true
        identity := "guard_mutation::raw_fn_ptr_bits_v2" } = true :=
  rfl

/-- Profile v2 safe body under `--panic abort` that aborts unconditionally via
a failing `.divByZero` assert. -/
noncomputable def abortSafeBodyV2 : Body := {
  argumentCount := 0
  locals := [.unit]
  basicBlocks := [{
    statements := []
    terminator :=
      .assert (.constant ⟨.bool, .scalar (BitVec.ofNat 128 0)⟩) true
        .divByZero 0 .unreachable
  }]
  isUnsafe := false
  identity := "guard_mutation::abort_safe_v2"
}

/-- Profile v2 `--panic abort` program wrapping `abortSafeBodyV2`. -/
noncomputable def abortSafeProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  panicStrategy := .abort
  hasLocalPanicHandler := false
  bodies := [abortSafeBodyV2]
}

/-- Guard `boundary_v2_effect_mask_allow_abort_default`: `EffectMaskV2` defaults
`allowAbort` to `false`. -/
theorem refute_boundary_v2_effect_mask_allow_abort_default :
    ({} : EffectMaskV2).allowAbort = false :=
  rfl

/-- Guard `boundary_v2_safe_contract_allow_abort_default`: `SafeContractV2`
defaults `effects.allowAbort` to `false`, rejecting aborting paths even when
`postAbort := True`. -/
theorem refute_boundary_v2_safe_contract_allow_abort_default :
    ¬ BodySatisfiesSafeContractV2 abortSafeProgV2 0 abortSafeBodyV2
      { postAbort := fun _ _ => True } :=
  fun hSat =>
    Bool.noConfusion
      ((hSat.2.2 queryEmpty ⟨rfl, rfl, rfl, rfl, rfl⟩ trivial).2
        (.aborted queryEmpty.callerMem) ⟨_, ReachesV2.refl _, ⟨0, rfl, rfl⟩⟩).1

/-- Guard `boundary_v2_safe_contract_post_abort_default`: `SafeContractV2`
defaults `postAbort` to `False`, rejecting aborting paths even when
`allowAbort := true`. -/
theorem refute_boundary_v2_safe_contract_post_abort_default :
    ¬ BodySatisfiesSafeContractV2 abortSafeProgV2 0 abortSafeBodyV2
      { effects := { allowAbort := true } } :=
  fun hSat =>
    ((hSat.2.2 queryEmpty ⟨rfl, rfl, rfl, rfl, rfl⟩ trivial).2
      (.aborted queryEmpty.callerMem) ⟨_, ReachesV2.refl _, ⟨0, rfl, rfl⟩⟩).2

/-- Guard `boundary_v2_effect_mask_no_unwind_default`: `EffectMaskV2` defaults
`noUnwind` to `true`. -/
theorem refute_boundary_v2_effect_mask_no_unwind_default :
    ({} : EffectMaskV2).noUnwind = true :=
  rfl

/-- Guard `boundary_v2_safe_contract_post_unwind_default`: `SafeContractV2`
defaults `postUnwind` to `False`, rejecting unwinding paths even when
`noUnwind := false`. -/
theorem refute_boundary_v2_safe_contract_post_unwind_default :
    ¬ ({ effects := { noUnwind := false } } : SafeContractV2).post
      queryEmpty (.unwound queryEmpty.callerMem) :=
  fun h => h.2

/-- Guard `boundary_v2_safe_contract_unwound_gate`: `SafeContractV2.post`
rejects `.unwound` outcomes when `effects.noUnwind = true` even when
`postUnwind := True`. -/
theorem refute_boundary_v2_safe_contract_unwound_gate :
    ¬ ({ postUnwind := fun _ _ => True } : SafeContractV2).post
      queryEmpty (.unwound queryEmpty.callerMem) :=
  fun h => Bool.noConfusion h.1

/-- Profile v2 body where parameter `_2` (`2 <= argumentCount`) is written by
`.fakeAddressOf` and read by `.ptrMetadata`, which `isFakePtrMetadataLocalV2`
must reject because caller parameters are never synthetic temporaries. -/
noncomputable def fakeMetaArgBodyV2 : Body := {
  argumentCount := 2
  locals := [
    .int .isize false,
    .ref .mut (.slice (.int .i8 false)),
    .rawPtr .shared (.slice (.int .i8 false))
  ]
  basicBlocks := [{
    statements := [
      .assign ⟨2, []⟩ (.fakeAddressOf ⟨1, [.deref]⟩),
      .assign ⟨0, []⟩ (.unaryOp .ptrMetadata (.move ⟨2, []⟩))
    ]
    terminator := .return_
  }]
  isUnsafe := false
  identity := "guard_mutation::fake_meta_arg_v2"
}

/-- Profile v2 program wrapping `fakeMetaArgBodyV2`. -/
noncomputable def fakeMetaArgProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [fakeMetaArgBodyV2]
}

/-- Guard `boundary_v2_fake_ptr_metadata_forbids_arg_or_ret`: caller parameters
cannot qualify as `isFakePtrMetadataLocalV2` temporaries. -/
theorem refute_boundary_v2_fake_ptr_metadata_forbids_arg_or_ret :
    ¬ BodyVerifiedV2 fakeMetaArgProgV2 0 fakeMetaArgBodyV2 (fun _ => False) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Profile v2 body with a reference parameter `_1` and an unused non-argument
`*const [u8]` local `_2` (`2 > argumentCount`) without any `.fakeAddressOf`
assignment, which must still be rejected as mixed ref + raw-pointer locals. -/
noncomputable def unusedRawLocalWithRefBodyV2 : Body := {
  argumentCount := 1
  locals := [
    .unit,
    .ref .mut (.slice (.int .i8 false)),
    .rawPtr .shared (.slice (.int .i8 false))
  ]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  isUnsafe := false
  identity := "guard_mutation::unused_raw_with_ref_v2"
}

/-- Profile v2 program wrapping `unusedRawLocalWithRefBodyV2`. -/
noncomputable def unusedRawLocalWithRefProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [unusedRawLocalWithRefBodyV2]
}

/-- Guard `boundary_v2_fake_ptr_metadata_requires_fake_assign`: an unused
non-argument `*const` local without `.fakeAddressOf` must not bypass
`bodyMixesRefsAndRawPtrsV2`. -/
theorem refute_boundary_v2_fake_ptr_metadata_requires_fake_assign :
    ¬ BodyVerifiedV2 unusedRawLocalWithRefProgV2 0
      unusedRawLocalWithRefBodyV2 (fun _ => False) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Profile v2 body without references whose local `_1 : *const [Vec<u8>]` is
not the result of a `.fakeAddressOf`. -/
noncomputable def handleSlicePtrBodyV2 : Body := {
  argumentCount := 0
  locals := [.unit, .rawPtr .shared (.slice (.vec (.int .i8 false)))]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  isUnsafe := false
  identity := "guard_mutation::handle_slice_ptr_v2"
}

/-- Guard `boundary_v2_handle_slice_ptr_fake_only`: only a bounds check may hold
a raw pointer to a slice of `Vec`s, whether the body is an entry, a callee, or
an external function that takes one. -/
theorem refute_boundary_v2_handle_slice_ptr_fake_only :
    let prog (body : Body) (version : Nat) : Program :=
      { scope := .unit, pointerWidthBits := 64, mirProfileVersion := version
        bodies := [body] }
    let stub : Body := { handleSlicePtrBodyV2 with
      argumentCount := 1, basicBlocks := [], isUnsafe := true
      isExternal := true }
    BodyStaticAdmittedV2 (prog handleSlicePtrBodyV2 2) handleSlicePtrBodyV2 =
        false ∧
      bodyCallAdmittedV2 handleSlicePtrBodyV2 = false ∧
      StubBodyStaticAdmittedV2 (prog stub 2) stub = false ∧
      -- `bodyMixesHeapHandleAndRawPtrTb` refuses them under Tree Borrows.
      BodyStaticAdmittedTb (prog handleSlicePtrBodyV2 3) handleSlicePtrBodyV2 =
        false ∧
      bodyCallAdmittedTb handleSlicePtrBodyV2 = false ∧
      StubBodyStaticAdmittedTb (prog stub 3) stub = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Profile v2 body that assigns `.fakeAddressOf` to `_2` and then dereferences
`*_2` instead of passing `_2` exclusively to `.unaryOp .ptrMetadata`. -/
noncomputable def derefFakeMetaBodyV2 : Body := {
  argumentCount := 1
  locals := [
    .int .i8 false,
    .ref .mut (.int .i8 false),
    .rawPtr .shared (.int .i8 false)
  ]
  basicBlocks := [{
    statements := [
      .assign ⟨2, []⟩ (.fakeAddressOf ⟨1, [.deref]⟩),
      .assign ⟨0, []⟩ (.use (.copy ⟨2, [.deref]⟩))
    ]
    terminator := .return_
  }]
  isUnsafe := false
  identity := "guard_mutation::deref_fake_meta_v2"
}

/-- Profile v2 program wrapping `derefFakeMetaBodyV2`. -/
noncomputable def derefFakeMetaProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [derefFakeMetaBodyV2]
}

/-- Guard `boundary_v2_fake_ptr_metadata_forbids_non_metadata_use`: reading or
dereferencing a `.fakeAddressOf` local outside `.unaryOp .ptrMetadata` must
refute `BodyVerifiedV2`. -/
theorem refute_boundary_v2_fake_ptr_metadata_forbids_non_metadata_use :
    ¬ BodyVerifiedV2 derefFakeMetaProgV2 0 derefFakeMetaBodyV2
      (fun _ => False) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Raw-pointer-only Profile v2 body (`tyListHasRefV2 = false`) that assigns
`.fakeAddressOf` to `_2` and copies `_2` into `_0` without `PtrMetadata`-only
discipline. -/
noncomputable def rawOnlyEscapedFakeMetaBodyV2 : Body := {
  argumentCount := 1
  locals := [
    .rawPtr .shared (.int .i8 false),
    .rawPtr .shared (.int .i8 false),
    .rawPtr .shared (.int .i8 false)
  ]
  basicBlocks := [{
    statements := [
      .assign ⟨2, []⟩ (.fakeAddressOf ⟨1, [.deref]⟩),
      .assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))
    ]
    terminator := .return_
  }]
  isUnsafe := true
  identity := "guard_mutation::raw_only_escaped_fake_meta_v2"
}

/-- Profile v2 program wrapping `rawOnlyEscapedFakeMetaBodyV2`. -/
noncomputable def rawOnlyEscapedFakeMetaProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [rawOnlyEscapedFakeMetaBodyV2]
}

/-- Guard `boundary_v2_body_fake_address_of_valid`: `BodyStaticAdmittedV2` must
reject non-metadata `.fakeAddressOf` uses even in raw-pointer-only bodies. -/
theorem refute_boundary_v2_body_fake_address_of_valid :
    ¬ BodyVerifiedV2 rawOnlyEscapedFakeMetaProgV2 0
      rawOnlyEscapedFakeMetaBodyV2 (fun _ => False) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Profile v2 body where `.fakeAddressOf` references its own local `_2`
(`src.localId == dstId`), which `fakeAddressOfTypesMatchV2` must reject. -/
noncomputable def selfAssignFakeMetaBodyV2 : Body := {
  argumentCount := 1
  locals := [
    .int .isize false,
    .ref .mut (.slice (.int .i8 false)),
    .rawPtr .shared (.slice (.int .i8 false))
  ]
  basicBlocks := [{
    statements := [
      .assign ⟨2, []⟩ (.fakeAddressOf ⟨2, [.deref]⟩),
      .assign ⟨0, []⟩ (.unaryOp .ptrMetadata (.move ⟨2, []⟩))
    ]
    terminator := .return_
  }]
  isUnsafe := false
  identity := "guard_mutation::self_assign_fake_meta_v2"
}

/-- Profile v2 program wrapping `selfAssignFakeMetaBodyV2`. -/
noncomputable def selfAssignFakeMetaProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [selfAssignFakeMetaBodyV2]
}

/-- Guard `boundary_v2_fake_ptr_metadata_forbids_self_assign`:
`fakeAddressOfTypesMatchV2` rejects self-referential `.fakeAddressOf (*_lid)`
assignments into `_lid`. -/
theorem refute_boundary_v2_fake_ptr_metadata_forbids_self_assign :
    ¬ BodyVerifiedV2 selfAssignFakeMetaProgV2 0 selfAssignFakeMetaBodyV2
      (fun _ => False) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Profile v2 body with an overflow-pair pointee `(u8, bool)` on
`.fakeAddressOf`, exercising `fakeAddressOfTypesMatchV2`'s `!isOverflowPairTy`
defense-in-depth conjunct directly via `isFakePtrMetadataLocalV2`. -/
noncomputable def overflowPairFakeMetaBodyV2 : Body := {
  argumentCount := 1
  locals := [
    .unit,
    .ref .mut (.tuple [.int .i8 false, .bool]),
    .rawPtr .shared (.tuple [.int .i8 false, .bool])
  ]
  basicBlocks := [{
    statements := [
      .assign ⟨2, []⟩ (.fakeAddressOf ⟨1, [.deref]⟩),
      .assign ⟨0, []⟩ (.unaryOp .ptrMetadata (.move ⟨2, []⟩))
    ]
    terminator := .return_
  }]
  isUnsafe := false
  identity := "guard_mutation::overflow_pair_fake_meta_v2"
}

/-- Guard `boundary_v2_fake_ptr_metadata_forbids_overflow_pair`:
`fakeAddressOfTypesMatchV2` rejects overflow-pair pointees `(int, bool)`. -/
theorem refute_boundary_v2_fake_ptr_metadata_forbids_overflow_pair :
    isFakePtrMetadataLocalV2 overflowPairFakeMetaBodyV2 2 = false :=
  rfl

/-- Profile v2 body where `.fakeAddressOf (*_1)` from `&mut u8` assigns into
a mismatched `*const u16` destination `_2`. -/
noncomputable def mismatchedPointeeFakeMetaBodyV2 : Body := {
  argumentCount := 1
  locals := [
    .unit,
    .ref .mut (.int .i8 false),
    .rawPtr .shared (.int .i16 false)
  ]
  basicBlocks := [{
    statements := [
      .assign ⟨2, []⟩ (.fakeAddressOf ⟨1, [.deref]⟩),
      .assign ⟨0, []⟩ (.unaryOp .ptrMetadata (.move ⟨2, []⟩))
    ]
    terminator := .return_
  }]
  isUnsafe := false
  identity := "guard_mutation::mismatched_pointee_fake_meta_v2"
}

/-- Profile v2 program wrapping `mismatchedPointeeFakeMetaBodyV2`. -/
noncomputable def mismatchedPointeeFakeMetaProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [mismatchedPointeeFakeMetaBodyV2]
}

/-- Guard `boundary_v2_fake_ptr_metadata_requires_matching_pointee`:
`fakeAddressOfTypesMatchV2` requires the destination `*const T` pointee type to
match the base place's pointee type. -/
theorem refute_boundary_v2_fake_ptr_metadata_requires_matching_pointee :
    ¬ BodyVerifiedV2 mismatchedPointeeFakeMetaProgV2 0
      mismatchedPointeeFakeMetaBodyV2 (fun _ => False) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Profile v2 body with both an unprojected `.fakeAddressOf` assignment to `_2`
and a projected assignment `(*_2) = .fakeAddressOf (*_1)`, exercising
`stmtRespectsFakePtrMetadataLocalV2`'s `dst.projection.isEmpty` conjunct in
isolation from `bodyFakeAddressOfValidV2`. -/
noncomputable def projectedDstFakeMetaBodyV2 : Body := {
  argumentCount := 1
  locals := [
    .int .isize false,
    .ref .mut (.slice (.int .i8 false)),
    .rawPtr .shared (.slice (.int .i8 false))
  ]
  basicBlocks := [{
    statements := [
      .assign ⟨2, []⟩ (.fakeAddressOf ⟨1, [.deref]⟩),
      .assign ⟨2, [.deref]⟩ (.fakeAddressOf ⟨1, [.deref]⟩),
      .assign ⟨0, []⟩ (.unaryOp .ptrMetadata (.move ⟨2, []⟩))
    ]
    terminator := .return_
  }]
  isUnsafe := false
  identity := "guard_mutation::projected_dst_fake_meta_v2"
}

/-- Guard `boundary_v2_fake_ptr_metadata_forbids_projected_dst`:
`stmtRespectsFakePtrMetadataLocalV2` rejects projected writes through `_lid`,
so `bodyHasRawPtrLocalV2` keeps classifying `_2` as a non-fake raw pointer. -/
theorem refute_boundary_v2_fake_ptr_metadata_forbids_projected_dst :
    isFakePtrMetadataLocalV2 projectedDstFakeMetaBodyV2 2 = false :=
  rfl

/-- Profile v2 body where `.unaryOp .ptrMetadata` reads a projected place
`(*_2)` instead of unprojected `_2`. -/
noncomputable def projectedPtrMetaOpFakeMetaBodyV2 : Body := {
  argumentCount := 1
  locals := [
    .int .isize false,
    .ref .mut (.slice (.int .i8 false)),
    .rawPtr .shared (.slice (.int .i8 false))
  ]
  basicBlocks := [{
    statements := [
      .assign ⟨2, []⟩ (.fakeAddressOf ⟨1, [.deref]⟩),
      .assign ⟨0, []⟩ (.unaryOp .ptrMetadata (.move ⟨2, [.deref]⟩))
    ]
    terminator := .return_
  }]
  isUnsafe := false
  identity := "guard_mutation::projected_ptr_meta_op_fake_meta_v2"
}

/-- Profile v2 program wrapping `projectedPtrMetaOpFakeMetaBodyV2`. -/
noncomputable def projectedPtrMetaOpFakeMetaProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [projectedPtrMetaOpFakeMetaBodyV2]
}

/-- Guard `boundary_v2_fake_ptr_metadata_forbids_projected_ptr_meta_operand`:
`stmtRespectsFakePtrMetadataLocalV2` requires `.ptrMetadata` operands reading
a fake-metadata local to have an empty projection. -/
theorem refute_boundary_v2_fake_ptr_metadata_forbids_projected_ptr_meta_operand
    : ¬ BodyVerifiedV2 projectedPtrMetaOpFakeMetaProgV2 0
      projectedPtrMetaOpFakeMetaBodyV2 (fun _ => False) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Profile v2 body where a `.fakeAddressOf` local `_2` escapes through a
`TerminatorKind.coreCall` argument (`ptrAdd`), which `isFakePtrMetadataLocalV2`
must reject via `!terminatorMentionsLocalV2 lid bb.terminator`. -/
noncomputable def terminatorEscapeFakeMetaBodyV2 : Body := {
  argumentCount := 1
  locals := [
    .rawPtr .shared (.int .i8 false),
    .rawPtr .shared (.int .i8 false),
    .rawPtr .shared (.int .i8 false)
  ]
  basicBlocks := [
    {
      statements := [
        .assign ⟨2, []⟩ (.fakeAddressOf ⟨1, [.deref]⟩)
      ]
      terminator :=
        .coreCall (.ptrAdd .shared (.int .i8 false))
          [.copy ⟨2, []⟩, .constant ⟨.int .isize false, .scalar 0⟩]
          ⟨0, []⟩ (some 1) .unreachable
    },
    {
      statements := []
      terminator := .return_
    }
  ]
  isUnsafe := true
  identity := "guard_mutation::terminator_escape_fake_meta_v2"
}

/-- Profile v2 program wrapping `terminatorEscapeFakeMetaBodyV2`. -/
noncomputable def terminatorEscapeFakeMetaProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [terminatorEscapeFakeMetaBodyV2]
}

/-- Guard `boundary_v2_fake_ptr_metadata_forbids_terminator_use`:
`isFakePtrMetadataLocalV2` must reject fake-metadata locals referenced by any
terminator (such as `coreCall` arguments or destinations). -/
theorem refute_boundary_v2_fake_ptr_metadata_forbids_terminator_use :
    ¬ BodyVerifiedV2 terminatorEscapeFakeMetaProgV2 0
      terminatorEscapeFakeMetaBodyV2 (fun _ => False) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Anti-overreach canary: a safe `&mut [u8]` body using a metadata-only
`.fakeAddressOf` + `.ptrMetadata` temporary is admitted by
`BodyStaticAdmittedV2` and has `bodyHasRawPtrLocalV2 = false`. -/
noncomputable def validFakeMetaBodyV2 : Body := {
  argumentCount := 1
  locals := [
    .int .isize false,
    .ref .mut (.slice (.int .i8 false)),
    .rawPtr .shared (.slice (.int .i8 false))
  ]
  basicBlocks := [{
    statements := [
      .assign ⟨2, []⟩ (.fakeAddressOf ⟨1, [.deref]⟩),
      .assign ⟨0, []⟩ (.unaryOp .ptrMetadata (.move ⟨2, []⟩))
    ]
    terminator := .return_
  }]
  isUnsafe := false
  identity := "guard_mutation::valid_fake_meta_v2"
}

/-- Profile v2 program wrapping `validFakeMetaBodyV2`. -/
noncomputable def validFakeMetaProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [validFakeMetaBodyV2]
}

theorem positive_boundary_v2_admits_valid_fake_ptr_metadata :
    BodyStaticAdmittedV2 validFakeMetaProgV2 validFakeMetaBodyV2 = true ∧
      bodyHasRawPtrLocalV2 validFakeMetaBodyV2 = false :=
  ⟨rfl, rfl⟩

/-- Guard `boundary_satisfies_post_requires_wf`: a faulty program refutes
`SatisfiesPost` even when `post` is `True`. -/
theorem refute_boundary_satisfies_post_requires_wf :
    ¬ SatisfiesPost safeUnreachableProg queryEmpty (fun _ => True) :=
  fun hSat =>
    hSat.1.2 .undefined (reachesResult_of_execFault (fuel := 1) rfl)

/-- Guard `boundary_satisfies_post_enforces_post`: a well-formed program
returning `42u32` refutes `SatisfiesPost` for `out = returned(0u32)`. -/
theorem refute_boundary_satisfies_post_enforces_post :
    ¬ SatisfiesPost (mkConstRetProg u32Ty 42) queryEmpty
        (fun out => out = .returned ⟨u32Val 0, ⟨[]⟩⟩) :=
  fun hSat =>
    have hEq : TerminalOut.returned ⟨u32Val 42, ⟨[]⟩⟩ =
        TerminalOut.returned ⟨u32Val 0, ⟨[]⟩⟩ :=
      hSat.2 _ (behavior_of_execDone (fuel := 2) rfl)
    by cases hEq

/-- Valid uninhabited (`MirTy.never`) parameter body used to isolate individual
`BodyStaticAdmitted` conjuncts. -/
noncomputable def okNeverBody : Body := {
  argumentCount := 1
  locals := [.unit, .never]
  basicBlocks := [{ statements := [], terminator := .unreachable }]
  isUnsafe := false
  identity := "guard_mutation::ok_never"
}

/-- Helper wrapping a single body into a `Program` with configurable metadata.
-/
noncomputable def mkBoundaryProg (body : Body) (ptrBits : Nat := 64)
    (profVer : Nat := 1) (sc : VerificationScope := .unit) : Program := {
  scope := sc
  pointerWidthBits := ptrBits
  mirProfileVersion := profVer
  bodies := [body]
}

/-- Guard `boundary_static_admitted_pointer_width`: `BodyStaticAdmitted`
rejects 32-bit `pointerWidthBits` even on an uninhabited `never`-arg body. -/
theorem refute_boundary_static_admitted_pointer_width :
    ¬ BodyVerified (mkBoundaryProg okNeverBody (ptrBits := 32)) 0 okNeverBody
        (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Guard `boundary_static_admitted_profile_v1`: `BodyStaticAdmitted` rejects
`mirProfileVersion = 2` even on an uninhabited `never`-arg body. -/
theorem refute_boundary_static_admitted_profile_v1 :
    ¬ BodyVerified (mkBoundaryProg okNeverBody (profVer := 2)) 0 okNeverBody
        (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Uninhabited `never`-arg body with an empty `identity := ""`. -/
noncomputable def emptyIdNeverBody : Body :=
  { okNeverBody with identity := "" }

/-- Guard `boundary_static_admitted_nonempty_identity`: `BodyStaticAdmitted`
rejects empty `body.identity` even on an uninhabited `never`-arg body. -/
theorem refute_boundary_static_admitted_nonempty_identity :
    ¬ BodyVerified (mkBoundaryProg emptyIdNeverBody) 0 emptyIdNeverBody
        (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Uninhabited `never`-arg body with zero basic blocks. -/
noncomputable def emptyBlocksNeverBody : Body :=
  { okNeverBody with basicBlocks := [] }

/-- Guard `boundary_static_admitted_nonempty_blocks`: `BodyStaticAdmitted`
rejects empty `basicBlocks` even on an uninhabited `never`-arg body. -/
theorem refute_boundary_static_admitted_nonempty_blocks :
    ¬ BodyVerified (mkBoundaryProg emptyBlocksNeverBody) 0 emptyBlocksNeverBody
        (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Uninhabited `never`-arg body with `argumentCount = 2 ≥ locals.length`. -/
noncomputable def badArgCountNeverBody : Body :=
  { okNeverBody with argumentCount := 2 }

/-- Guard `boundary_static_admitted_arg_count_bound`: `BodyStaticAdmitted`
rejects `argumentCount ≥ locals.length` on an uninhabited `never`-arg body. -/
theorem refute_boundary_static_admitted_arg_count_bound :
    ¬ BodyVerified (mkBoundaryProg badArgCountNeverBody) 0 badArgCountNeverBody
        (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Guard `boundary_static_admitted_storage_bounds`: `BodyStaticAdmitted`
rejects out-of-bounds `StorageLive` on an uninhabited `never`-arg body. -/
theorem refute_boundary_static_admitted_storage_bounds :
    ¬ BodyVerified badNeverProg 0 badNeverBody (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Uninhabited `never`-arg body with an ill-typed `Discriminant` assignment.
-/
noncomputable def badDiscrNeverBody : Body := {
  argumentCount := 1
  locals := [u8Ty, .never, .ordering]
  basicBlocks := [{
    statements := [.assign ⟨0, []⟩ (.discriminant ⟨2, []⟩)]
    terminator := .unreachable
  }]
  isUnsafe := false
  identity := "guard_mutation::bad_discr_never"
}

/-- Guard `boundary_static_admitted_discr_types`: `BodyStaticAdmitted` rejects
ill-typed `Discriminant` destinations on an uninhabited `never`-arg body. -/
theorem refute_boundary_static_admitted_discr_types :
    ¬ BodyVerified (mkBoundaryProg badDiscrNeverBody) 0 badDiscrNeverBody
        (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Uninhabited `never`-arg body with an ill-typed `Cast(IntToInt)` assignment.
-/
noncomputable def badCastNeverBody : Body := {
  argumentCount := 1
  locals := [u8Ty, .never, u32Ty]
  basicBlocks := [{
    statements := [.assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) u32Ty)]
    terminator := .unreachable
  }]
  isUnsafe := false
  identity := "guard_mutation::bad_cast_never"
}

/-- Guard `boundary_static_admitted_cast_types`: `BodyStaticAdmitted` rejects
ill-typed `Cast` destinations on an uninhabited `never`-arg body. -/
theorem refute_boundary_static_admitted_cast_types :
    ¬ BodyVerified (mkBoundaryProg badCastNeverBody) 0 badCastNeverBody
        (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Uninhabited `never`-arg body carrying an unsupported `.ref` local. -/
noncomputable def badLocalTyNeverBody : Body := {
  argumentCount := 1
  locals := [.unit, .never, .ref .shared u32Ty]
  basicBlocks := [{ statements := [], terminator := .unreachable }]
  isUnsafe := false
  identity := "guard_mutation::bad_local_never"
}

/-- Guard `boundary_static_admitted_local_types`: `BodyStaticAdmitted` rejects
unsupported local types on an uninhabited `never`-arg body. -/
theorem refute_boundary_static_admitted_local_types :
    ¬ BodyVerified (mkBoundaryProg badLocalTyNeverBody) 0 badLocalTyNeverBody
        (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Guard `boundary_body_verified_binds_body`: `BodyVerified` refuses a
mismatched `body` stub (`okNeverBody`) that disagrees with `p.bodies[0]`
(`safeUnreachableBody`). -/
theorem refute_boundary_body_verified_binds_body :
    ¬ BodyVerified safeUnreachableProg 0 okNeverBody (fun _ => True) :=
  fun hVer => by cases hVer.1

/-- Minimal valid 0-arg unit-returning body with identity `ident`. -/
noncomputable def mkOkUnitBody (ident : String) : Body := {
  argumentCount := 0
  locals := [.unit]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  isUnsafe := false
  identity := ident
}

/-- Default trivial `Specs`. -/
noncomputable def trivialSpecs : Specs :=
  ⟨fun _ _ => True, fun _ => True⟩

/-- Program whose `entryDefId` (`1`) is out of bounds for 1 body. -/
noncomputable def badEntryDefIdProg : Program := {
  scope := .unit
  entryDefId := 1
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [mkOkUnitBody "guard_mutation::ok_only"]
}

/-- Guard `boundary_program_verified_entry_in_bounds`: `ProgramVerified`
rejects out-of-bounds `entryDefId`. -/
theorem refute_boundary_program_verified_entry_in_bounds :
    ¬ ProgramVerified badEntryDefIdProg trivialSpecs :=
  fun hVer => Bool.noConfusion hVer.2.2.2.1

/-- Program with two valid bodies sharing the same `identity`. -/
noncomputable def dupIdProg : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [
    mkOkUnitBody "guard_mutation::dup",
    mkOkUnitBody "guard_mutation::dup"
  ]
}

/-- Guard `boundary_program_verified_unique_identities`: `ProgramVerified`
rejects programs containing duplicate body identities. -/
theorem refute_boundary_program_verified_unique_identities :
    ¬ ProgramVerified dupIdProg trivialSpecs :=
  fun hVer => Bool.noConfusion hVer.2.2.2.2.1

/-- Two-body program where body `0` is valid and body `1` faults with
`.unreachable`. -/
noncomputable def twoBodySecondBadProg : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [
    mkOkUnitBody "guard_mutation::ok_0",
    safeUnreachableBody
  ]
}

/-- Guard `boundary_program_verified_checks_all_bodies`: `ProgramVerified`
verifies every body in `p.bodies`, not only `entryDefId = 0`. -/
theorem refute_boundary_program_verified_checks_all_bodies :
    ¬ ProgramVerified twoBodySecondBadProg trivialSpecs :=
  fun hVer =>
    have hBody1 : BodyVerified twoBodySecondBadProg 1 safeUnreachableBody
        (fun _ => True) :=
      hVer.2.2.2.2.2.1 1 safeUnreachableBody rfl
    have hWf : WellFormed (entryProgForBody twoBodySecondBadProg 1)
        { args := [] } :=
      hBody1.2.2 [] rfl (fun _ => trivial)
    hWf.2 .undefined (reachesResult_of_execFault (fuel := 1) rfl)

/-- Valid 1-body unit-scoped program. -/
noncomputable def okUnitScopeProg : Program :=
  mkBoundaryProg (mkOkUnitBody "guard_mutation::ok_unit") (sc := .unit)

/-- Valid 1-body crate-scoped program. -/
noncomputable def okCrateScopeProg : Program :=
  mkBoundaryProg (mkOkUnitBody "guard_mutation::ok_crate") (sc := .crate)

/-- Guard `boundary_program_verified_checks_property`: `ProgramVerified`
enforces `specs.property p`. -/
theorem refute_boundary_program_verified_checks_property :
    ¬ ProgramVerified okUnitScopeProg ⟨fun _ _ => True, fun _ => False⟩ :=
  fun hVer => hVer.2.2.2.2.2.2

/-- Guard `boundary_crate_theorem_requires_crate_scope`: `CrateTheorem` rejects
a `.unit`-scoped capture. -/
theorem refute_boundary_crate_theorem_requires_crate_scope :
    ¬ CrateTheorem ⟨okUnitScopeProg, trivialSpecs⟩ :=
  fun hCrate => by cases hCrate.1

/-- Guard `boundary_unit_theorem_requires_unit_scope`: `UnitTheorem` rejects a
`.crate`-scoped capture. -/
theorem refute_boundary_unit_theorem_requires_unit_scope :
    ¬ UnitTheorem ⟨okCrateScopeProg, trivialSpecs⟩ :=
  fun hUnit => by cases hUnit.1

/-- Profile v2 body that returns a `&&u32`, which must fail
`BodyStaticAdmittedV2` (`bodyReturnsNestedRefV2`). -/
noncomputable def nestedRefSigBodyV2 : Body := {
  argumentCount := 0
  locals := [.ref .shared (.ref .shared (.int .i32 false))]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  isUnsafe := true
  identity := "guard_mutation::nested_ref_sig_v2"
}

/-- Profile v2 program wrapping `nestedRefSigBodyV2`. -/
noncomputable def nestedRefSigProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [nestedRefSigBodyV2]
}

/-- Guard `boundary_v2_rejects_nested_ref_signature`: nothing checks the inner
reference of a returned `&&u32`, so a body that returns one must refute
`BodyVerifiedV2`. -/
theorem refute_boundary_v2_rejects_nested_ref_signature :
    ¬ BodyVerifiedV2 nestedRefSigProgV2 0 nestedRefSigBodyV2 (fun _ => False) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- A padding-free stand-in for `MemoryId`, a `struct Node` with fields
`tag: u64`, `id: u64`, and `parent: Option<Box<Node>>` (layout id `7`), with
the given field offsets. -/
noncomputable def kRecTy (offs : List Nat) : MirTy :=
  .recAdt 7 (.struct_ ⟨7, 24, 3, offs⟩
    [.int .i64 false, .int .i64 false, .option (.box (.recSelf 7))])

/-- A Profile v2 body taking two `&Node` arguments. -/
noncomputable def kRecBodyV2 (t₁ t₂ : MirTy) : Body := {
  argumentCount := 2
  locals := [.unit, .ref .shared t₁, .ref .shared t₂]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  identity := "guard_mutation::rec_tys_v2"
}

/-- The Profile v2 program wrapping `kRecBodyV2 t₁ t₂`. -/
noncomputable def kRecProgV2 (t₁ t₂ : MirTy) : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [kRecBodyV2 t₁ t₂]
}

/-- Guard `boundary_v2_rec_tys_admitted`: a program whose recursive binder `7`
has two different definitions (here, different field offsets) refutes
`BodyVerifiedV2`. -/
theorem refute_boundary_v2_rec_tys_admitted :
    ¬ BodyVerifiedV2 (kRecProgV2 (kRecTy [16, 0, 8]) (kRecTy [0, 16, 8])) 0
        (kRecBodyV2 (kRecTy [16, 0, 8]) (kRecTy [0, 16, 8])) (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Anti-overreach canary: with one definition the same body is admitted. -/
theorem positive_boundary_v2_rec_tys_admitted :
    BodyStaticAdmittedV2 (kRecProgV2 (kRecTy [16, 0, 8]) (kRecTy [16, 0, 8]))
        (kRecBodyV2 (kRecTy [16, 0, 8]) (kRecTy [16, 0, 8])) = true :=
  rfl

/-- A Profile v2 body that requires `feature` on entry and then runs the core
call `op`, if any, and returns. -/
noncomputable def machineBodyV2 (feature : X86Requirement)
    (op : Option CoreCallOp) : Body := {
  argumentCount := 0
  locals := [.unit, .bool]
  basicBlocks := [
    { statements := []
      terminator := match op with
        | some op => .coreCall op [] ⟨1, []⟩ (some 1) .continue_
        | none => .goto 1 },
    { statements := [], terminator := .return_ }]
  identity := "guard_mutation::machine_v2"
  targetFeature := feature
}

/-- The Profile v2 program for `target` that wraps `machineBodyV2`. -/
noncomputable def machineProgV2 (target : CaptureTarget)
    (feature : X86Requirement) (op : Option CoreCallOp) : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [machineBodyV2 feature op]
  target := target
}

/-- The AVX2 detector on a CPU that has AVX2. -/
def detectAvx2 : CoreCallOp := .x86Detect .avx2 true

/-- Every x86 vector intrinsic of `CoreCallOp`. -/
def x86Intrinsics : List CoreCallOp :=
  let ty := .simd (.int .i64 true) 4 5
  [.x86MulEpu32 ty, .x86Set1Epi32 ty, .x86SetEpi64 ty, .x86SrliEpi64 ty 1,
    .x86SlliEpi64 ty 1, .x86ShuffleEpi32 ty 1, .x86 .bextr2U32]

/-- Guard `boundary_v2_target_machine_admitted`: an `aarch64` program that
queries an x86 CPU refutes `BodyVerifiedV2`. -/
theorem refute_boundary_v2_target_machine_admitted :
    ¬ BodyVerifiedV2
        (machineProgV2 .aarch64UnknownLinuxGnu .avx2 (some detectAvx2)) 0
        (machineBodyV2 .avx2 (some detectAvx2)) (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Guard `boundary_v2_target_machine_x86_feature`: an `aarch64` body that
requires an x86 feature on entry refutes `BodyVerifiedV2`. -/
theorem refute_boundary_v2_target_machine_x86_feature :
    ¬ BodyVerifiedV2 (machineProgV2 .aarch64UnknownLinuxGnu .avx2 none) 0
        (machineBodyV2 .avx2 none) (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Guard `boundary_v2_target_machine_x86_build_feature`: an `aarch64` program
that records an x86 build feature refutes `BodyVerifiedV2`. -/
theorem refute_boundary_v2_target_machine_x86_build_feature :
    ¬ BodyVerifiedV2
        { machineProgV2 .aarch64UnknownLinuxGnu .baseline none with
          targetFeature := .avx2 } 0
        (machineBodyV2 .baseline none) (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Guard `boundary_v2_target_machine_x86_detector`: a baseline `aarch64` body
that calls the x86 detector refutes `BodyVerifiedV2`. -/
theorem refute_boundary_v2_target_machine_x86_detector :
    ¬ BodyVerifiedV2
        (machineProgV2 .aarch64UnknownLinuxGnu .baseline (some detectAvx2)) 0
        (machineBodyV2 .baseline (some detectAvx2)) (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- Guard `boundary_v2_target_machine_x86_intrinsics`: no baseline `aarch64`
body that calls an x86 intrinsic passes the static admission that
`BodyVerifiedV2` requires. -/
theorem refute_boundary_v2_target_machine_x86_intrinsics :
    x86Intrinsics.any (fun op =>
      BodyStaticAdmittedV2
        (machineProgV2 .aarch64UnknownLinuxGnu .baseline (some op))
        (machineBodyV2 .baseline (some op))) = false :=
  rfl

/-- Anti-overreach canary: the `aarch64` program without x86 parts and every
one of these `x86_64` programs are admitted. -/
theorem positive_boundary_v2_target_machine_admitted :
    BodyStaticAdmittedV2 (machineProgV2 .aarch64UnknownLinuxGnu .baseline none)
        (machineBodyV2 .baseline none) = true ∧
      BodyStaticAdmittedV2 (machineProgV2 .x86_64UnknownLinuxGnu .avx2 none)
        (machineBodyV2 .avx2 none) = true ∧
      (detectAvx2 :: x86Intrinsics).all (fun op =>
        BodyStaticAdmittedV2
            (machineProgV2 .x86_64UnknownLinuxGnu .avx2 (some op))
            (machineBodyV2 .avx2 (some op)) &&
          BodyStaticAdmittedV2
            (machineProgV2 .x86_64UnknownLinuxGnu .baseline (some op))
            (machineBodyV2 .baseline (some op))) = true ∧
      BodyStaticAdmittedV2
        { machineProgV2 .x86_64UnknownLinuxGnu .baseline none with
          targetFeature := .avx2 }
        (machineBodyV2 .baseline none) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `boundary_v2_target_machine_byte_order` and
`boundary_v2_byte_order_admitted`: a program for a target of the other byte
order than the machine refutes `BodyVerifiedV2`, whichever of the two is
big-endian. -/
theorem refute_boundary_v2_target_machine_byte_order :
    let prog := fun target => machineProgV2 target .baseline none
    let body := machineBodyV2 .baseline none
    let verified := fun order target =>
      @BodyVerifiedV2 order lp64Layout (prog target) 0 body (fun _ => True)
    ¬ verified ⟨.little⟩ .aarch64BeUnknownLinuxGnu ∧
      ¬ verified ⟨.big⟩ .aarch64UnknownLinuxGnu ∧
      ¬ verified ⟨.big⟩ .x86_64UnknownLinuxGnu ∧
      @BodyStaticAdmittedV2 ⟨.big⟩ lp64Layout (prog .aarch64BeUnknownLinuxGnu) body =
        true :=
  ⟨fun h => Bool.noConfusion h.2.1, fun h => Bool.noConfusion h.2.1,
    fun h => Bool.noConfusion h.2.1, rfl⟩

/-- Guard `boundary_v2_target_machine_be_x86`: an `aarch64_be` program has no
x86 part either. -/
theorem refute_boundary_v2_target_machine_be_x86 :
    let target := CaptureTarget.aarch64BeUnknownLinuxGnu
    let admitted := @BodyStaticAdmittedV2 ⟨.big⟩ lp64Layout
    admitted (machineProgV2 target .avx2 none) (machineBodyV2 .avx2 none) =
        false ∧
      admitted { machineProgV2 target .baseline none with
          targetFeature := .avx2 } (machineBodyV2 .baseline none) = false ∧
      (detectAvx2 :: x86Intrinsics).any (fun op =>
        admitted (machineProgV2 target .baseline (some op))
          (machineBodyV2 .baseline (some op))) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `boundary_v2_target_layout_admitted`: at the default layout, which has
64-bit pointers, an `armv7` program refutes `BodyVerifiedV2` even if it states
64-bit pointers. The program that states its own width is admitted at the layout
of its target. -/
theorem refute_boundary_v2_target_layout_admitted :
    ¬ BodyVerifiedV2 (machineProgV2 .armv7UnknownLinuxGnueabihf .baseline none) 0
        (machineBodyV2 .baseline none) (fun _ => True) ∧
      @BodyStaticAdmittedV2 littleEndian arm32Layout
        { machineProgV2 .armv7UnknownLinuxGnueabihf .baseline none with
          pointerWidthBits := 32 }
        (machineBodyV2 .baseline none) = true :=
  ⟨fun hVer => Bool.noConfusion hVer.2.1, rfl⟩

/-- Guard `boundary_v2_target_layout_width`: a layout with 64-bit pointers and
the alignments of `armv7` does not admit an `armv7` program. -/
theorem refute_boundary_v2_target_layout_width :
    @BodyStaticAdmittedV2 littleEndian { arm32Layout with ptrWidth := .p64 }
        (machineProgV2 .armv7UnknownLinuxGnueabihf .baseline none)
        (machineBodyV2 .baseline none) = false :=
  rfl

/-- Guard `boundary_v2_target_layout_alignments`: a layout with 32-bit pointers
and the alignments of `x86_64` does not admit an `armv7` program. -/
theorem refute_boundary_v2_target_layout_alignments :
    @BodyStaticAdmittedV2 littleEndian { arm32Layout with aligns := lp64Layout.aligns }
        { machineProgV2 .armv7UnknownLinuxGnueabihf .baseline none with
          pointerWidthBits := 32 }
        (machineBodyV2 .baseline none) = false :=
  rfl

/-- Guard `boundary_v2_args_fit_target`: an empty slice at address `2^32` is no
argument on a target with 32-bit pointers. The address below it is one. -/
theorem refute_boundary_v2_args_fit_target :
    let body : Body :=
      { machineBodyV2 .baseline none with
        argumentCount := 1
        locals := [.unit, .ref .shared (.slice (.int .i8 false))] }
    let query := fun a => (⟨[.slicePtr ⟨none, a, .isize⟩ 0], ⟨[]⟩⟩ : Query)
    ¬ @ValidEntryArgsV2 littleEndian arm32Layout body (query 4294967296) ∧
      @ValidEntryArgsV2 littleEndian arm32Layout body (query 4294967295) :=
  ⟨fun h => Bool.noConfusion h.2.2.2.2.1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Guard `boundary_v2_target_machine_neon`: a body with a NEON call refutes
`BodyVerifiedV2` in an `x86_64` program. The same body is admitted in an
`aarch64` one. -/
theorem refute_boundary_v2_target_machine_neon :
    let vec := MirTy.simd (.int .i64 false) 2 4
    let body : Body :=
      { argumentCount := 1
        locals := [vec, vec]
        basicBlocks := [
          { statements := []
            terminator := .coreCall (.neonShlU64 1) [.copy ⟨1, []⟩] ⟨0, []⟩
              (some 1) .continue_ },
          { statements := [], terminator := .return_ }]
        identity := "guard_mutation::neon_shift" }
    let prog := fun target =>
      { machineProgV2 target .baseline none with bodies := [body] }
    ¬ BodyVerifiedV2 (prog .x86_64UnknownLinuxGnu) 0 body (fun _ => True) ∧
      BodyStaticAdmittedV2 (prog .aarch64UnknownLinuxGnu) body = true :=
  ⟨fun hVer => Bool.noConfusion hVer.2.1, rfl⟩

/-- The other `x86_64` targets. -/
def otherX8664Targets : List CaptureTarget :=
  [.x86_64UnknownLinuxMusl, .x86_64PcWindowsMsvc, .x86_64AppleDarwin]

/-- Anti-overreach canary: each of them admits what the GNU target admits, an
entry feature, a build feature, the detector and every intrinsic, and rejects
a NEON call. -/
theorem positive_boundary_v2_target_machine_other_x86_64 :
    otherX8664Targets.all (fun target =>
      BodyStaticAdmittedV2 (machineProgV2 target .avx2 none)
          (machineBodyV2 .avx2 none) &&
        BodyStaticAdmittedV2
          { machineProgV2 target .baseline none with targetFeature := .avx2 }
          (machineBodyV2 .baseline none) &&
        (detectAvx2 :: x86Intrinsics).all (fun op =>
          BodyStaticAdmittedV2 (machineProgV2 target .baseline (some op))
            (machineBodyV2 .baseline (some op))) &&
        !BodyStaticAdmittedV2 (machineProgV2 target .baseline (some .neonDetect))
          (machineBodyV2 .baseline (some .neonDetect))) = true :=
  rfl

/-- The targets that admit neither x86 nor NEON operations. -/
def plainTargets : List CaptureTarget :=
  [.riscv64gcUnknownLinuxGnu, .aarch64UnknownNoneSoftfloat,
   .armv7UnknownLinuxGnueabihf, .s390xUnknownLinuxGnu, .powerpcUnknownLinuxGnu,
   .thumbv6mNoneEabi, .wasm32UnknownUnknown, .msp430NoneElf]

/-- Static admission on the machine of the program's target, with the pointer
width of that target. -/
noncomputable def ownMachineAdmits (p : Program) (body : Body) : Bool :=
  @BodyStaticAdmittedV2 (targetByteOrder p.target) p.target.layoutProfile
    { p with pointerWidthBits := p.target.layoutProfile.ptrBits } body

/-- Guards `boundary_v2_target_machine_riscv64_x86`,
`boundary_v2_target_machine_riscv64_neon`,
`boundary_v2_target_machine_softfloat_x86`,
`boundary_v2_target_machine_softfloat_neon`,
`boundary_v2_target_machine_armv7_x86`, `boundary_v2_target_machine_armv7_neon`,
`boundary_v2_target_machine_s390x_x86`, `boundary_v2_target_machine_s390x_neon`,
`boundary_v2_target_machine_powerpc_x86`,
`boundary_v2_target_machine_powerpc_neon`,
`boundary_v2_target_machine_thumbv6m_x86`,
`boundary_v2_target_machine_thumbv6m_neon`,
`boundary_v2_target_machine_wasm32_x86`,
`boundary_v2_target_machine_wasm32_neon`,
`boundary_v2_target_machine_msp430_x86` and
`boundary_v2_target_machine_msp430_neon`: none of these targets passes the
static admission that `BodyVerifiedV2` requires with an x86 entry feature, an
x86 build feature, or a call of an x86 or NEON operation. -/
theorem refute_boundary_v2_target_machine_plain :
    plainTargets.any (fun target =>
      ownMachineAdmits (machineProgV2 target .avx2 none)
          (machineBodyV2 .avx2 none) ||
        ownMachineAdmits
          { machineProgV2 target .baseline none with targetFeature := .avx2 }
          (machineBodyV2 .baseline none) ||
        (.neonDetect :: detectAvx2 :: x86Intrinsics).any (fun op =>
          ownMachineAdmits (machineProgV2 target .baseline (some op))
            (machineBodyV2 .baseline (some op)))) = false :=
  rfl

/-- Anti-overreach canary: each of them admits a body without any of these. -/
theorem positive_boundary_v2_target_machine_plain :
    plainTargets.all (fun target =>
      ownMachineAdmits (machineProgV2 target .baseline none)
        (machineBodyV2 .baseline none)) = true :=
  rfl

/-- Whether static admission accepts `machineBodyV2 feature op` in a program for
`target` with 32-bit pointers and the layout `tp`. -/
noncomputable def machineAdmitted32 (tp : TargetLayoutProfile)
    (target : CaptureTarget) (feature : X86Requirement)
    (op : Option CoreCallOp) : Bool :=
  @BodyStaticAdmittedV2 littleEndian tp
    { machineProgV2 target feature op with pointerWidthBits := 32 }
    (machineBodyV2 feature op)

/-- Guard `boundary_v2_target_machine_i686`: an `i686` program may have an entry
feature, the detector and every intrinsic of x86, and no NEON call. -/
theorem refute_boundary_v2_target_machine_i686 :
    let admitted := machineAdmitted32 i686Layout .i686UnknownLinuxGnu
    admitted .avx2 none = true ∧
      (detectAvx2 :: x86Intrinsics).all
        (fun op => admitted .baseline (some op)) = true ∧
      admitted .baseline (some .neonDetect) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `boundary_v2_target_machine_x32`: the same holds for an x32 program.
-/
theorem refute_boundary_v2_target_machine_x32 :
    let admitted := machineAdmitted32 ilp32Layout .x86_64UnknownLinuxGnux32
    admitted .avx2 none = true ∧
      (detectAvx2 :: x86Intrinsics).all
        (fun op => admitted .baseline (some op)) = true ∧
      admitted .baseline (some .neonDetect) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `boundary_v2_target_machine_ilp32`: an ILP32 program may have a NEON
call, and no entry feature, detector or intrinsic of x86. -/
theorem refute_boundary_v2_target_machine_ilp32 :
    let admitted := machineAdmitted32 ilp32Layout .aarch64UnknownLinuxGnuIlp32
    admitted .baseline (some .neonDetect) = true ∧
      admitted .avx2 none = false ∧
      (detectAvx2 :: x86Intrinsics).all
        (fun op => !admitted .baseline (some op)) = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `boundary_v2_neon_detector_listed`,
`boundary_v2_neon_memory_listed`, `boundary_v2_neon_registers_listed`, and
`boundary_v2_neon_block_registers_listed`:
`isNeonCoreCall` lists every NEON operation. -/
theorem refute_boundary_v2_neon_core_calls_listed :
    let vec := MirTy.simd (.int .i64 false) 2 4
    [CoreCallOp.neonDetect, .neonLd1 vec, .neonSt1 vec, .neonReinterpretU64U8,
      .neonMovnU64, .neonShrnU64 1, .neonExtU64 1, .neonShrU64 1,
      .neonShlU64 1, .neonMullU32, .neonMlalU32, .neonReinterpretU32U8,
      .neonUzp1U32, .neonUzp2U32, .neonGetLowU32, .neonMlalHighU32].all
        isNeonCoreCall = true :=
  rfl

/-- A Profile v1 body marked `isExternal := true` (even with non-empty blocks)
must fail `singleBodyStaticAdmitted` and `BodyVerified`. -/
noncomputable def extBodyV1 : Body := {
  argumentCount := 0
  locals := [.unit]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  identity := "guard_mutation::ext_v1"
  isExternal := true
}

noncomputable def extProgV1 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [extBodyV1]
}

/-- Guard `single_body_v1_rejects_external_stub`: `singleBodyStaticAdmitted`
rejects `isExternal = true` bodies even when `basicBlocks` is non-empty. -/
theorem refute_single_body_v1_rejects_external_stub :
    singleBodyStaticAdmitted extProgV1 extBodyV1 = false :=
  rfl

/-- A Profile v2 body marked `isExternal := true` with non-empty blocks must
fail both `BodyStaticAdmittedV2` and `StubBodyStaticAdmittedV2`. -/
noncomputable def extNonEmptyBodyV2 : Body := {
  argumentCount := 1
  locals := [.int .i32 false, .int .i32 false]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  identity := "guard_mutation::ext_nonempty_v2"
  isExternal := true
}

noncomputable def extNonEmptyProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [extNonEmptyBodyV2]
}

/-- Guard `boundary_v2_rejects_external_stub`: `BodyStaticAdmittedV2` rejects
`isExternal = true` bodies even when `basicBlocks` is non-empty. -/
theorem refute_boundary_v2_rejects_external_stub :
    ¬ BodyVerifiedV2 extNonEmptyProgV2 0 extNonEmptyBodyV2 (fun _ => True) :=
  fun hVer => Bool.noConfusion hVer.2.1

/-- A projection observes a logical iterator field. The same projection on a
regular struct provides a positive control for the admission checks. -/
noncomputable def cursorProbeV2 (id : Nat) (stub : Bool) : Body :=
  let field := MirTy.ref .shared (.slice (.int .i8 false))
  let ty := MirTy.struct_ ⟨id, 16, 3, [0]⟩ [field]
  { argumentCount := if stub then 1 else 0
    locals := [.unit, ty]
    basicBlocks := if stub then [] else
      [{ statements := [.placeMention ⟨1, [.field 0 field]⟩], terminator := .return_ }]
    identity := "guard_mutation::cursor_probe"
    isExternal := stub }

noncomputable def cursorProgV2 (b : Body) : Program :=
  { scope := .crate, pointerWidthBits := 64, mirProfileVersion := 2, bodies := [b] }

theorem refute_cursor_boundary_projection :
    let probe := fun b => MirBodyAdmittedV2 (cursorProgV2 b) b
    probe (cursorProbeV2 1 false) = true ∧
    probe (cursorProbeV2 4294967296 false) = false :=
  ⟨rfl, rfl⟩

theorem refute_cursor_boundary_stub :
    let probe := fun b => MirBodyAdmittedV2 (cursorProgV2 b) b
    probe (cursorProbeV2 1 true) = true ∧
    probe (cursorProbeV2 4294967296 true) = false :=
  ⟨rfl, rfl⟩

theorem refute_cursor_boundary_callee :
    let probe := fun b => bodyCallAdmittedWithProgramV2 (cursorProgV2 b) b
    probe (cursorProbeV2 1 false) = true ∧
    probe (cursorProbeV2 4294967296 false) = false :=
  ⟨rfl, rfl⟩

/-- Guard `stub_boundary_v2_rejects_nonempty_blocks`:
`StubBodyStaticAdmittedV2` rejects an external stub carrying basic blocks. -/
theorem refute_stub_boundary_v2_rejects_nonempty_blocks :
    StubBodyStaticAdmittedV2 extNonEmptyProgV2 extNonEmptyBodyV2 = false :=
  rfl

/-- An external stub carrying an extra non-signature local must fail
`StubBodyStaticAdmittedV2`. -/
noncomputable def extExtraLocalBodyV2 : Body := {
  argumentCount := 1
  locals := [.int .i32 false, .int .i32 false, .int .i32 false]
  basicBlocks := []
  identity := "guard_mutation::ext_extra_local_v2"
  isExternal := true
}

noncomputable def extExtraLocalProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [extExtraLocalBodyV2]
}

/-- Guard `stub_boundary_v2_rejects_extra_locals`: `StubBodyStaticAdmittedV2`
requires exact signature-only locals (`locals.length = argumentCount + 1`). -/
theorem refute_stub_boundary_v2_rejects_extra_locals :
    StubBodyStaticAdmittedV2 extExtraLocalProgV2 extExtraLocalBodyV2 = false :=
  rfl

/-- Well-formed signature-only external stub body for positive Profile v2
admission and fail-closed operational execution checks. -/
noncomputable def validExtStubBodyV2 : Body := {
  argumentCount := 1
  locals := [.int .i32 false, .int .i32 false]
  basicBlocks := []
  identity := "guard_mutation::valid_ext_stub_v2"
  isExternal := true
}

noncomputable def validExtStubProgV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [validExtStubBodyV2]
}

/-- Anti-overreach canary: a valid signature-only external stub is admitted by
`MirBodyAdmittedV2` / `StubBodyStaticAdmittedV2`, rejected as an executable
body by `BodyStaticAdmittedV2`, and rejected operationally by `initStateV2` and
`bodyCallAdmittedV2`. -/
theorem positive_valid_ext_stub_v2_boundary :
    MirBodyAdmittedV2 validExtStubProgV2 validExtStubBodyV2 = true ∧
    BodyStaticAdmittedV2 validExtStubProgV2 validExtStubBodyV2 = false ∧
    bodyCallAdmittedV2 validExtStubBodyV2 = false ∧
    initStateV2 validExtStubProgV2 { args := [], callerMem := ⟨[]⟩ } =
      .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `boundary_v2_fake_ptr_metadata_adt_enum_operand`: a payload enum
aggregate that copies local `_2` mentions `_2`, so a fake metadata local
read as a variant field is not mistaken for an unused one. -/
theorem refute_boundary_v2_fake_ptr_metadata_adt_enum_operand :
    rvalueMentionsLocalV2 2
        (.aggregateAdtEnum .unit 0 [.copy { localId := 2, projection := [] }]) =
      true :=
  rfl

/-- Guard `boundary_v2_fake_ptr_metadata_forbids_place_mention`: a
`PlaceMention` of `*_2` evaluates the place, so it does not respect the fake
metadata discipline for `_2`. -/
theorem refute_boundary_v2_fake_ptr_metadata_forbids_place_mention :
    stmtRespectsFakePtrMetadataLocalV2 [] 2
        (.placeMention { localId := 2, projection := [.deref] }) =
      false :=
  rfl

/-- A body taking two `Vec<u64>` arguments. -/
noncomputable def sharedZeroCapBody : Body :=
  { argumentCount := 2,
    locals := [.unit, .vec (.int .i64 false), .vec (.int .i64 false)],
    basicBlocks := [] }

/-- Two zero-capacity `Vec<u64>` handles whose pointers both carry provenance
for live allocation `1`. Because `cap * size = 0`, `valueAccessSpansList` emits
no spans for either handle and each handle is individually valid under
`refsValidInMemList`, leaving `ownedTreeOkV2` as the sole check rejecting the
shared provenance. -/
noncomputable def sharedZeroCapQuery : Query :=
  { args := [.vec ⟨some 1, 0, .isize⟩ 0 0, .vec ⟨some 1, 0, .isize⟩ 0 0],
    callerMem := ⟨[⟨1, 3, .mut, List.replicate 8 (.init 0 none), true⟩]⟩ }

/-- The aliased zero-capacity `Vec<u64>` pair passes every other entry check:
caller memory, argument types, reference/owned-buffer validity, and
`valueAccessSpansList` borrow disjointness. -/
theorem sharedZeroCap_other_entry_checks :
    let paramTys := (sharedZeroCapBody.locals.drop 1).take
      sharedZeroCapBody.argumentCount
    let entryMem := entryMemoryWithCaller sharedZeroCapQuery.callerMem
    validCallerMemory sharedZeroCapQuery.callerMem = true ∧
    checkArgsMatchV2 sharedZeroCapQuery.args paramTys = true ∧
    refsValidInMemList entryMem paramTys sharedZeroCapQuery.args = true ∧
    spansPairwiseDisjoint
      (valueAccessSpansList entryMem paramTys sharedZeroCapQuery.args) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `boundary_v2_entry_owned_tree`: `ValidEntryArgsV2` refuses two
zero-capacity `Vec<u64>` arguments that share provenance for allocation `1`
(`sharedZeroCap_other_entry_checks`). -/
theorem refute_boundary_v2_entry_owned_tree :
    ¬ ValidEntryArgsV2 sharedZeroCapBody sharedZeroCapQuery := by
  intro h
  have hFalse : ownedTreeOkV2
      (entryMemoryWithCaller sharedZeroCapQuery.callerMem)
      ((sharedZeroCapBody.locals.drop 1).take sharedZeroCapBody.argumentCount)
      sharedZeroCapQuery.args = false := rfl
  exact Bool.noConfusion (hFalse.symm.trans h.2.2.2.2)

/-- Guard `boundary_tb_requires_profile_v3`: `BodyStaticAdmittedTb` rejects
Profile v2 programs (`mirProfileVersion := 2`). -/
theorem refute_boundary_tb_requires_profile_v3 :
    BodyStaticAdmittedTb progUnreachableV2 bodyUnreachableV2 = false :=
  rfl

/-- Guard `boundary_tb_rejects_external_body`: `BodyStaticAdmittedTb` rejects
external stub bodies even under `mirProfileVersion := 3`. -/
theorem refute_boundary_tb_rejects_external_body :
    BodyStaticAdmittedTb
        { validExtStubProgV2 with mirProfileVersion := 3 }
        validExtStubBodyV2 =
      false :=
  rfl

/-- Guard `stub_boundary_tb_requires_profile_v3`: `StubBodyStaticAdmittedTb`
rejects Profile v2 stub programs (`mirProfileVersion := 2`). -/
theorem refute_stub_boundary_tb_requires_profile_v3 :
    StubBodyStaticAdmittedTb validExtStubProgV2 validExtStubBodyV2 = false :=
  rfl

private def tbHeapRawMixStructTy : MirTy :=
  .struct_ { id := 9105, size := 16, alignLog2 := 3, fieldOffsets := [0, 8] }
    [.int .i64 false, .box (.int .i8 false)]

private def tbHeapRawMixBody : Body :=
  { argumentCount := 1
    isUnsafe := true
    identity := "guard::tb_heap_raw_mix"
    locals :=
      [.unit, .ref .mut tbHeapRawMixStructTy, .rawPtr .mut (.int .i64 false)]
    basicBlocks := [{ statements := [], terminator := .return_ }] }

private def tbHeapRawMixProg : Program :=
  { scope := .unit
    bodies := [tbHeapRawMixBody]
    entryDefId := 0
    pointerWidthBits := 64
    mirProfileVersion := 3 }

/-- Guard `boundary_tb_rejects_box_raw_ptr_mix`: `BodyStaticAdmittedTb` rejects
a Profile v3 body mixing a reference to a struct that stores a `Box` with a raw
pointer local. -/
theorem refute_boundary_tb_rejects_box_raw_ptr_mix :
    BodyStaticAdmittedTb tbHeapRawMixProg tbHeapRawMixBody = false :=
  rfl

private def tbStubHeapRawMixBody : Body :=
  { argumentCount := 2
    isUnsafe := true
    isExternal := true
    identity := "guard::tb_stub_heap_raw_mix"
    locals :=
      [.unit, .ref .shared (.box (.int .i8 false)),
       .rawPtr .shared (.int .i64 false)]
    basicBlocks := [] }

private def tbStubHeapRawMixProg : Program :=
  { scope := .unit
    bodies := [tbStubHeapRawMixBody]
    entryDefId := 0
    pointerWidthBits := 64
    mirProfileVersion := 3 }

/-- Guard `stub_boundary_tb_rejects_box_raw_ptr_mix`: `StubBodyStaticAdmittedTb`
rejects a Profile v3 stub mixing `&Box<u8>` with `*const u64`. -/
theorem refute_stub_boundary_tb_rejects_box_raw_ptr_mix :
    StubBodyStaticAdmittedTb tbStubHeapRawMixProg tbStubHeapRawMixBody = false :=
  rfl

/-- Guard `boundary_tb_entry_owned_tree`: `ValidEntryArgsTb` refuses two
zero-capacity `Vec<u64>` arguments that share provenance for allocation `1`. -/
theorem refute_boundary_tb_entry_owned_tree :
    ¬ ValidEntryArgsTb sharedZeroCapBody sharedZeroCapQuery := by
  intro h
  have hFalse : ownedTreeOkV2
      (entryMemoryForArgsV2 sharedZeroCapQuery.callerMem
        ((sharedZeroCapBody.locals.drop 1).take sharedZeroCapBody.argumentCount)
        sharedZeroCapQuery.args)
      ((sharedZeroCapBody.locals.drop 1).take sharedZeroCapBody.argumentCount)
      sharedZeroCapQuery.args = false := rfl
  exact Bool.noConfusion (hFalse.symm.trans h.2.2.2.2)

/-- A caller whose second allocation holds a pointer to the first one. -/
noncomputable def pointerInMemory : CallerMemory := ⟨[
  { allocId := 1, alignLog2 := 0, mutability := .shared
    bytes := [.init 5 none] },
  { allocId := 2, alignLog2 := 3, mutability := .shared
    bytes := List.replicate 8 (.init 0 (some 1)) }]⟩

/-- Guard `boundary_tb_entry_pointer_bytes`: a caller can pass a reference to a
pointer. A claim must cover it, although the bytes of the pointer have
provenance. -/
theorem refute_boundary_tb_entry_pointer_bytes :
    let byte : MirTy := .int .i8 false
    let body : Body := {
      argumentCount := 1
      locals := [.unit, .ref .shared (.ref .shared byte)]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::pointer_bytes"
    }
    ClaimEntryTb body ⟨[.ptr ⟨some 2, 0, .isize⟩], pointerInMemory⟩ :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩

/-- Guard `boundary_tb_entry_unsafe_bytes`: the contract of an unsafe function
can say that its `*const u8` points to a pointer. A claim must cover a caller
for which that holds. -/
theorem refute_boundary_tb_entry_unsafe_bytes :
    let byte : MirTy := .int .i8 false
    let body : Body := {
      argumentCount := 1
      isUnsafe := true
      locals := [.unit, .rawPtr .shared byte]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::unsafe_bytes"
    }
    ClaimEntryTb body ⟨[.ptr ⟨some 2, 0, .isize⟩], pointerInMemory⟩ :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩

/-- Guard `boundary_tb_entry_by_value`: a claim about a function that gets no
pointer has no condition on the memory of the caller. -/
theorem refute_boundary_tb_entry_by_value :
    let body : Body := {
      argumentCount := 1
      locals := [.unit, .bool]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::by_value"
    }
    ClaimEntryTb body ⟨[.bool true], pointerInMemory⟩ :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩

/-- The body of a function with one parameter of type `ty`. -/
private def pointerBody (ty : MirTy) : Body :=
  { argumentCount := 1
    locals := [.unit, ty]
    basicBlocks := [{ statements := [], terminator := .return_ }]
    identity := "guard_mutation::pointer_bytes" }

/-- Allocation `aid` with eight-byte words of the given provenance, whose bytes
are the given number and then zeros. -/
private noncomputable def pointerWords (aid : AllocId)
    (words : List (Option AllocId × UInt8)) (alignLog2 : Nat := 3) :
    Allocation :=
  { allocId := aid, alignLog2 := alignLog2, mutability := .mut
    bytes := words.flatMap fun (prov, n) =>
      .init n prov :: List.replicate 7 (.init 0 prov) }

/-- Guards `boundary_tb_entry_vec_pointer_bytes`,
`boundary_tb_entry_field_offset`, and `boundary_tb_entry_pointer_offset`: as
`refute_boundary_tb_entry_pointer_bytes` for the pointer of a `Vec<u8>` in the
second field of a struct, which is not at the start of its allocation. -/
theorem refute_boundary_tb_entry_vec_pointer_bytes :
    let layout : StructLayout :=
      { id := 9106, size := 32, alignLog2 := 3, fieldOffsets := [0, 8] }
    ClaimEntryTb
      (pointerBody (.ref .shared
        (.struct_ layout [.int .i64 false, .vec (.int .i8 false)])))
      ⟨[.ptr ⟨some 2, 8, .isize⟩], ⟨[pointerWords 1 [(none, 5)] 0,
        pointerWords 2 [(none, 0), (none, 7), (none, 8), (some 1, 0),
          (none, 8)]]⟩⟩ :=
  ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl, rfl⟩

/-- Guards `boundary_tb_entry_empty_vec`, `boundary_tb_entry_empty_vec_only`,
and `boundary_tb_entry_empty_vec_both`: if a `Vec` has no buffer, its pointer
has no provenance either, although it can lead into allocation 1. That also goes
for a `Vec` in an `Option`. -/
theorem refute_boundary_tb_entry_empty_vec :
    let vec : MirTy := .vec (.int .i8 false)
    let entry (ty : MirTy) (cap : UInt8) (to : Option AllocId) :=
      ClaimEntryTb (pointerBody (.ref .shared ty)) ⟨[.ptr ⟨some 2, 0, .isize⟩],
        ⟨[pointerWords 1 [(none, 5)] 0,
          pointerWords 2 [(none, cap), (to, 1), (none, 0)]]⟩⟩
    entry vec 0 none ∧ ¬ entry vec 0 (some 1) ∧ entry (.option vec) 0 none ∧
      ¬ entry (.option vec) 0 (some 1) := by
  refine ⟨⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl, rfl⟩, fun h => ?_,
    ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩, fun h => ?_⟩
  · exact Bool.noConfusion (h.2.2 : false = true)
  · exact Bool.noConfusion (h.2 : false = true)

/-- Guards `boundary_tb_plain_vecs`, `boundary_tb_plain_vecs_unsafe`, and
`boundary_tb_plain_vecs_tracked`: which functions have that condition. -/
theorem refute_boundary_tb_plain_vecs :
    let byte : MirTy := .int .i8 false
    let vec : MirTy := .vec byte
    let asks (tys : List MirTy) (isUnsafe : Bool := false) : Bool :=
      asksPlainVecsTb { pointerBody byte with
        locals := .unit :: tys, argumentCount := tys.length
        isUnsafe := isUnsafe }
    [vec, .ref .mut vec, .ref .mut (.option vec), .ref .shared (.slice vec),
        .ref .mut (.array vec 2), .ref .mut (.vec vec)].all
          (fun ty => asks [ty]) = true ∧
      asks [.ref .mut byte] = false ∧ asks [.ref .mut vec] true = false ∧
      asks [.ref .mut vec, .ref .mut (.ref .mut byte)] = false ∧
      asks [.ref .mut vec, .rawPtr .shared byte] = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `boundary_tb_entry_nested_vec` and
`boundary_tb_entry_value_pointers`: the condition does not follow a `Vec` to
another one, or a `Box` that is passed by value, so it must accept every such
caller. -/
theorem refute_boundary_tb_entry_unknown_pointers :
    let word : MirTy := .int .i64 false
    let handle (to : AllocId) : List (Option AllocId × UInt8) :=
      [(none, 1), (some to, 0), (none, 1)]
    ClaimEntryTb (pointerBody (.ref .shared (.vec (.vec word))))
        ⟨[.ptr ⟨some 3, 0, .isize⟩], ⟨[pointerWords 1 [(none, 5)],
          pointerWords 2 (handle 1), pointerWords 3 (handle 2)]⟩⟩ ∧
      ClaimEntryTb (pointerBody (.box (.box word)))
        ⟨[.boxPtr ⟨some 2, 0, .isize⟩ none], ⟨[pointerWords 1 [(none, 5)],
          pointerWords 2 [(some 1, 0)]]⟩⟩ :=
  ⟨⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩,
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩⟩

/-- Guards `boundary_tb_entry_safe_refs` and `boundary_tb_entry_apart`: a
mutable reference can lead to a reference in allocation 2 that leads to
allocation 1, but not to one that leads to its own bytes. -/
theorem refute_boundary_tb_entry_apart :
    let entry (to : AllocId) :=
      ClaimEntryTb (pointerBody (.ref .mut (.ref .mut (.int .i64 false))))
        ⟨[.ptr ⟨some 2, 0, .isize⟩], ⟨[pointerWords 1 [(none, 5)],
          pointerWords 2 [(some to, 0)]]⟩⟩
    entry 1 ∧ ¬ entry 2 := by
  refine ⟨⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩, fun h => ?_⟩
  exact Bool.noConfusion (h.2 : false = true)

/-- A function with a parameter of type `&ty`, where every byte of `ty` is in an
`UnsafeCell`, or in an enum with one if `hasCell` is false. -/
private def cellBody (ty : MirTy) (hasCell : Bool) : Body :=
  { pointerBody (.ref .shared ty) with
    tbMeta := { localFacts := [(1, { isFreeze := false, hasCell := hasCell })] } }

/-- A caller that passes `arg`, a pointer to allocation 1 with `bytes`. -/
private def cellCaller (arg : Val) (bytes : List UInt8)
    (mutability : Mutability := .mut) : Query :=
  ⟨[arg], ⟨[{ allocId := 1, alignLog2 := 3, mutability := mutability
              bytes := bytes.map (fun b => .init b none) }]⟩⟩

/-- Guards `boundary_tb_entry_cell_valid`, `boundary_tb_entry_cell_writable`,
`boundary_tb_entry_cell_constant`, `boundary_tb_entry_cell_facts`, and
`boundary_tb_entry_cell_offset`: a cell holds a `bool` in memory that can be
written, here at byte 1. An `Option` of one can also be a constant. -/
theorem refute_boundary_tb_entry_cell :
    let cell : MirTy := .struct_
      { id := 9107, size := 1, alignLog2 := 0, fieldOffsets := [0] } [.bool]
    let arg : Val := .ptr ⟨some 1, 1, .isize⟩
    let entry (ty : MirTy) (hasCell : Bool) (b : UInt8) (m : Mutability) :=
      ClaimEntryTb (cellBody ty hasCell) (cellCaller arg [7, b] m)
    entry cell true 1 .mut ∧ ¬ entry cell true 7 .mut ∧
      ¬ entry cell true 1 .shared ∧ entry cell false 1 .shared := by
  refine ⟨⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩, fun h => ?_, fun h => ?_,
    ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩⟩
  · exact Bool.noConfusion (h.2 : false = true)
  · exact Bool.noConfusion (h.2 : false = true)

/-- Guard `boundary_tb_entry_cell_slice`: each element of a slice of cells has a
valid value. -/
theorem refute_boundary_tb_entry_cell_slice :
    let cell : MirTy := .struct_
      { id := 9107, size := 1, alignLog2 := 0, fieldOffsets := [0] } [.bool]
    let entry (bytes : List UInt8) := ClaimEntryTb (cellBody (.slice cell) true)
      (cellCaller (.slicePtr ⟨some 1, 0, .isize⟩ 2) bytes)
    entry [1, 0] ∧ ¬ entry [1, 7] := by
  refine ⟨⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩, fun h => ?_⟩
  exact Bool.noConfusion (h.2 : false = true)

/-- Guards `boundary_tb_safe_refs_unsafe`, `boundary_tb_safe_refs_external`,
`boundary_tb_safe_refs_stored`, `boundary_tb_safe_refs_cells`, and
`boundary_tb_safe_refs_cell_fields`: which functions have these conditions. -/
theorem refute_boundary_tb_safe_refs :
    let byte : MirTy := .int .i8 false
    let nested : Body := pointerBody (.ref .mut (.ref .mut byte))
    let facts : MiriTypeFacts := { isFreeze := false }
    let asks (ty : MirTy) (tmeta : TbTypeMeta := { localFacts := [] }) : Bool :=
      asksSafeRefsTb { pointerBody ty with tbMeta := tmeta }
    [.ref .mut (.tuple [byte, .ref .shared byte]), .box (.ref .mut byte),
        .vec (.ref .mut byte), .tuple [byte, .ref .mut (.ref .mut byte)]].all
          (fun ty => asks ty) = true ∧
      [byte, .ref .mut byte, .ref .mut (.array byte 4), .ref .mut (.vec byte),
        .tuple [.ref .mut byte, .ref .mut byte]].any (fun ty => asks ty) =
          false ∧
      asks (.ref .shared byte) { localFacts := [(1, facts)] } = true ∧
      asks (.tuple [.ref .shared byte])
        { structFieldFacts := [((1, 0), facts)] } = true ∧
      asksSafeRefsTb { nested with isUnsafe := true } = false ∧
      asksSafeRefsTb { nested with isExternal := true } = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `boundary_tb_pointer_types`: a claim has no condition on the bytes of
the caller if one of these types is behind a parameter. They store a pointer, or
the model does not know what they store. -/
theorem refute_boundary_tb_pointer_types :
    let byte : MirTy := .int .i8 false
    [.ref .shared byte, .rawPtr .shared byte, .vec byte, .box byte,
        .recAdt 1 byte, .recSelf 1, .dynTrait 1, .dynMetadata 1, .fmtFormatter,
        .fnDef 0, .fnPtr 0, .unsupported, .tuple [byte, .box byte]].any
          tyPlainBytesTb = false :=
  rfl

/-- Guard `boundary_v2_vtable_desc_layout`: `vtableDescAdmittedV2` rejects a
vtable descriptor whose `size` (`8`) disagrees with
`layoutOfTyV2 (.int .i32 false)`. -/
theorem refute_boundary_v2_vtable_desc_layout :
    let badVt : VTableDesc := {
      traitId := 0
      concreteTy := .int .i32 false
      size := 8
      alignLog2 := 2
      methods := []
    }
    let body : Body := {
      argumentCount := 0
      locals := [.unit]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::vt_bad_layout"
      vtables := [badVt]
    }
    let prog : Program := {
      scope := .crate
      pointerWidthBits := 64
      mirProfileVersion := 2
      bodies := [body]
      vtables := [badVt]
    }
    vtableDescAdmittedV2 prog badVt = false :=
  rfl

/-- Guard `boundary_v2_program_vtables_body_coherence`:
`programVTablesAdmittedV2` rejects a body whose `vtables` differ from
`p.vtables`. -/
theorem refute_boundary_v2_program_vtables_body_coherence :
    let goodVt : VTableDesc := {
      traitId := 0
      concreteTy := .int .i32 false
      size := 4
      alignLog2 := 2
      methods := []
    }
    let body : Body := {
      argumentCount := 0
      locals := [.unit]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::vt_body_mismatch"
      vtables := []
    }
    let prog : Program := {
      scope := .crate
      pointerWidthBits := 64
      mirProfileVersion := 2
      bodies := [body]
      vtables := [goodVt]
    }
    programVTablesAdmittedV2 prog body = false :=
  rfl

/-- Guard `boundary_v2_vtable_keys_distinct`: `programVTablesAdmittedV2` rejects
duplicate `(traitId, concreteTy)` keys across `p.vtables`. -/
theorem refute_boundary_v2_vtable_keys_distinct :
    let vt : VTableDesc := {
      traitId := 0
      concreteTy := .int .i32 false
      size := 4
      alignLog2 := 2
      methods := []
    }
    let body : Body := {
      argumentCount := 0
      locals := [.unit]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::vt_dup_key"
      vtables := [vt, vt]
    }
    let prog : Program := {
      scope := .crate
      pointerWidthBits := 64
      mirProfileVersion := 2
      bodies := [body]
      vtables := [vt, vt]
    }
    programVTablesAdmittedV2 prog body = false :=
  rfl

/-- Guard `boundary_v2_vec_op_dyn_trait_ids`: a `CoreCallOp.vec` on a
trait object needs the vtables of its trait. -/
theorem refute_boundary_v2_vec_op_dyn_trait_ids :
    coreCallOpDynTraitIdsAdmittedV2 []
        (.vec (.fromElem (.box (.dynTrait 0)) true true)) = false :=
  rfl

/-- Guard `boundary_v2_structural_op_dyn_trait_ids`: a `CoreCallOp.structural`
on a trait object needs the vtables of its trait. -/
theorem refute_boundary_v2_structural_op_dyn_trait_ids :
    coreCallOpDynTraitIdsAdmittedV2 []
        (.structural (.clone (.box (.dynTrait 0)) true)) = false :=
  rfl

/-- Guard `boundary_v2_slice_op_dyn_trait_ids`: a `CoreCallOp.slice` on a
trait object needs the vtables of its trait. -/
theorem refute_boundary_v2_slice_op_dyn_trait_ids :
    coreCallOpDynTraitIdsAdmittedV2 []
        (.slice (.swap (.box (.dynTrait 0)))) = false :=
  rfl

/-- Guard `boundary_v2_btree_set_op_dyn_trait_ids`: a `CoreCallOp.btreeSet` on a
trait object needs the vtables of its trait. -/
theorem refute_boundary_v2_btree_set_op_dyn_trait_ids :
    coreCallOpDynTraitIdsAdmittedV2 []
        (.btreeSet (.insert (.box (.dynTrait 0)))) = false :=
  rfl

/-- Guard `boundary_v2_body_dyn_trait_ids_admitted`: `BodyStaticAdmittedV2` and
`programVTablesAdmittedV2` reject a body referencing `&dyn Trait` or
`DynMetadata<dyn Trait>` when `vtables := []` or when the referenced `traitId`
has no matching `VTableDesc` in `p.vtables`, preventing vacuous
`BodyVerifiedV2` proofs over an uninhabited `ValidEntryArgsV2` domain. -/
theorem refute_boundary_v2_body_dyn_trait_ids_admitted :
    let emptyDynBody : Body := {
      argumentCount := 1
      locals := [.unit, .ref .shared (.dynTrait 0)]
      basicBlocks := [{ statements := [], terminator := .unreachable }]
      identity := "guard_mutation::vt_missing_empty"
    }
    let emptyDynProg : Program := {
      scope := .crate
      pointerWidthBits := 64
      mirProfileVersion := 2
      bodies := [emptyDynBody]
    }
    let vt0 : VTableDesc := {
      traitId := 0
      concreteTy := .int .i32 false
      size := 4
      alignLog2 := 2
      methods := []
    }
    let missingTidMetaBody : Body := {
      argumentCount := 1
      locals := [.unit, .dynMetadata 1]
      basicBlocks := [{ statements := [], terminator := .unreachable }]
      identity := "guard_mutation::vt_missing_tid_meta"
      vtables := [vt0]
    }
    let missingTidMetaProg : Program := {
      scope := .crate
      pointerWidthBits := 64
      mirProfileVersion := 2
      bodies := [missingTidMetaBody]
      vtables := [vt0]
    }
    ¬ BodyVerifiedV2 emptyDynProg 0 emptyDynBody (fun _ => True) ∧
    BodyStaticAdmittedV2 emptyDynProg emptyDynBody = false ∧
    BodyStaticAdmittedV2 missingTidMetaProg missingTidMetaBody = false :=
  ⟨fun hVer => Bool.noConfusion hVer.2.1, rfl, rfl⟩

/-- Safe caller calling a UB-free `unsafe fn` callee with argument `0u8`. -/
private noncomputable def unsafeCalleeSafetyCaller : Body := {
  argumentCount := 0
  isUnsafe := false
  locals := [.int .i8 false]
  basicBlocks := [
    { statements := []
      terminator := .call 1
        [.constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 0)⟩]
        { localId := 0, projection := [] } (some 1) .continue_ },
    { statements := [], terminator := .return_ }]
  identity := "guard_mutation::unsafe_call_safety_caller"
}

/-- UB-free `unsafe fn` callee returning its `u8` parameter unchanged. -/
private noncomputable def unsafeCalleeSafetyCallee : Body := {
  argumentCount := 1
  isUnsafe := true
  locals := [.int .i8 false, .int .i8 false]
  basicBlocks := [{
    statements := [
      .assign { localId := 0, projection := [] }
        (.use (.copy { localId := 1, projection := [] }))
    ]
    terminator := .return_
  }]
  identity := "guard_mutation::unsafe_call_safety_callee"
}

private noncomputable def progCallUnsafeSafetyV2 : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  entryDefId := 0
  bodies := [unsafeCalleeSafetyCaller, unsafeCalleeSafetyCallee]
}

private noncomputable def progCallUnsafeSafetyTb : Program := {
  progCallUnsafeSafetyV2 with mirProfileVersion := 3
}

/-- Strict callee safety precondition requiring argument `1u8` (violated when
`unsafeCalleeSafetyCaller` passes `0u8`, even though the callee executes zero
modeled UB). -/
private noncomputable def strictUnsafeCalleeSafety : String → Query → Prop :=
  fun id q =>
    if id == "guard_mutation::unsafe_call_safety_callee" then
      q.args = [.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩]
    else True

/-- Guard `boundary_v2_program_has_unsafe_call_detects_call`:
`programHasUnsafeCallV2` returns `true` for a program with an intra-crate call
to an `unsafe fn` callee. -/
theorem refute_boundary_v2_program_has_unsafe_call_detects_call :
    programHasUnsafeCallV2 progCallUnsafeSafetyV2 = true :=
  rfl

/-- Guard `boundary_v2_unsafe_call_discharges_safety_pre`: even when an
`unsafe fn` callee executes zero modeled UB, `ProgramVerifiedV2` refutes a
caller whose call site violates the callee's `SpecsV2.safety` precondition. -/
theorem refute_boundary_v2_unsafe_call_discharges_safety_pre :
    ¬ ProgramVerifiedV2 progCallUnsafeSafetyV2
        { safety := strictUnsafeCalleeSafety, property := fun _ => True } := by
  intro hProg
  have hB0 := hProg.2.2.2.2.2.1 0 unsafeCalleeSafetyCaller rfl
  have hCall : CallSiteSafetyV2 (entryProgForBody progCallUnsafeSafetyV2 0)
      strictUnsafeCalleeSafety { args := [], callerMem := ⟨[]⟩ } :=
    hB0.2 { args := [], callerMem := ⟨[]⟩ }
      ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun hU => Bool.noConfusion hU)
  let s₀ : State := {
    frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none] }]
    callerMem := ⟨[]⟩
    mem := entryMemory
  }
  let calleeFrame : FrameState := {
    defId := 1
    blockIdx := 0
    stmtIdx := 0
    locals := [
      .immediate none,
      .immediate (some (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩))
    ]
    retDst? := some { localId := 0, projection := [] }
    retTarget? := some 1
  }
  let s₁ : State := {
    frames := [calleeFrame, { defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none] }]
    callerMem := ⟨[]⟩
    mem := entryMemory
  }
  have hSafe := hCall s₀ s₀ s₁ rfl (ReachesV2.refl s₀) ⟨0, rfl, rfl⟩ rfl
    calleeFrame [{ defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate none] }]
    rfl unsafeCalleeSafetyCallee rfl rfl
  cases hSafe

/-- Guard `boundary_tb_unsafe_call_discharges_safety_pre`: Profile v3 Tree
Borrows (`CallSiteSafetyTbWith`) refutes a caller whose call site violates the
`unsafe fn` callee's `safetyFn` precondition. -/
theorem refute_boundary_tb_unsafe_call_discharges_safety_pre :
    ¬ CallSiteSafetyTbWith progCallUnsafeSafetyTb { bodyMeta := [] }
        strictUnsafeCalleeSafety { args := [], callerMem := ⟨[]⟩ } := by
  intro hCall
  cases hS0 : initStateTbWith progCallUnsafeSafetyTb { bodyMeta := [] }
      { args := [], callerMem := ⟨[]⟩ } with
  | error _ => cases hS0
  | ok s₀ =>
    cases hStep : evalStepTbWith progCallUnsafeSafetyTb { bodyMeta := [] } 0 s₀ with
    | done _ =>
      have hStepOk :
          (match initStateTbWith progCallUnsafeSafetyTb { bodyMeta := [] }
              { args := [], callerMem := ⟨[]⟩ } with
           | .ok s =>
             match evalStepTbWith progCallUnsafeSafetyTb { bodyMeta := [] } 0 s with
             | .step _ => true
             | _ => false
           | .error _ => false) = true := rfl
      rw [hS0] at hStepOk; dsimp only at hStepOk
      rw [hStep] at hStepOk
      cases hStepOk
    | fault _ =>
      have hStepOk :
          (match initStateTbWith progCallUnsafeSafetyTb { bodyMeta := [] }
              { args := [], callerMem := ⟨[]⟩ } with
           | .ok s =>
             match evalStepTbWith progCallUnsafeSafetyTb { bodyMeta := [] } 0 s with
             | .step _ => true
             | _ => false
           | .error _ => false) = true := rfl
      rw [hS0] at hStepOk; dsimp only at hStepOk
      rw [hStep] at hStepOk
      cases hStepOk
    | step s₁ =>
      cases hFrames : s₁.frames with
      | nil =>
        have hNonEmpty :
            (match initStateTbWith progCallUnsafeSafetyTb { bodyMeta := [] }
                { args := [], callerMem := ⟨[]⟩ } with
             | .ok s =>
               match evalStepTbWith progCallUnsafeSafetyTb { bodyMeta := [] } 0 s with
               | .step s' => !s'.frames.isEmpty
               | _ => false
             | .error _ => false) = true := rfl
        rw [hS0] at hNonEmpty; dsimp only at hNonEmpty
        rw [hStep] at hNonEmpty; dsimp only at hNonEmpty
        rw [hFrames] at hNonEmpty
        cases hNonEmpty
      | cons calleeTb rest =>
        have hLen : Nat.blt s₀.frames.length s₁.frames.length = true := by
          have h :
              (match initStateTbWith progCallUnsafeSafetyTb { bodyMeta := [] }
                  { args := [], callerMem := ⟨[]⟩ } with
               | .ok s =>
                 match evalStepTbWith progCallUnsafeSafetyTb { bodyMeta := [] } 0 s with
                 | .step s' => Nat.blt s.frames.length s'.frames.length
                 | _ => false
               | .error _ => false) = true := rfl
          rw [hS0] at h; dsimp only at h
          rw [hStep] at h; dsimp only at h
          exact h
        have hDef : Trusted.MirSemantics.getElem? progCallUnsafeSafetyTb.bodies
            calleeTb.frame.defId = some unsafeCalleeSafetyCallee := by
          have h :
              (match initStateTbWith progCallUnsafeSafetyTb { bodyMeta := [] }
                  { args := [], callerMem := ⟨[]⟩ } with
               | .ok s =>
                 match evalStepTbWith progCallUnsafeSafetyTb { bodyMeta := [] } 0 s with
                 | .step s' =>
                   match s'.frames with
                   | f :: _ => Nat.beq f.frame.defId 1
                   | [] => false
                 | _ => false
               | .error _ => false) = true := rfl
          rw [hS0] at h; dsimp only at h
          rw [hStep] at h; dsimp only at h
          rw [hFrames] at h; dsimp only at h
          have hEq1 : calleeTb.frame.defId = 1 := Nat.eq_of_beq_eq_true h
          rw [hEq1]
          rfl
        have hSafe := hCall s₀ s₀ s₁ hS0 (ReachesTbWith.refl s₀)
          ⟨0, rfl, hStep⟩ hLen calleeTb rest hFrames unsafeCalleeSafetyCallee hDef rfl
        have hArgs :
            extractImmediateArgs
              ((calleeTb.frame.locals.drop 1).take unsafeCalleeSafetyCallee.argumentCount) =
            some [.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩] := by
          cases hExt : extractImmediateArgs
              ((calleeTb.frame.locals.drop 1).take unsafeCalleeSafetyCallee.argumentCount) with
          | none =>
            rw [hExt] at hSafe
            cases hSafe
          | some vs =>
            have hCheck :
                (match initStateTbWith progCallUnsafeSafetyTb { bodyMeta := [] }
                    { args := [], callerMem := ⟨[]⟩ } with
                 | .ok s =>
                   match evalStepTbWith progCallUnsafeSafetyTb { bodyMeta := [] } 0 s with
                   | .step s' =>
                     match s'.frames with
                     | f :: _ =>
                       match extractImmediateArgs ((f.frame.locals.drop 1).take 1) with
                       | some [.scalar ⟨.i8, false, v⟩] => v == BitVec.ofNat 128 0
                       | _ => false
                     | [] => false
                   | _ => false
                 | .error _ => false) = true := rfl
            rw [hS0] at hCheck; dsimp only at hCheck
            rw [hStep] at hCheck; dsimp only at hCheck
            rw [hFrames] at hCheck; dsimp only at hCheck
            change (match extractImmediateArgs
                      ((calleeTb.frame.locals.drop 1).take unsafeCalleeSafetyCallee.argumentCount) with
                    | some [.scalar ⟨.i8, false, v⟩] => v == BitVec.ofNat 128 0
                    | _ => false) = true at hCheck
            rw [hExt] at hCheck
            match vs, hCheck with
            | [.scalar ⟨.i8, false, v⟩], hV =>
              have hEqV : v = BitVec.ofNat 128 0 := eq_of_beq hV
              rw [hEqV]
        rw [hArgs] at hSafe
        dsimp only [strictUnsafeCalleeSafety] at hSafe
        cases hSafe

/-- Guard `boundary_v2_terminator_calls_unsafe_indirect`:
`terminatorCallsUnsafeV2` returns `true` for `.callIndirect` when the program
contains an `unsafe fn` body, and `false` when all bodies are safe. -/
theorem refute_boundary_v2_terminator_calls_unsafe_indirect :
    let safeBody : Body := {
      argumentCount := 0
      locals := [.unit]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::safe_target"
      isUnsafe := false
    }
    let unsafeBody : Body := { safeBody with
      identity := "guard_mutation::unsafe_target"
      isUnsafe := true
    }
    let term : TerminatorKind :=
      .callIndirect .rust (.copy ⟨1, []⟩) [] ⟨0, []⟩ (some 0) .continue_
    let progUnsafe : Program := {
      bodies := [safeBody, unsafeBody]
      entryDefId := 0
      pointerWidthBits := 64
      mirProfileVersion := 2
      scope := .crate
    }
    let progSafe : Program := { progUnsafe with bodies := [safeBody] }
    terminatorCallsUnsafeV2 progUnsafe term = true ∧
    terminatorCallsUnsafeV2 progSafe term = false :=
  ⟨rfl, rfl⟩

/-- A body that needs `feature` on entry. -/
noncomputable def x86Callee (feature : X86Requirement) : Body := {
  argumentCount := 0
  locals := [.unit]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  identity := "guard_mutation::x86_callee"
  targetFeature := feature
}

/-- A caller that declares no feature and enters body `0` through `term`. -/
noncomputable def x86Caller (term : TerminatorKind) : Body := {
  argumentCount := 0
  locals := [.unit]
  basicBlocks := [
    { statements := [], terminator := term },
    { statements := [], terminator := .return_ }]
  identity := "guard_mutation::x86_caller"
}

/-- A program built with `build` whose only callee needs `feature`. -/
noncomputable def x86Prog (build feature : X86Requirement)
    (term : TerminatorKind) : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [x86Callee feature, x86Caller term]
  targetFeature := build
}

noncomputable def x86Call : TerminatorKind :=
  .call 0 [] ⟨0, []⟩ (some 1) .continue_

/-- Guard `boundary_v2_target_calls_admitted`: Profile v2 admission includes
the hardware requirement of every callee. -/
theorem refute_boundary_v2_target_calls_admitted :
    BodyStaticAdmittedV2 (x86Prog .baseline .avx2 x86Call)
      (x86Caller x86Call) = false :=
  rfl

/-- Anti-overreach canary: a build with the feature admits the same call. -/
theorem positive_boundary_v2_target_calls_admitted :
    BodyStaticAdmittedV2 (x86Prog .avx2 .avx2 x86Call)
      (x86Caller x86Call) = true :=
  rfl

/-- Guard `boundary_tb_target_calls_admitted`: Tree Borrows admission has the
same requirement. -/
theorem refute_boundary_tb_target_calls_admitted :
    let prog (build : X86Requirement) : Program :=
      { x86Prog build [.avx2] x86Call with mirProfileVersion := 3 }
    BodyStaticAdmittedTb (prog []) (x86Caller x86Call) = false ∧
      BodyStaticAdmittedTb (prog [.avx2]) (x86Caller x86Call) = true :=
  ⟨rfl, rfl⟩

/-- Guard `boundary_v2_target_direct_call`: a direct call to an AVX2 body is
refused without the feature and without a guarding branch. -/
theorem refute_boundary_v2_target_direct_call :
    targetCallsAdmittedV2 (x86Prog .baseline .avx2 x86Call)
      (x86Caller x86Call) = false :=
  rfl

/-- Guard `boundary_v2_target_via_call`: a call through a function item or a
derived `ne` needs the feature. -/
theorem refute_boundary_v2_target_via_call :
    let term := TerminatorKind.callNe 0 [] ⟨0, []⟩ (some 1) .continue_
    targetCallsAdmittedV2 (x86Prog .baseline .avx2 term)
      (x86Caller term) = false :=
  rfl

/-- Guard `boundary_v2_target_indirect_call`: an indirect call may reach any
body, so every one of them must be covered. -/
theorem refute_boundary_v2_target_indirect_call :
    let term := TerminatorKind.callIndirect .rust (.copy ⟨0, []⟩) [] ⟨0, []⟩
      (some 1) .continue_
    targetCallsAdmittedV2 (x86Prog .baseline .avx2 term)
      (x86Caller term) = false :=
  rfl

/-- Guard `boundary_v2_build_feature`: a build licenses only what its recorded
feature covers. -/
theorem refute_boundary_v2_build_feature :
    buildCoversX86 (x86Prog [] [.avx2] x86Call) (x86Caller x86Call)
      [.avx2] = false :=
  rfl

end GuardMutation
