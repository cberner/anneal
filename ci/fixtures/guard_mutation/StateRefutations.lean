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
# Negative Refutations for `Trusted.MirSemantics.State` Guards

Exercises every entry precondition and storage-liveness guard in
`Trusted/MirSemantics/State.lean`:

- `initState`: 64-bit `pointerWidthBits`, `mirProfileVersion = 1`, empty
  `callerMem`, non-empty `basicBlocks`, `argumentCount < locals.length`,
  `storageAnnotationsInBounds`, `discriminantTypesValid` (fieldless enum and
  `Ordering`), `castTypesValid`, `isSupportedScalarOrUnitTy`, and
  `checkArgsMatch`.
- `initLocalsLoop`: non-argument locals with any `StorageLive`/`StorageDead`
  annotation start `.dead` rather than live.

Static-admission witnesses place the malformed statement in an unreachable
basic block (`bb1`) while `bb0` returns cleanly, guaranteeing that `initState`
itself—not later execution—is the sole guard rejecting the program.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Minimal valid unit-returning program with a custom `pointerWidthBits` and
`mirProfileVersion`. -/
noncomputable def mkMetaProg (ptrBits profVer : Nat) : Program where
  scope := .unit
  pointerWidthBits := ptrBits
  mirProfileVersion := profVer
  bodies := [{
    argumentCount := 0
    locals := [.unit]
    basicBlocks := [{ statements := [], terminator := .return_ }]
  }]

/-- Guard `state_init_pointer_width_64`: `initState` rejects 32-bit target
programs with `.unsupported`. -/
theorem refute_state_init_pointer_width_64 :
    ReachesResult (mkMetaProg 32 1) queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed (mkMetaProg 32 1) queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `state_init_mir_profile_v1`: `initState` rejects non-v1 MIR profile
programs with `.unsupported`. -/
theorem refute_state_init_mir_profile_v1 :
    ReachesResult (mkMetaProg 64 2) queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed (mkMetaProg 64 2) queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Query carrying a non-empty `callerMem` allocation list. -/
noncomputable def queryNonEmptyCallerMem : Query := {
  args := []
  callerMem := ⟨[{
    allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := []
    live := true
  }]⟩
}

/-- Guard `state_init_empty_caller_mem`: `initState` rejects queries with
non-empty `callerMem` with `.unsupported`. -/
theorem refute_state_init_empty_caller_mem :
    ReachesResult (mkMetaProg 64 1) queryNonEmptyCallerMem
      (.fault .unsupported) ∧
    ¬ WellFormed (mkMetaProg 64 1) queryNonEmptyCallerMem :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program whose entry body has zero basic blocks. -/
noncomputable def progEmptyBasicBlocks : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 0
    locals := [.unit]
    basicBlocks := []
  }]

/-- Guard `state_init_nonempty_blocks`: `initState` itself rejects an entry
body with no basic blocks with `.error .unsupported`. -/
theorem refute_state_init_nonempty_blocks :
    initState progEmptyBasicBlocks queryEmpty = .error .unsupported :=
  rfl

/-- Program whose `argumentCount` equals `locals.length` (missing parameter
slot). -/
noncomputable def progArgCountOutOfBounds : Program :=
  mkSingleBlockProg 1 [.unit] [] .return_

/-- Guard `state_init_arg_count_lt_locals`: `initState` rejects
`argumentCount ≥ locals.length` with `.unsupported`. -/
theorem refute_state_init_arg_count_lt_locals :
    ReachesResult progArgCountOutOfBounds queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progArgCountOutOfBounds queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program with clean `bb0` return and an out-of-bounds `StorageLive 9` in
unreachable `bb1`. -/
noncomputable def progUnreachableOobStorageLive : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 0
    locals := [.unit]
    basicBlocks := [
      { statements := [], terminator := .return_ },
      { statements := [.storageLive 9], terminator := .return_ }
    ]
  }]

/-- Guard `state_init_storage_annotations_in_bounds`: `initState` rejects
out-of-bounds `StorageLive` annotations even in unreachable blocks. -/
theorem refute_state_init_storage_annotations_in_bounds :
    ReachesResult progUnreachableOobStorageLive queryEmpty
      (.fault .unsupported) ∧
    ¬ WellFormed progUnreachableOobStorageLive queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program with clean `bb0` return and an out-of-bounds `StorageDead 9` in
unreachable `bb1`. -/
noncomputable def progUnreachableOobStorageDead : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 0
    locals := [.unit]
    basicBlocks := [
      { statements := [], terminator := .return_ },
      { statements := [.storageDead 9], terminator := .return_ }
    ]
  }]

/-- Guard `state_storage_oob_marker_check`: `storageAnnotationsInBounds`
rejects out-of-bounds `StorageLive`/`StorageDead` markers. -/
theorem refute_state_storage_oob_marker_check :
    ReachesResult progUnreachableOobStorageDead queryEmpty
      (.fault .unsupported) ∧
    ¬ WellFormed progUnreachableOobStorageDead queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program with clean `bb0` return and an ill-typed enum `Discriminant`
destination (`i8` instead of `u8`) in unreachable `bb1`. -/
noncomputable def progUnreachableBadEnumDiscr : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 0
    locals := [i8Ty, .enum reprU8EnumTy]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨i8Ty, .scalar (BitVec.ofNat 128 0)⟩))
        ]
        terminator := .return_ },
      { statements := [.assign ⟨0, []⟩ (.discriminant ⟨1, []⟩)]
        terminator := .return_ }
    ]
  }]

/-- Guard `state_init_discriminant_types_valid`: `initState` rejects ill-typed
fieldless-enum `Discriminant` destinations even in unreachable blocks. -/
theorem refute_state_init_discriminant_types_valid :
    ReachesResult progUnreachableBadEnumDiscr queryEmpty
      (.fault .unsupported) ∧
    ¬ WellFormed progUnreachableBadEnumDiscr queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program with clean `bb0` return and an ill-typed `Ordering` `Discriminant`
destination (`u8` instead of `i8`) in unreachable `bb1`. -/
noncomputable def progUnreachableBadOrderingDiscr : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 0
    locals := [u8Ty, .ordering]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 0)⟩))
        ]
        terminator := .return_ },
      { statements := [.assign ⟨0, []⟩ (.discriminant ⟨1, []⟩)]
        terminator := .return_ }
    ]
  }]

/-- Guard `state_discr_ordering_type_check`: `discriminantTypesValid` rejects
ill-typed `Ordering` `Discriminant` destinations (`u8` vs `i8`). -/
theorem refute_state_discr_ordering_type_check :
    ReachesResult progUnreachableBadOrderingDiscr queryEmpty
      (.fault .unsupported) ∧
    ¬ WellFormed progUnreachableBadOrderingDiscr queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program with clean `bb0` return and an ill-typed `Cast(IntToInt)`
destination (`u8` destination with `u32` cast target) in unreachable `bb1`. -/
noncomputable def progUnreachableBadCast : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [{
    argumentCount := 0
    locals := [u8Ty, u32Ty]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 0)⟩))
        ]
        terminator := .return_ },
      { statements := [.assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) u32Ty)]
        terminator := .return_ }
    ]
  }]

/-- Guard `state_init_cast_types_valid`: `initState` rejects ill-typed
`Cast(IntToInt)` destinations even in unreachable blocks. -/
theorem refute_state_init_cast_types_valid :
    ReachesResult progUnreachableBadCast queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progUnreachableBadCast queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program with an unused `.ref` local and clean `()` return. -/
noncomputable def progUnsupportedLocalTy : Program :=
  mkSingleBlockProg 0 [.unit, .ref .shared u32Ty] [] .return_

/-- Guard `state_init_supported_local_types`: `initState` rejects bodies with
unsupported local types even when unused. -/
theorem refute_state_init_supported_local_types :
    ReachesResult progUnsupportedLocalTy queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progUnsupportedLocalTy queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- 1-arg `u32` program ignoring its argument and returning `()`. -/
noncomputable def progIgnoreU32Arg : Program :=
  mkSingleBlockProg 1 [.unit, u32Ty] [] .return_

/-- Guard `state_init_args_match_param_tys`: `initState` rejects a query whose
argument type (`bool`) disagrees with the parameter type (`u32`). -/
theorem refute_state_init_args_match_param_tys :
    ReachesResult progIgnoreU32Arg { args := [.bool true] }
      (.fault .unsupported) ∧
    ¬ WellFormed progIgnoreU32Arg { args := [.bool true] } :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program reading `.unit` local `_1` before its `StorageLive 1` statement.
Because `liveUninitSlot .unit` is already inhabited, only starting `_1` as
`.dead` causes the pre-`StorageLive` read to fault with `.undefined`. -/
noncomputable def progReadBeforeStorageLive : Program :=
  mkSingleBlockProg 0 [.unit, .unit]
    [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩)), .storageLive 1]

/-- Guard `state_init_annotated_local_starts_dead`: a non-argument local with a
`StorageLive` annotation starts `.dead`, so reading it before `StorageLive`
faults with `.undefined`. -/
theorem refute_state_init_annotated_local_starts_dead :
    ReachesResult progReadBeforeStorageLive queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progReadBeforeStorageLive queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Single-frame program invoking `u16::unchecked_add(65535, 1)` via
`TerminatorKind.sysrootCall`. -/
noncomputable def progSysrootAddUbRefute : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [
    {
      identity := "entry"
      argumentCount := 0
      locals := [.int .i16 false]
      basicBlocks := [
        {
          statements := []
          terminator := .sysrootCall
            { kind := .uncheckedAdd, width := .i16, signed := false }
            [.constant ⟨.int .i16 false, .scalar (BitVec.ofNat 128 65535)⟩,
             .constant ⟨.int .i16 false, .scalar (BitVec.ofNat 128 1)⟩]
            ⟨0, []⟩ (some 1) .continue_
        },
        {
          statements := []
          terminator := .return_
        }
      ]
    }
  ]

/-- Guard `state_sysroot_unchecked_add_ub`: `sysrootNumBinOp .uncheckedAdd` maps
to `.addUnchecked`, so overflowing `u16::unchecked_add` faults `.undefined`. -/
theorem refute_state_sysroot_unchecked_add_ub :
    ReachesResult progSysrootAddUbRefute queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progSysrootAddUbRefute queryEmpty :=
  refutes_wf_of_execFault (fuel := 4) rfl

/-- Single-frame program invoking `u16::unchecked_sub(0, 1)` via
`TerminatorKind.sysrootCall`. -/
noncomputable def progSysrootSubUbRefute : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [
    {
      identity := "entry"
      argumentCount := 0
      locals := [.int .i16 false]
      basicBlocks := [
        {
          statements := []
          terminator := .sysrootCall
            { kind := .uncheckedSub, width := .i16, signed := false }
            [.constant ⟨.int .i16 false, .scalar (BitVec.ofNat 128 0)⟩,
             .constant ⟨.int .i16 false, .scalar (BitVec.ofNat 128 1)⟩]
            ⟨0, []⟩ (some 1) .continue_
        },
        {
          statements := []
          terminator := .return_
        }
      ]
    }
  ]

/-- Guard `state_sysroot_unchecked_sub_ub`: `sysrootNumBinOp .uncheckedSub` maps
to `.subUnchecked`, so underflowing `u16::unchecked_sub` faults `.undefined`. -/
theorem refute_state_sysroot_unchecked_sub_ub :
    ReachesResult progSysrootSubUbRefute queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progSysrootSubUbRefute queryEmpty :=
  refutes_wf_of_execFault (fuel := 4) rfl

/-- Single-frame program invoking `u16::unchecked_mul(256, 256)` via
`TerminatorKind.sysrootCall`. -/
noncomputable def progSysrootMulUbRefute : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [
    {
      identity := "entry"
      argumentCount := 0
      locals := [.int .i16 false]
      basicBlocks := [
        {
          statements := []
          terminator := .sysrootCall
            { kind := .uncheckedMul, width := .i16, signed := false }
            [.constant ⟨.int .i16 false, .scalar (BitVec.ofNat 128 256)⟩,
             .constant ⟨.int .i16 false, .scalar (BitVec.ofNat 128 256)⟩]
            ⟨0, []⟩ (some 1) .continue_
        },
        {
          statements := []
          terminator := .return_
        }
      ]
    }
  ]

/-- Guard `state_sysroot_unchecked_mul_ub`: `sysrootNumBinOp .uncheckedMul` maps
to `.mulUnchecked`, so overflowing `u16::unchecked_mul` faults `.undefined`. -/
theorem refute_state_sysroot_unchecked_mul_ub :
    ReachesResult progSysrootMulUbRefute queryEmpty (.fault .undefined) ∧
    ¬ WellFormed progSysrootMulUbRefute queryEmpty :=
  refutes_wf_of_execFault (fuel := 4) rfl

/-- Two-frame program in which a safe entry body calls an intra-crate
`unsafe fn` that returns normally. -/
noncomputable def progUnsafeCalleeRefute : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  bodies := [
    {
      identity := "entry"
      argumentCount := 0
      locals := [u32Ty]
      basicBlocks := [
        {
          statements := []
          terminator := .call 1 [] ⟨0, []⟩ (some 1) .continue_
        },
        {
          statements := []
          terminator := .return_
        }
      ]
    },
    {
      identity := "callee"
      isUnsafe := true
      argumentCount := 0
      locals := [u32Ty]
      basicBlocks := [
        {
          statements := [
            .assign ⟨0, []⟩
              (.use (.constant ⟨u32Ty, .scalar (BitVec.ofNat 128 7)⟩))]
          terminator := .return_
        }
      ]
    }
  ]

/-- Guard `state_calls_admitted_unsafe_callee`: `callsAdmitted` rejects an
intra-crate `.call` to an `unsafe fn`, so `initState` fails closed with
`.unsupported` instead of running the callee without its safety contract. -/
theorem refute_state_calls_admitted_unsafe_callee :
    ReachesResult progUnsafeCalleeRefute queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progUnsafeCalleeRefute queryEmpty :=
  refutes_wf_of_execFault (fuel := 4) rfl

/-- Guard `state_v2_init_uses_entry_memory_for_args`: end-to-end Profile v2
`Program` execution where the caller passes a dangling raw pointer
`p : *const u8 = ⟨some 2, 0, .isize⟩` with empty `callerMem`, and the callee
promotes a stack local `_2 : u8 = 42` via `&raw const _2` before reading `*p`.
`initStateV2` must advance `nextAllocId` past `2` via `entryMemoryForArgsV2` so
`_2` receives `allocId = 3` and reading dangling `*p` faults `.fault .undefined`
(whereas falling back to `entryMemoryWithCaller` assigns `allocId = 2` to `_2`
and unsoundly returns `42`). -/
theorem refute_state_v2_init_uses_entry_memory_for_args :
    let rawU8Const : MirTy := .rawPtr .shared u8Ty
    let prog : Program := {
      scope := .unit
      pointerWidthBits := 64
      mirProfileVersion := 2
      bodies := [{
        argumentCount := 1
        locals := [u8Ty, rawU8Const, u8Ty, rawU8Const]
        basicBlocks := [{
          statements := [
            .storageLive 2,
            .assign { localId := 2, projection := [] }
              (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 42)⟩)),
            .storageLive 3,
            .assign { localId := 3, projection := [] }
              (.addressOf .shared { localId := 2, projection := [] }),
            .assign { localId := 0, projection := [] }
              (.use (.copy { localId := 1, projection := [.deref] }))
          ]
          terminator := .return_
        }]
        isUnsafe := true
        identity := "guard_mutation::dangling_raw_ptr_vs_stack_alloc"
      }]
    }
    (match initStateV2 prog
        { args := [.ptr ⟨some 2, 0, .isize⟩], callerMem := { allocations := [] } } with
     | .ok s0 =>
       match evalStepV2 prog s0 with
       | .step s1 =>
         match evalStepV2 prog s1 with
         | .step s2 =>
           match evalStepV2 prog s2 with
           | .step s3 =>
             match evalStepV2 prog s3 with
             | .step s4 => evalStepV2 prog s4 = .fault .undefined
             | _ => False
           | _ => False
         | _ => False
       | _ => False
     | .error _ => False) :=
  rfl

/-- Guard `state_v2_vec_counts_as_ref`: a `Vec` local counts as a reference,
so a body holding one may not also hold a raw pointer that could reach the
model-internal handle bytes. -/
theorem refute_state_v2_vec_counts_as_ref :
    bodyMixesRefsAndRawPtrsV2
        { argumentCount := 0,
          locals := [.unit, .vec (.int .i8 false), .rawPtr .shared (.int .i8 false)],
          basicBlocks := [] } = true :=
  rfl

/-- Guard `state_v2_struct_has_ref`: `tyHasRefV2` recurses into `.struct_`
fields, so a struct carrying a reference field cannot share a body with a raw
pointer local under `bodyMixesRefsAndRawPtrsV2`. -/
theorem refute_state_v2_struct_has_ref :
    bodyMixesRefsAndRawPtrsV2
        { argumentCount := 0,
          locals := [.unit,
            .struct_ ⟨910, 8, 3, [0]⟩ [.ref .shared (.int .i8 false)],
            .rawPtr .shared (.int .i8 false)],
          basicBlocks := [] } = true :=
  rfl

/-- Guard `state_v2_init_vtable_coherence`: `initStateV2` rejects an entry body
whose `vtables` table disagrees with `p.vtables`. -/
theorem refute_state_v2_init_vtable_coherence :
    let vt : VTableDesc := {
      traitId := 0
      concreteTy := u32Ty
      size := 4
      alignLog2 := 2
      methods := []
    }
    let body : Body := {
      argumentCount := 0
      locals := [.unit]
      basicBlocks := [{ statements := [], terminator := .return_ }]
      identity := "guard_mutation::incoherent_entry_vtables"
      vtables := []
    }
    let prog : Program := {
      scope := .crate
      pointerWidthBits := 64
      mirProfileVersion := 2
      bodies := [body]
      entryDefId := 0
      vtables := [vt]
    }
    initStateV2 prog { args := [], callerMem := ⟨[]⟩ } = .error .unsupported :=
  rfl

-- A path zip moves as a whole. Its slices, offset and limit are
-- private iterator state, including behind the borrow used by next.
theorem refute_ordered_cursor_zip_local :
    let word := MirTy.int .isize false
    let frame := MirTy.struct_ ⟨82, 16, 3, [0, 8]⟩
      [.opaqueHandle ⟨81, 4, 2, []⟩, word]
    let view := MirTy.ref .shared (.slice frame)
    let zip := MirTy.struct_ ⟨4294967296, 48, 3, [0, 16, 32, 40]⟩
      [view, view, word, word]
    let valid (t : MirTy) (n : Nat) (stmt : StatementKind) :=
      bodyIteratorUsesValidV2 {
        argumentCount := n
        locals := [.unit, t, t]
        basicBlocks := [{ statements := [stmt], terminator := .return_ }]
      }
    valid zip 0 (.assign ⟨2, []⟩ (.use (.move ⟨1, []⟩))) = true ∧
    valid zip 0 (.placeMention ⟨1, [.field 2 word]⟩) = false ∧
    valid zip 1 .nop = false ∧
    valid (.ref .mut zip) 0
      (.placeMention ⟨1, [.deref, .field 0 view]⟩) = false ∧
    valid (.tuple [zip]) 0 .nop = false :=
  by decide +kernel

theorem refute_cursor_local_confinement :
    let elem := MirTy.int .i8 false
    let field := MirTy.ref .shared (.slice elem)
    let cursor := MirTy.struct_ ⟨4294967296, 16, 3, [0]⟩ [field]
    let regular := MirTy.struct_ ⟨1, 16, 3, [0]⟩ [field]
    let mk (t : MirTy) (n : Nat) (stmt : StatementKind) (term : TerminatorKind) : Body := {
      argumentCount := n
      locals := [.unit, t, t]
      basicBlocks := [{ statements := [stmt], terminator := term }]
    }
    let peek := StatementKind.placeMention ⟨1, [.field 0 field]⟩
    bodyIteratorUsesValidV2 (mk cursor 0 peek .return_) = false ∧
    bodyIteratorUsesValidV2 (mk cursor 1 .nop .return_) = false ∧
    bodyIteratorUsesValidV2 (mk cursor 0 .nop
      (.call 0 [.move ⟨1, []⟩] ⟨0, []⟩ (some 0) .unreachable)) = false ∧
    bodyIteratorUsesValidV2 (mk cursor 0
      (.assign ⟨2, []⟩ (.use (.move ⟨1, []⟩))) .return_) = true ∧
    bodyIteratorUsesValidV2 (mk (.tuple [cursor]) 0 .nop .return_) = false ∧
    bodyIteratorUsesValidV2 (mk (.option (.ref .mut cursor)) 0 .nop .return_) = false ∧
    bodyIteratorUsesValidV2 (mk regular 0 peek .return_) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### `neonArrayAccessV2` -/

noncomputable def neonU8 : MirTy := .int .i8 false
noncomputable def neonU64 : MirTy := .int .i64 false
noncomputable def neonU8x16 : MirTy := .simd (.int .i8 false) 16 4
noncomputable def neonU64x2 : MirTy := .simd (.int .i64 false) 2 4

/-- First block: local `q` gets the element pointer of the borrowed array. -/
noncomputable def neonBorrowBlock (q : Nat) (m : Mutability) (elem : MirTy) :
    BasicBlock := {
  statements := [
    .storageLive (q + 2),
    .assign ⟨q + 2, []⟩ (.ref m ⟨1, [.deref]⟩),
    .assign ⟨q + 1, []⟩
      (.cast .unsize (.move ⟨q + 2, []⟩) (.ref m (.slice elem)))]
  terminator := .coreCall
    (match m with
      | .shared => .sliceAsPtr elem
      | .mut => .sliceAsMutPtr elem)
    [.move ⟨q + 1, []⟩] ⟨q, []⟩ (some 1) .continue_
}

/-- Second block of a load through the pointer in local `a`. -/
noncomputable def neonLoadBlock (a : Nat) (vec : MirTy) : BasicBlock := {
  statements := []
  terminator := .coreCall (.neonLd1 vec) [.move ⟨a, []⟩] ⟨0, []⟩ (some 2)
    .continue_
}

/-- Second block of a store of local `b` through the pointer in local `a`.
Local `c` gets a copy of the value parameter. -/
noncomputable def neonStoreBlock (a b c : Nat) (vec : MirTy) : BasicBlock := {
  statements := [.assign ⟨c, []⟩ (.use (.copy ⟨2, []⟩))]
  terminator := .coreCall (.neonSt1 vec) [.move ⟨a, []⟩, .move ⟨b, []⟩] ⟨0, []⟩
    (some 2) .continue_
}

noncomputable def neonDoneBlock : BasicBlock :=
  { statements := [], terminator := .return_ }

/-- A load of `vec` from `&[elem; n]` with the given last two blocks. -/
noncomputable def neonLoadBody (elem : MirTy) (n : Nat) (vec : MirTy)
    (access done : BasicBlock) : Body := {
  argumentCount := 1
  locals := [vec, .ref .shared (.array elem n), .rawPtr .shared elem,
    .ref .shared (.slice elem), .ref .shared (.array elem n)]
  basicBlocks := [neonBorrowBlock 2 .shared elem, access, done]
  identity := "guard_mutation::neon_load"
}

/-- A store of `vec` to `&mut [elem; n]` with the given second block. -/
noncomputable def neonStoreBody (elem : MirTy) (n : Nat) (vec : MirTy)
    (access : BasicBlock) : Body := {
  argumentCount := 2
  locals := [.unit, .ref .mut (.array elem n), vec, .rawPtr .mut elem,
    .ref .mut (.slice elem), .ref .mut (.array elem n), vec]
  basicBlocks := [neonBorrowBlock 3 .mut elem, access, neonDoneBlock]
  identity := "guard_mutation::neon_store"
}

/-- Anti-overreach canary: the three modeled transfers have the form. -/
theorem positive_state_v2_neon_array_access :
    singleArrayAccessV2 (neonLoadBody neonU8 16 neonU8x16
        (neonLoadBlock 2 neonU8x16) neonDoneBlock) = true ∧
      singleArrayAccessV2 (neonLoadBody neonU64 2 neonU64x2
        (neonLoadBlock 2 neonU64x2) neonDoneBlock) = true ∧
      singleArrayAccessV2 (neonStoreBody neonU64 2 neonU64x2
        (neonStoreBlock 3 6 6 neonU64x2)) = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `state_v2_neon_transfer_store_u8`: no store of bytes is modeled. -/
theorem refute_state_v2_neon_transfer_store_u8 :
    neonTransferV2 .mut neonU8x16 = none :=
  rfl

/-- Guards `state_v2_neon_load_arg_count` and `state_v2_neon_load_locals`: the
array reference is the only parameter, and there is no further local. -/
theorem refute_state_v2_neon_load_signature :
    let load := neonLoadBody neonU64 2 neonU64x2 (neonLoadBlock 2 neonU64x2)
      neonDoneBlock
    neonArrayAccessV2 { load with
        argumentCount := 0
        basicBlocks := [neonBorrowBlock 1 .shared neonU64,
          neonLoadBlock 1 neonU64x2, neonDoneBlock] } = false ∧
      neonArrayAccessV2 { load with locals := load.locals ++ [.unit] } =
        false :=
  ⟨rfl, rfl⟩

/-- Guards `state_v2_neon_store_arg_count`, `state_v2_neon_store_unit`, and
`state_v2_neon_store_locals`: the same for a store, which returns nothing. -/
theorem refute_state_v2_neon_store_signature :
    let store := neonStoreBody neonU64 2 neonU64x2
      (neonStoreBlock 3 6 6 neonU64x2)
    neonArrayAccessV2 { store with
        argumentCount := 1
        basicBlocks := [neonBorrowBlock 2 .mut neonU64,
          neonStoreBlock 2 5 5 neonU64x2, neonDoneBlock] } = false ∧
      neonArrayAccessV2 { store with
        locals := neonU64x2 :: store.locals.drop 1 } = false ∧
      neonArrayAccessV2 { store with locals := store.locals ++ [.unit] } =
        false :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `state_v2_neon_array_element`, `state_v2_neon_array_length`, and
`state_v2_neon_array_transfer`: the array has the lanes of a vector that a
modeled instruction transfers. -/
theorem refute_state_v2_neon_array_size :
    let u32x2 := MirTy.simd (.int .i32 false) 2 3
    neonArrayAccessV2 (neonLoadBody (.int .i64 true) 2 neonU64x2
        (neonLoadBlock 2 neonU64x2) neonDoneBlock) = false ∧
      neonArrayAccessV2 (neonLoadBody neonU64 1 neonU64x2
        (neonLoadBlock 2 neonU64x2) neonDoneBlock) = false ∧
      neonArrayAccessV2 (neonLoadBody (.int .i32 false) 2 u32x2
        (neonLoadBlock 2 u32x2) neonDoneBlock) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `state_v2_neon_load_stmts`, `state_v2_neon_load_pointer`, and
`state_v2_neon_load_type`: the block of a load only loads the vector through
the element pointer. -/
theorem refute_state_v2_neon_load_use :
    let body := fun access =>
      neonLoadBody neonU64 2 neonU64x2 access neonDoneBlock
    neonArrayAccessV2 (body { neonLoadBlock 2 neonU64x2 with
        statements := [.nop] }) = false ∧
      neonArrayAccessV2 (body (neonLoadBlock 1 neonU64x2)) = false ∧
      neonArrayAccessV2 (body (neonLoadBlock 2 neonU8x16)) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `state_v2_neon_store_pointer`, `state_v2_neon_store_value`,
`state_v2_neon_store_type`, and `state_v2_neon_store_copy`: the block of a
store only stores the copied parameter through the element pointer. -/
theorem refute_state_v2_neon_store_use :
    let body := neonStoreBody neonU64 2 neonU64x2
    neonArrayAccessV2 (body (neonStoreBlock 1 6 6 neonU64x2)) = false ∧
      neonArrayAccessV2 (body (neonStoreBlock 3 2 2 neonU64x2)) = false ∧
      neonArrayAccessV2 (body (neonStoreBlock 3 6 6 neonU8x16)) = false ∧
      neonArrayAccessV2 (body (neonStoreBlock 3 6 2 neonU64x2)) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `state_v2_neon_no_cleanup`, `state_v2_neon_borrow`,
`state_v2_neon_done_stmts`, and `state_v2_neon_done_return`: no block is a
cleanup block, the first block only derives the pointer, and the last block
only returns. -/
theorem refute_state_v2_neon_blocks :
    let access := neonLoadBlock 2 neonU64x2
    let load := neonLoadBody neonU64 2 neonU64x2 access
    let borrow := neonBorrowBlock 2 .shared neonU64
    neonArrayAccessV2 (neonLoadBody neonU64 2 neonU64x2
        { access with cleanup := true } neonDoneBlock) = false ∧
      neonArrayAccessV2 { load neonDoneBlock with
        basicBlocks := [
          { borrow with statements := borrow.statements ++ [.nop] },
          access, neonDoneBlock] } = false ∧
      neonArrayAccessV2 (load { neonDoneBlock with statements := [.nop] }) =
        false ∧
      neonArrayAccessV2 (load { neonDoneBlock with
        terminator := .unreachable }) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The sole shared byte view needs no pairwise check against another
parameter. A second parameter could alias its bytes exclusively. -/
noncomputable def byteViewBody : Body := {
  argumentCount := 1
  locals := [.unit, .ref .shared (.ref .shared (.slice (.int .i8 false))),
    .ref .mut (.slice (.int .i8 false))]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  isUnsafe := false
  identity := "guard_mutation::byte_view"
}

private def borrowedBound (t : MirTy) : MirTy :=
  .adtEnum ⟨11, 24, 3, .isize, true, [0, 1, 2], 0, .i64, false, 0, 2, .direct⟩
    [.struct_ ⟨12, 24, 3, [8]⟩ [t], .struct_ ⟨13, 24, 3, [8]⟩ [t],
     .struct_ ⟨14, 24, 3, []⟩ []]

/-- A reborrowed key must come from a sole matching shared Bound. -/
theorem refute_m2_bound_signature :
    let slice := MirTy.ref .shared (.slice (.int .i8 false))
    let vec := MirTy.ref .shared (.vec (.int .i8 false))
    let borrow := fun t => borrowedBound (.ref .shared t)
    let input := fun t => MirTy.ref .shared (borrowedBound t)
    let b := fun key out =>
      { byteViewBody with locals := [borrow out, input key, .unit] }
    bodyHasNestedRefSignatureV2 (b slice slice) = false ∧
    bodyHasNestedRefSignatureV2 (b vec vec) = false ∧
    bodyHasNestedRefSignatureV2 (b slice vec) = true ∧
    bodyHasNestedRefSignatureV2 { b slice slice with isExternal := true } = true ∧
    bodyHasNestedRefSignatureV2 { b vec vec with argumentCount := 2 } = true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem admit_state_single_byte_view_parameter :
    bodyHasNestedRefSignatureV2 byteViewBody = false := rfl

theorem refute_state_single_byte_view_parameter :
    bodyHasNestedRefSignatureV2 { byteViewBody with argumentCount := 2 } =
      true := rfl

theorem refute_state_nested_byte_view_return :
    bodyHasNestedRefSignatureV2 { byteViewBody with
      locals := [.ref .shared (.ref .shared (.slice (.int .i8 false))),
        .ref .shared (.ref .shared (.slice (.int .i8 false)))] } = true := rfl

theorem refute_state_stub_byte_view_parameter :
    bodyHasNestedRefSignatureV2 { byteViewBody with isExternal := true } =
      true := rfl

/-- Four wrappers and a shared byte Arc occupy a single allocation.
The stored Arc pointer must retain the backing allocation's root tag,
even though the chain has more links than there are allocations. -/
theorem refute_state_seeds_deep_arc :
    let arc := MirTy.struct_ ⟨8589934593, 16, 3, [0]⟩
      [.rawPtr .shared (.slice (.int .i8 false))]
    let wrapper := fun (id : Nat) (t : MirTy) =>
      MirTy.struct_ ⟨id, 8, 3, [0]⟩ [.ref .shared t]
    let chain := wrapper 1 (wrapper 2 (wrapper 3 (wrapper 4 arc)))
    let link := fun (off : UInt64) =>
      match encodeValV2 .little (.ref .shared (.int .i8 false))
          (.ptr ⟨some 1, off, .isize⟩) with
      | .ok bs => bs
      | .error _ => []
    let last := match encodeValV2 .little arc
        (.tuple [.slicePtr ⟨some 2, 0, .isize⟩ 0]) with
      | .ok bs => bs
      | .error _ => []
    let bytes := link 8 ++ link 16 ++ link 24 ++ link 32 ++ last
    let cm : CallerMemory := ⟨[⟨1, 3, .shared, bytes, true⟩,
      ⟨2, 3, .shared, List.replicate 16 (.init 1 none), true⟩]⟩
    let m := entryMemoryWithCaller cm
    let args := [Val.ptr ⟨some 1, 0, .isize⟩]
    let ts := [MirTy.ref .shared chain]
    let tags := tbSeedEntryMemTags [(1, 1), (2, 2)] m ts args []
    entryRefsValidTb { localFacts := [] } m 1 ts args = true ∧
      tbLookupMemTag 1 32 tags = some 2 :=
  by decide +kernel

/-- The mutable root loan and the reader slot are in different
allocations. The backing slice still has to avoid the root. -/
theorem refute_m2_review_reader_backing :
    let view := MirTy.struct_ ⟨14, 16, 3, [0]⟩ [.ref .shared (.slice (.int .i8 false))]
    let bytes := match encodeValV2 .little view
        (.tuple [.slicePtr ⟨some 2, 0, .isize⟩ 1]) with
      | .ok bs => bs
      | .error _ => []
    let m := entryMemoryWithCaller ⟨[⟨1, 3, .shared, bytes, true⟩,
      ⟨2, 0, .mut, [.init 8 none, .init 9 none], true⟩]⟩
    let check := fun implicitWrites offset =>
      spansPairwiseDisjoint ((true, 2, offset, 1) :: tbEntryValueSpans
        { implicitWrites := implicitWrites } m 1 [.ref .shared view] [.ptr ⟨some 1, 0, .isize⟩])
    check true 0 = false ∧ check true 1 = true ∧
    check false 0 = false ∧ check false 1 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A pointer to a slice of stored pairs reaches borrowed bytes, even
though the pair owns no heap buffer. A plain byte slice has no handles. -/
theorem refute_m2_pair_slice_pointer :
    let bytes := MirTy.ref .shared (.slice (.int .i8 false))
    let pair := MirTy.struct_ ⟨30064771072, 32, 3, [0, 16]⟩ [bytes, bytes]
    let body := fun t => { byteViewBody with
      locals := [.unit, .rawPtr .shared (.slice t)] }
    tyHasHeapHandleTb pair = false ∧
    isSupportedV2LocalTy (.rawPtr .shared (.slice pair)) = false ∧
    bodyMixesHeapHandleAndRawPtrTb (body pair) = true ∧
    bodyMixesHeapHandleAndRawPtrTb (body (.int .i8 false)) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

end GuardMutation
