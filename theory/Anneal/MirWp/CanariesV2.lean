-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.MirWp.Core

public section

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics

/-!
# Profile v2 Non-Vacuity Canaries

`ExecSoundnessClaimV2 execProgV2` (proved by `wellFormed_and_spec_of_execV2`)
says that `execProgV2 p fuel q post` implies `SatisfiesPostV2 p q post`,
`¬ DivergesV2 p q`, and a terminating `BehaviorV2` satisfying `post`. These
canaries show, on concrete Profile v2 programs, that none of those
predicates is trivially true or trivially false:

- `canary_v2_positive_raw_load`: a raw-pointer load from caller memory is
  `WellFormedV2`, has exactly the expected `BehaviorV2`, does not diverge,
  and satisfies its postcondition, while `execProgV2` rejects a wrong
  postcondition.
- `canary_v2_negative_null_load`: the same body given a null pointer reaches
  `.fault .undefined`, so it is not `WellFormedV2`, satisfies no
  `SatisfiesPostV2` postcondition, and no `execProgV2` premise holds for it.
- `canary_v2_diverges_spin`: a body that jumps to itself forever is
  `WellFormedV2` and satisfies even the postcondition `False`, yet
  `DivergesV2` holds and no `execProgV2` premise holds for it. So the
  `¬ DivergesV2` conjunct of the claim is what excludes it.

These are theory-only theorems; they pin no trusted claim. `anneal-audit`
replays every `theory/` module, so a semantics change that falsified one of
them would fail the audit.
-/

/-- Unsafe Profile v2 body `_0 = copy (*_1)` for `_1 : *const u8`. -/
noncomputable def bodyV2LoadU8 : Body := {
  argumentCount := 1
  locals := [.int .i8 false, .rawPtr .shared (.int .i8 false)]
  basicBlocks := [{
    statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref]⟩))]
    terminator := .return_
  }]
  isUnsafe := true
  identity := "canary_v2_load_u8"
}

/-- Profile v2 program whose entry body is `bodyV2LoadU8`. -/
noncomputable def progV2LoadU8 : Program := {
  bodies := [bodyV2LoadU8]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .unit
}

/-- Caller memory holding the read-only byte `42` in allocation `1`. -/
noncomputable def callerMemV2Byte42 : CallerMemory := {
  allocations := [{
    allocId := 1
    alignLog2 := 0
    mutability := .shared
    bytes := [.init 42 none]
    live := true
  }]
}

/-- Query passing a pointer to the byte in `callerMemV2Byte42`. -/
noncomputable def queryV2Load42 : Query := {
  args := [.ptr ⟨some 1, 0, .isize⟩]
  callerMem := callerMemV2Byte42
}

/-- Query passing a null pointer without provenance. -/
noncomputable def queryV2LoadNull : Query := {
  args := [.ptr ⟨none, 0, .isize⟩]
}

/-- The terminal outcome of `progV2LoadU8` on `queryV2Load42`. -/
noncomputable def outV2Load42 : TerminalOut :=
  .returned ⟨u8Val 42, callerMemV2Byte42⟩

/-- Safe Profile v2 body whose only block jumps to itself. -/
noncomputable def bodyV2Spin : Body := {
  argumentCount := 0
  locals := [.unit]
  basicBlocks := [{ statements := [], terminator := .goto 0 }]
  identity := "canary_v2_spin"
}

/-- Profile v2 program whose entry body is `bodyV2Spin`. -/
noncomputable def progV2Spin : Program := {
  bodies := [bodyV2Spin]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .unit
}

/-- Positive canary: loading through a valid `*const u8` is well-formed,
returns exactly `42` with caller memory unchanged, does not diverge, and
satisfies `· = outV2Load42`. `execProgV2` also rejects the postcondition that
the load returns `41`, so the premise of `ExecSoundnessClaimV2` is not
trivially true. -/
theorem canary_v2_positive_raw_load :
    WellFormedV2 progV2LoadU8 queryV2Load42 ∧
    BehaviorV2 progV2LoadU8 queryV2Load42 outV2Load42 ∧
    ¬ DivergesV2 progV2LoadU8 queryV2Load42 ∧
    SatisfiesPostV2 progV2LoadU8 queryV2Load42 (fun o => o = outV2Load42) ∧
    ¬ execProgV2 progV2LoadU8 2 queryV2Load42
      (fun o => o = .returned ⟨u8Val 41, callerMemV2Byte42⟩) := by
  have h := spec_and_behaviorV2_of_exec_eq (p := progV2LoadU8)
    (q := queryV2Load42) (fuel := 2) (out := outV2Load42) rfl
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 _ rfl, ?_⟩
  intro h_wrong
  -- `execProgV2` reduces to the equation `outV2Load42 = .returned ⟨41, _⟩`;
  -- comparing the returned bits refutes it.
  have h_bits := congrArg
    (fun o : TerminalOut => match o with
      | .returned ⟨.scalar sv, _⟩ => sv.bits.toNat
      | _ => 0) h_wrong
  exact absurd h_bits (by decide)

/-- The single `StepV2` of `progV2LoadU8` on `queryV2LoadNull` faults with
`.undefined`: a provenance-free pointer may only be dereferenced at a
non-null address for a zero-sized pointee. -/
theorem progV2LoadU8_null_faults :
    ∃ s₀ : State, initStateV2 progV2LoadU8 queryV2LoadNull = .ok s₀ ∧
      evalStepV2 progV2LoadU8 s₀ = .fault .undefined :=
  ⟨_, rfl, rfl⟩

/-- Negative canary: dereferencing a null `*const u8` reaches
`.fault .undefined`, so `(progV2LoadU8, queryV2LoadNull)` is not
`WellFormedV2`, satisfies no postcondition, and no `execProgV2` premise holds
for it. -/
theorem canary_v2_negative_null_load :
    ReachesResultV2 progV2LoadU8 queryV2LoadNull (.fault .undefined) ∧
    ¬ WellFormedV2 progV2LoadU8 queryV2LoadNull ∧
    (∀ post : TerminalOut → Prop,
      ¬ SatisfiesPostV2 progV2LoadU8 queryV2LoadNull post) ∧
    (∀ (fuel : Nat) (post : TerminalOut → Prop),
      ¬ execProgV2 progV2LoadU8 fuel queryV2LoadNull post) := by
  let ⟨s₀, h_init, h_step⟩ := progV2LoadU8_null_faults
  have h_reach :
      ReachesResultV2 progV2LoadU8 queryV2LoadNull (.fault .undefined) := by
    unfold ReachesResultV2
    rw [h_init]
    have hNe : evalStepV2 progV2LoadU8 s₀ ≠ .fault .unsupported := by
      rw [h_step]; intro h; cases h
    exact ⟨s₀, ReachesV2.refl s₀, 0, validChoiceV2_zero _ _,
      by rw [evalStepV2Choice_eq_of_ne_unsupported 0 hNe, h_step]⟩
  have h_nwf : ¬ WellFormedV2 progV2LoadU8 queryV2LoadNull :=
    fun h_wf => h_wf.2 .undefined h_reach
  refine ⟨h_reach, h_nwf, fun _ h_sat => h_nwf h_sat.1, ?_⟩
  intro fuel post h_exec
  unfold execProgV2 at h_exec
  rw [h_init] at h_exec
  cases fuel with
  | zero => exact h_exec
  | succ n =>
    change (match evalStepV2 progV2LoadU8 s₀ with
      | .step st' => execOutcomeStateV2 progV2LoadU8 post (fun _ => False) n st'
      | .done out => post out
      | .fault _ => False) at h_exec
    rw [h_step] at h_exec
    exact h_exec

/-- A state that steps to itself reaches only itself. -/
theorem reachesV2_of_self_step {p : Program} {s₀ : State}
    (h_step : evalStepV2 p s₀ = .step s₀) :
    ∀ {s₁ s : State}, ReachesV2 p s₁ s → s₁ = s₀ → s = s₀ := by
  intro s₁ s h_r
  induction h_r with
  | refl => intro h; exact h
  | @tail s₂ s₃ _ h_last ih =>
    intro h
    have h_mid := ih h
    subst h_mid
    let ⟨c, _, h_eval⟩ := h_last
    rw [evalStepV2Choice_eq_of_ne_unsupported c (by rw [h_step]; intro hx; cases hx), h_step] at h_eval
    injection h_eval with h_eq
    exact h_eq.symm

/-- The initial state of `progV2Spin` steps to itself. -/
theorem progV2Spin_self_step :
    ∃ s₀ : State, initStateV2 progV2Spin queryEmpty = .ok s₀ ∧
      evalStepV2 progV2Spin s₀ = .step s₀ :=
  ⟨_, rfl, rfl⟩

/-- Divergence canary: `progV2Spin` is `WellFormedV2` and vacuously satisfies
the postcondition `False` (it has no terminal behavior), yet `DivergesV2`
holds and no `execProgV2` premise holds for it. So `SatisfiesPostV2` alone
does not imply termination, and the `¬ DivergesV2` conjunct of
`ExecSoundnessClaimV2` is not redundant. -/
theorem canary_v2_diverges_spin :
    WellFormedV2 progV2Spin queryEmpty ∧
    SatisfiesPostV2 progV2Spin queryEmpty (fun _ => False) ∧
    DivergesV2 progV2Spin queryEmpty ∧
    (∀ (fuel : Nat) (post : TerminalOut → Prop),
      ¬ execProgV2 progV2Spin fuel queryEmpty post) := by
  let ⟨s₀, h_init, h_step⟩ := progV2Spin_self_step
  -- Every reachable state is `s₀`.
  have h_only : ∀ s, ReachesV2 progV2Spin s₀ s → s = s₀ :=
    fun _ h_r => reachesV2_of_self_step h_step h_r rfl
  -- No reachable state terminates or faults.
  have h_no_end : ∀ res, ReachesResultV2 progV2Spin queryEmpty res →
      res = .step s₀ := by
    intro res h_res
    unfold ReachesResultV2 at h_res
    rw [h_init] at h_res
    let ⟨s, h_r, c, _, h_eval⟩ := h_res
    rw [h_only s h_r] at h_eval
    have hNe : evalStepV2 progV2Spin s₀ ≠ .fault .unsupported := by
      rw [h_step]; intro h; cases h
    rw [evalStepV2Choice_eq_of_ne_unsupported c hNe, h_step] at h_eval
    exact h_eval.symm
  have h_wf : WellFormedV2 progV2Spin queryEmpty := by
    refine ⟨⟨s₀, h_init, fun s _ => ⟨0, validChoiceV2_zero _ s⟩⟩, ?_⟩
    intro k h_fault
    cases h_no_end _ h_fault
  refine ⟨h_wf, ⟨h_wf, fun out h_b => ?_⟩, ?_, ?_⟩
  · cases h_no_end _ h_b
  · have hNe : evalStepV2 progV2Spin s₀ ≠ .fault .unsupported := by
      rw [h_step]; intro h; cases h
    exact ⟨s₀, h_init, fun _ => s₀, rfl, fun _ =>
      ⟨0, validChoiceV2_zero _ _, by rw [evalStepV2Choice_eq_of_ne_unsupported 0 hNe, h_step]⟩⟩
  · intro fuel post h_exec
    unfold execProgV2 at h_exec
    rw [h_init] at h_exec
    induction fuel with
    | zero => exact h_exec
    | succ n ih =>
      change (match evalStepV2 progV2Spin s₀ with
        | .step st' => execOutcomeStateV2 progV2Spin post (fun _ => False) n st'
        | .done out => post out
        | .fault _ => False) at h_exec
      rw [h_step] at h_exec
      exact ih h_exec

namespace ArrayAccess

/-- The four-block load and store captured for
`read_unaligned(d.as_ptr().cast::<u64>())` and
`write_unaligned(d.as_mut_ptr().cast::<u64>(), x)`. -/
@[expose] noncomputable def transfer (m : Mutability) (n : Nat)
    (w : IntWidth := .i8) (word : MirTy := .int .i64 false)
    (extra : List StatementKind := []) : Body :=
  let elem := MirTy.int w false
  let array := MirTy.ref m (.array elem n)
  let slice := MirTy.ref m (.slice elem)
  let write := Mutability.beq m .mut
  let p := if write then 3 else 2
  let ptr := if write then CoreCallOp.sliceAsMutPtr elem else .sliceAsPtr elem
  let args := if write then [MirTy.unit, array, word] else [word, array]
  let temps := [MirTy.rawPtr m word, .rawPtr m elem, slice, array]
  let moved := fun i => Operand.move ⟨i, []⟩
  let call := fun op xs dst bb =>
    TerminatorKind.coreCall op xs ⟨dst, []⟩ (some bb) .continue_
  { argumentCount := if write then 2 else 1
    identity := if write then "store" else "load"
    locals := args ++ temps ++ (if write then [word] else [])
    basicBlocks := [
      { statements := [
          .storageLive p, .storageLive (p + 1), .storageLive (p + 2),
          .storageLive (p + 3),
          .assign ⟨p + 3, []⟩ (.ref m ⟨1, [.deref]⟩),
          .assign ⟨p + 2, []⟩ (.cast .unsize (moved (p + 3)) slice),
          .storageDead (p + 3)]
        terminator := call ptr [moved (p + 2)] (p + 1) 1 },
      { statements := extra ++ [.storageDead (p + 2)]
        terminator := call (.ptrCast m) [moved (p + 1)] p 2 },
      { statements := .storageDead (p + 1) :: (if write then
          [.storageLive 7, .assign ⟨7, []⟩ (.use (.copy ⟨2, []⟩))] else [])
        terminator := if write then
          call (.ptrWriteUnaligned word) [moved p, moved 7] 0 3
        else call (.ptrReadUnaligned .shared word) [moved p] 0 3 },
      { statements := if write then [.storageDead 7, .storageDead 3]
          else [.storageDead 2]
        terminator := .return_ }] }

@[expose] noncomputable def program (m : Mutability) : Program :=
  { bodies := [transfer m 8], pointerWidthBits := 64, mirProfileVersion := 2,
    scope := .unit }

/-- The access starts at offset one, ends at the allocation boundary, and
must leave the preceding sentinel byte untouched. -/
@[expose] noncomputable def memory (v : UInt8) : CallerMemory :=
  ⟨[{ allocId := 1, alignLog2 := 0, mutability := .mut
      bytes := .init 31 none :: .init v none :: List.replicate 7 (.init 0 none) }]⟩

@[expose] noncomputable def ptr : Val := .ptr ⟨some 1, 1, .isize⟩

theorem load :
    let q : Query := ⟨[ptr], memory 7⟩
    let out := TerminalOut.returned
      ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 7⟩, memory 7⟩
    BodyStaticAdmittedV2 (program .shared) (transfer .shared 8) = true ∧
    WellFormedV2 (program .shared) q ∧ BehaviorV2 (program .shared) q out := by
  intro q out
  have h := spec_and_behaviorV2_of_exec_eq (p := program .shared)
    (q := q) (fuel := 32) (out := out) rfl
  exact ⟨rfl, h.1, h.2.1⟩

theorem store :
    let q : Query :=
      ⟨[ptr, .scalar ⟨.i64, false, BitVec.ofNat 128 8⟩], memory 7⟩
    let out := TerminalOut.returned ⟨.unit, memory 8⟩
    BodyStaticAdmittedV2 (program .mut) (transfer .mut 8) = true ∧
    WellFormedV2 (program .mut) q ∧ BehaviorV2 (program .mut) q out := by
  intro q out
  have h := spec_and_behaviorV2_of_exec_eq (p := program .mut)
    (q := q) (fuel := 32) (out := out) rfl
  exact ⟨rfl, h.1, h.2.1⟩

/-- A valid array reference guarantees access to the entire span. Reading
integer bits that carry provenance still fails closed when the raw call is
not executed in its `singleArrayAccessV2` body. -/
theorem reject_provenance :
    let mem : CallerMemory :=
      ⟨[{ allocId := 1, alignLog2 := 0, mutability := .mut
          bytes := .init 31 none :: .init 7 (some 1) ::
            List.replicate 7 (.init 0 none) }]⟩
    let word := MirTy.int .i64 false
    ValidEntryArgsV2 (transfer .shared 8) ⟨[ptr], mem⟩ ∧
      execCoreCallOp (entryMemoryWithCaller mem)
        (.ptrReadUnaligned .shared word) [(.rawPtr .shared word, ptr)] word =
        .error .unsupported :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The refusal belongs to the core call. A place read through a raw pointer
decodes the payload of the same marked byte. -/
theorem raw_place_read_provenance :
    let mem : CallerMemory :=
      ⟨[{ allocId := 1, alignLog2 := 0, mutability := .shared
          bytes := [.init 42 (some 1)] }]⟩
    let byte := MirTy.int .i8 false
    let p := Val.ptr ⟨some 1, 0, .isize⟩
    BodyStaticAdmittedV2 progV2LoadU8 bodyV2LoadU8 = true ∧
      execProgV2 progV2LoadU8 2 ⟨[p], mem⟩
        (fun o => o = .returned ⟨u8Val 42, mem⟩) ∧
      execCoreCallOp (entryMemoryWithCaller mem)
        (.ptrReadUnaligned .shared byte) [(.rawPtr .shared byte, p)] byte =
        .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

theorem reject_short_borrow :
    bodyMixesRefsAndRawPtrsV2 (transfer .shared 7) = true ∧
    bodyMixesRefsAndRawPtrsV2 (transfer .mut 7) = true :=
  ⟨rfl, rfl⟩

/-- The same chain transfers integer vectors through either byte or word
array references. The word arrays retain their own alignment requirement. -/
theorem vector_transfers :
    let wide := MirTy.simd (.int .i64 true) 8 6
    let narrow := MirTy.simd (.int .i64 true) 4 5
    let admitted := fun (m : Mutability) (w : IntWidth) (n : Nat) (v : MirTy) =>
      let b := transfer m n w v
      BodyStaticAdmittedV2 { (program m) with bodies := [b] } b = true
    admitted .shared .i8 32 narrow ∧ admitted .mut .i8 32 narrow ∧
    admitted .shared .i64 4 narrow ∧ admitted .mut .i64 4 narrow ∧
    admitted .shared .i8 64 wide ∧ admitted .mut .i8 64 wide ∧
    admitted .shared .i64 8 wide ∧ admitted .mut .i64 8 wide :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Reusing the source reference after deriving the raw pointer disqualifies
the body, even if all locals and call signatures still match. -/
theorem reject_second_borrow :
    let again := StatementKind.assign ⟨6, []⟩ (.ref .mut ⟨1, [.deref]⟩)
    bodyMixesRefsAndRawPtrsV2
      (transfer .mut 8 (extra := [.storageLive 6, again])) = true :=
  rfl

end ArrayAccess

end Anneal.MirWp

end
