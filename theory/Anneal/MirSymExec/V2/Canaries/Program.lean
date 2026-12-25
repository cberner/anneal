-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Canaries.Common
public import Anneal.MirSymExec.V2

public section

/-!
# Whole-program symbolic execution

Exercise an inline call, a shared read of a local, and both outcomes of
checked addition with symbolic arguments and caller memory. The indirect
call uses two spills in the suspended caller and reuses its local numbers.
-/

namespace Anneal.MirSymExec.V2.Canaries.Program

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.MirSymExec.V2.ProgramExec

@[expose] def usizeTy : MirTy := .int .isize false

@[expose] def someBody : Body :=
  mkCanaryBody "probe::some" [.bool, .option usizeTy,
      .ref .shared (.option usizeTy)] 1
    [ { statements := [.storageLive 2, .assign ⟨2, []⟩ (.ref .shared ⟨1, []⟩)]
        terminator := .coreCall (.optionIsSome usizeTy) [.move ⟨2, []⟩]
          ⟨0, []⟩ (some 1) .unreachable },
      { statements := [.storageDead 2], terminator := .return_ } ]

@[expose] def twiceBody : Body :=
  mkCanaryBody "probe::twice" [u8Ty, u8Ty, u8Ty] 1
    [ { statements := [.storageLive 2, .assign ⟨2, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .sysrootCall ⟨.wrappingMul, .i8, false⟩
          [.move ⟨2, []⟩, .constant ⟨u8Ty, .scalar (BitVec.ofNat 128 2)⟩]
          ⟨0, []⟩ (some 1) .unreachable },
      { statements := [.storageDead 2], terminator := .return_ } ]

@[expose] def callBody : Body :=
  mkCanaryBody "probe::call" [u8Ty, u8Ty, u8Ty] 1
    [ { statements := [.storageLive 2, .assign ⟨2, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .call 1 [.move ⟨2, []⟩] ⟨0, []⟩ (some 1) .unreachable },
      { statements := [.storageDead 2], terminator := .return_ } ]

@[expose] def addBody : Body :=
  mkCanaryBody "probe::add"
    [usizeTy, usizeTy, usizeTy, .tuple [usizeTy, .bool]] 2
    [ { statements :=
          [ .storageLive 3,
            .assign ⟨3, []⟩ (.binaryOp .addWithOverflow
              (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)) ]
        terminator := .assert (.move ⟨3, [.field 1 .bool]⟩) false
          (.overflow .add) 1 .unreachable },
      { statements :=
          [ .assign ⟨0, []⟩ (.use (.move ⟨3, [.field 0 usizeTy]⟩)),
            .storageDead 3 ]
        terminator := .return_ } ]

@[expose] def program : Trusted.MirAst.Program :=
  { mkCanaryProg someBody with
    bodies := [someBody, twiceBody, callBody, addBody]
    overflowChecks := true
    panicStrategy := .abort
    hasLocalPanicHandler := false }

@[expose] noncomputable def start (id : DefId) (b : Body) (cm : CallerMemory)
    (vs : List Val) : State :=
  enter root id b cm (entryMemoryWithCaller cm) vs

/-- A stale hint that predicts Some cannot override an observed None, even
when the postcondition accepts every result. -/
theorem reject_stale (m : MemoryState) :
    ¬ (propose m (.ok (.bool false) m)
      (choices (.optionIsSome .bool)
        (some (.optionVal (some (.bool true)))) [] .bool)).Holds
          (fun _ => True) := by
  intro h
  cases h.1

/-- Only a segment can defer a step to its caller. A complete run needs
enough fuel to reach a terminal observation. -/
theorem reject_unfinished (p : Trusted.MirAst.Program) (s : State) :
    ¬ (run p 0 s).Holds (fun _ => True) :=
  fun h => h

theorem shared_some (cm : CallerMemory) (hc : validCallerMemory cm = true)
    (o : Option Val)
    (hv : checkValV2 (.optionVal o) (.option (.int .isize false)) = true) :
    RunsV2 (entryProgForBody program 0)
      (fun out => out = .returned ⟨.bool o.isSome, cm⟩)
      (start 0 someBody cm [.optionVal o]) := by
  have hr := readable_int_option .isize false o hv
  have hf := fresh_entry cm
  apply run_sound (fuel := 6)
  refine ⟨⟨hf, hr⟩, rfl, option_isSome (load_option hf hr rfl rfl) rfl,
    rfl, ?_⟩
  exact congrArg (fun mem => TerminalOut.returned ⟨_, mem⟩)
    (extract_one_frame hc rfl)

theorem inline_call (cm : CallerMemory) (hc : validCallerMemory cm = true)
    (a : BitVec 128) (ha : a.toNat < intWidthModulus .i8) :
    RunsV2 (entryProgForBody program 2)
      (fun o => o = .returned ⟨scalarResult .i8 (a.toNat * 2), cm⟩)
      (start 2 callBody cm [unsigned .i8 a]) := by
  apply run_sound (fuel := 20)
  refine ⟨unsigned_ok ha, ?_, unsigned_ok ha,
    evalBinOp_mul_unsigned_eq _ ha (by decide), scalar_ok _ _, ?_, ?_⟩
  · apply evalCallV2_ok_imm <;> first
      | rfl
      | exact (Bool.and_eq_true _ _).mpr ⟨unsigned_ok ha, rfl⟩
  · apply evalReturnToCallerV2_call_ok <;> first
      | rfl
      | exact writePlaceV2_immediate_ok (scalar_ok _ _) rfl rfl
  · exact congrArg (fun mem => TerminalOut.returned ⟨_, mem⟩)
      (extractReturnMemoryV2_entry_eq _ hc)

/-- Copy a scalar through two successive shared borrows of one local.
The second borrow must validate the original allocation. -/
@[expose] def readBody : Body :=
  mkCanaryBody "probe::read" [usizeTy, usizeTy, .ref .shared usizeTy] 1
    [ { statements :=
          [ .storageLive 2,
            .assign ⟨2, []⟩ (.ref .shared ⟨1, []⟩),
            .assign ⟨0, []⟩ (.use (.copy ⟨2, [.deref]⟩)),
            .assign ⟨2, []⟩ (.ref .shared ⟨1, []⟩),
            .assign ⟨0, []⟩ (.use (.copy ⟨2, [.deref]⟩)),
            .storageDead 2 ]
        terminator := .return_ } ]

theorem read_twice (cm : CallerMemory) (hc : validCallerMemory cm = true)
    (a : BitVec 128) (ha : a.toNat < intWidthModulus .isize) :
    RunsV2 (entryProgForBody (mkCanaryProg readBody) 0)
      (fun o => o = .returned ⟨unsigned .isize a, cm⟩)
      (start 0 readBody cm [unsigned .isize a]) := by
  have hv := unsigned_ok ha
  have hr := readable_int hv
  have hf := fresh_entry cm
  apply run_sound (fuel := 8)
  refine ⟨⟨hf, hr⟩, rfl, ?_, hv, ⟨rfl, rfl, valid_spill hf hr⟩,
    rfl, ?_, hv, ?_⟩
  · apply read_copy hf hr <;> rfl
  · apply read_copy hf hr <;> rfl
  · exact congrArg (fun m => TerminalOut.returned ⟨_, m⟩)
      (extract_one_frame hc rfl)

/-- The second borrow stays live while the first slot is queried.
A single last-value hint predicts Some for the final None. -/
@[expose] def interleavedTags : Body :=
  let ty := MirTy.option usizeTy
  mkCanaryBody "probe::interleaved_tags"
    [.bool, ty, ty, .ref .shared ty, .ref .shared ty, .bool] 2
    [ { statements :=
          [ .storageLive 3, .storageLive 4, .storageLive 5,
            .assign ⟨3, []⟩ (.ref .shared ⟨1, []⟩),
            .assign ⟨4, []⟩ (.ref .shared ⟨2, []⟩) ]
        terminator := .coreCall (.optionIsSome usizeTy) [.copy ⟨4, []⟩]
          ⟨5, []⟩ (some 1) .unreachable },
      { statements := []
        terminator := .coreCall (.optionIsNone usizeTy) [.move ⟨3, []⟩]
          ⟨0, []⟩ (some 2) .unreachable },
      { statements := [.storageDead 5, .storageDead 4, .storageDead 3]
        terminator := .return_ } ]

theorem interleaved_tag_reads :
    let p := { program with bodies := [interleavedTags] }
    let v := Val.scalar ⟨.isize, false, 1⟩
    RunsV2 (entryProgForBody p 0)
      (fun o => o = .returned ⟨.bool true, ⟨[]⟩⟩)
      (start 0 interleavedTags ⟨[]⟩ [.optionVal none, .optionVal (some v)]) := by
  have hf := fresh_entry ⟨[]⟩
  have hg := fresh_extend hf (optionLayout .isize)
    (stored (.option usizeTy) (.optionVal none)) true
  have ha := readable_int_option .isize false none rfl
  have hb := readable_int_option .isize false (some (.scalar ⟨.isize, false, 1⟩)) rfl
  apply run_sound (fuel := 15)
  exact ⟨⟨hf, ha⟩, rfl, ⟨hg, hb⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Reading the older reference after creating a second one must also
select the right hint for an ordinary dereference. -/
@[expose] def interleavedCopies : Body :=
  mkCanaryBody "probe::interleaved_copies"
    [usizeTy, usizeTy, usizeTy, .ref .shared usizeTy, .ref .shared usizeTy] 2
    [ { statements :=
          [ .storageLive 3, .storageLive 4,
            .assign ⟨3, []⟩ (.ref .shared ⟨1, []⟩),
            .assign ⟨4, []⟩ (.ref .shared ⟨2, []⟩),
            .assign ⟨0, []⟩ (.use (.copy ⟨4, [.deref]⟩)),
            .assign ⟨0, []⟩ (.use (.copy ⟨3, [.deref]⟩)),
            .storageDead 4, .storageDead 3 ]
        terminator := .return_ } ]

/-- The caller's local 3 borrows the first value. The callee's local 3
is its third argument and borrows the second value. Reusing the first
prediction in this frame would require the second load to yield 1. -/
theorem indirect_local_numbers :
    let r := MirTy.ref .shared usizeTy
    let caller := mkCanaryBody "probe::indirect"
      [usizeTy, usizeTy, usizeTy, r, r] 2
      [ { statements :=
            [ .storageLive 3, .storageLive 4,
              .assign ⟨3, []⟩ (.ref .shared ⟨1, []⟩),
              .assign ⟨4, []⟩ (.ref .shared ⟨2, []⟩) ]
          terminator := .callIndirect .rust (.constant ⟨.fnPtr 1, .fnPtr 1⟩)
            [.copy ⟨3, []⟩, .copy ⟨3, []⟩, .copy ⟨4, []⟩] ⟨0, []⟩
            (some 1) .unreachable },
        { statements := [.storageDead 4, .storageDead 3], terminator := .return_ } ]
    let callee := mkCanaryBody "probe::read_last" [usizeTy, r, r, r] 3
      [ { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨3, [.deref]⟩))]
          terminator := .return_ } ]
    let p := { program with bodies := [caller, callee] }
    let a := unsigned .isize 1
    let b := unsigned .isize 2
    RunsV2 (entryProgForBody p 0) (fun o => o = .returned ⟨b, ⟨[]⟩⟩)
      (start 0 caller ⟨[]⟩ [a, b]) := by
  have hf := fresh_entry ⟨[]⟩
  have hg := fresh_extend hf (intLayout .isize)
    (stored usizeTy (unsigned .isize 1)) true
  have ha : checkValV2 (unsigned .isize 1) usizeTy = true := rfl
  have hb : checkValV2 (unsigned .isize 2) usizeTy = true := rfl
  apply run_sound (fuel := 13)
  exact ⟨⟨hf, readable_int ha⟩, rfl, ⟨hg, readable_int hb⟩, rfl, hb, rfl, rfl⟩

theorem interleaved_copy_reads :
    let a := unsigned .isize 1
    let b := unsigned .isize 2
    RunsV2 (entryProgForBody (mkCanaryProg interleavedCopies) 0)
      (fun o => o = .returned ⟨a, ⟨[]⟩⟩)
      (start 0 interleavedCopies ⟨[]⟩ [a, b]) := by
  have hf := fresh_entry ⟨[]⟩
  have hg := fresh_extend hf (intLayout .isize) (stored usizeTy (unsigned .isize 1)) true
  have ha : checkValV2 (unsigned .isize 1) usizeTy = true := rfl
  have hb : checkValV2 (unsigned .isize 2) usizeTy = true := rfl
  apply run_sound (fuel := 12)
  exact ⟨⟨hf, readable_int ha⟩, rfl, ⟨hg, readable_int hb⟩, rfl,
    rfl, hb, rfl, ha, rfl⟩

theorem checked_add (cm : CallerMemory) (hc : validCallerMemory cm = true)
    (a b : BitVec 128) (ha : a.toNat < intWidthModulus .isize)
    (hb : b.toNat < intWidthModulus .isize) :
    let n := a.toNat + b.toNat
    let out := if n < intWidthModulus .isize then
        TerminalOut.returned ⟨scalarResult .isize n, cm⟩
      else .aborted cm
    RunsV2 (entryProgForBody program 3) (fun o => o = out)
      (start 3 addBody cm [unsigned .isize a, unsigned .isize b]) := by
  apply segment_sound (stop := fun _ => false) (fuel := 10)
  apply checked_step (evalBinOp_addWithOverflow_unsigned_eq _ ha hb)
  · intro h
    refine ⟨scalar_ok _ _, ?_⟩
    rw [ite_eq_left h]
    exact congrArg (fun m => TerminalOut.returned ⟨_, m⟩)
      (extractReturnMemoryV2_entry_eq _ hc)
  · intro h
    rw [ite_eq_right (Nat.not_lt_of_ge h)]
    exact congrArg (fun m => TerminalOut.aborted m)
      (extractCallerMemory_entry cm hc)

end Anneal.MirSymExec.V2.Canaries.Program

end
