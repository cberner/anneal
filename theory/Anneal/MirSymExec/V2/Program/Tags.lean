-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Core

public section

/-!
# Checking tag reads against stack memory

These lemmas justify the predicted value without traversing the caller's
allocations. Each uses both the reference validity check and the typed load
of the value stored during promotion.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

theorem load_option {m : MemoryState} {ty : MirTy} {o : Option Val}
    {l : LayoutData} (hf : Fresh m)
    (h : Readable (.option ty) (.optionVal o) l)
    (hs : isSizedNoRefV2Ty ty = true)
    (hp : isOptionPayloadSupportedV2 ty = true) :
    loadOptionRefV2 (spill m (.option ty) (.optionVal o) l) .shared ty
      (pointer m) = .ok o := by
  have hc : (!(isSizedNoRefV2Ty ty && isOptionPayloadSupportedV2 ty) &&
      !MirTy.beq ty (.vec (.int .i8 false)) &&
      !isPendingInsert ty) =
      false := by rw [hs, hp]; rfl
  unfold loadOptionRefV2
  dsimp only
  rw [ite_bool_false hc, valid_spill hf h]
  change (match loadIndirectV2 (spill m (.option ty) (.optionVal o) l)
      (.option ty) (address m) with
    | .error k => Except.error k
    | .ok (some (.optionVal x)) => Except.ok x
    | .ok _ => Except.error FaultKind.undefined) = _
  rw [load_fresh hf h.1]

theorem load_enum {m : MemoryState} {ty : MirTy} {i : Nat} {v : Val}
    {l : LayoutData} (hf : Fresh m)
    (h : Readable ty (.adtVal i v) l) :
    loadAdtRefVariantV2 (spill m ty (.adtVal i v) l) .shared ty
      (pointer m) = .ok i := by
  unfold loadAdtRefVariantV2
  rw [valid_spill hf h]
  change (match loadIndirectV2 (spill m ty (.adtVal i v) l) ty (address m) with
    | .error k => Except.error k
    | .ok (some (.adtVal j _)) => Except.ok j
    | .ok _ => Except.error FaultKind.undefined) = _
  rw [load_fresh hf h.1]

theorem option_isSome {m : MemoryState} {ty : MirTy} {o : Option Val}
    {p : PtrVal} (h : loadOptionRefV2 m .shared ty p = .ok o)
    (ht : MirTy.beq ty ty = true) :
    execCoreCallOpWithMemOutcome m (.optionIsSome ty)
      [(.ref .shared (.option ty), .ptr p)] .bool =
      .ok (.bool (o.isSome)) m := by
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, execCoreContractOpInfallible]
  rw [ite_bool_false (by rw [ht]; rfl), h]
  rfl

theorem option_isNone {m : MemoryState} {ty : MirTy} {o : Option Val}
    {p : PtrVal} (h : loadOptionRefV2 m .shared ty p = .ok o)
    (ht : MirTy.beq ty ty = true) :
    execCoreCallOpWithMemOutcome m (.optionIsNone ty)
      [(.ref .shared (.option ty), .ptr p)] .bool =
      .ok (.bool (!o.isSome)) m := by
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, execCoreContractOpInfallible]
  rw [ite_bool_false (by rw [ht]; rfl), h]
  cases o <;> rfl

theorem result_isOk {m : MemoryState} {ok err : MirTy}
    {l : AdtEnumLayout} {vs : List MirTy} {p : PtrVal} {i : Nat}
    (h : loadAdtRefVariantV2 m .shared (.adtEnum l vs) p = .ok i)
    (ht : adtResultShapeV2 ok err vs = true) :
    execCoreCallOpWithMemOutcome m (.resultIsOk ok err)
      [(.ref .shared (.adtEnum l vs), .ptr p)] .bool =
      .ok (.bool (Nat.beq i 0)) m := by
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, execCoreContractOpInfallible]
  rw [ite_bool_false (by rw [ht]; rfl), h]
  rfl

theorem result_isErr {m : MemoryState} {ok err : MirTy}
    {l : AdtEnumLayout} {vs : List MirTy} {p : PtrVal} {i : Nat}
    (h : loadAdtRefVariantV2 m .shared (.adtEnum l vs) p = .ok i)
    (ht : adtResultShapeV2 ok err vs = true) :
    execCoreCallOpWithMemOutcome m (.resultIsErr ok err)
      [(.ref .shared (.adtEnum l vs), .ptr p)] .bool =
      .ok (.bool (Nat.beq i 1)) m := by
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, execCoreContractOpInfallible]
  rw [ite_bool_false (by rw [ht]; rfl), h]
  rfl

/-- A single live stack slot is not an allocation returned to the caller. -/
theorem extract_one_frame {cm : CallerMemory} {ls : List LocalSlot}
    {l : LayoutData} {bs : List AllocByte} (hc : validCallerMemory cm = true)
    (h : frameLocalAllocIds ls = [(entryMemoryWithCaller cm).nextAllocId]) :
    extractReturnMemoryV2 cm (extend (entryMemoryWithCaller cm) l bs true) ls =
      cm := by
  let m := entryMemoryWithCaller cm
  let a := stackAlloc m l bs true
  have hn : natNotElem a.allocId (frameLocalAllocIds ls) = false := by
    rw [h]
    change (!Nat.beq m.nextAllocId m.nextAllocId && true) = false
    rw [Nat.beq_refl]
    rfl
  change extractReturnMemoryV2 cm
    ⟨m.nextAllocId + 1, cm.allocations ++ [a], []⟩ ls = cm
  rw [extractReturnMemoryV2_append hc, calleeLiveAllocations_cons_frame hn]
  exact congrArg CallerMemory.mk (List.append_nil cm.allocations)

end Anneal.MirSymExec.V2.ProgramExec
