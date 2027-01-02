-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetStorage

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

open Anneal.MirSymExec.V2.ProgramExec (restored_entry)

abbrev request (cm : CallerMemory) (aid : Nat) (off : UInt64) (q : PtrVal)
    (l : UInt64) : Query :=
  ⟨Search.Caller.args aid off q l,cm⟩

abbrev root (aid : Nat) (off : UInt64) (q : PtrVal) (l : UInt64) (t w : TbTagVal) :
    Arguments :=
  ⟨⟨1,none,none,[]⟩,⟨some aid,off,.isize⟩,q,l,t,w⟩

variable {cm : CallerMemory} {aid : Nat} {off : UInt64} {p q : PtrVal} {len l : UInt64}
  {fmt : Layout} {raw : Bytes} {xs : List Entry} {ids : List Nat}

noncomputable abbrev retainProgram := entryProgForBody program retainId

private theorem method : Search.Caller.Method retainProgram retainId retainBody .indices :=
  ⟨rfl,rfl,rfl,fun _ _ _ _ _ => rfl⟩

private theorem slice_ref (valid : ValidEntryArgsTb retainBody (request cm aid off q l)) :
    refValidInMemTb (entryMemoryWithCaller cm) .shared indicesTy (.slicePtr q l)
      {} none [] = .ok () ∧ checkValV2 (.slicePtr q l) Retained.indexSlice = true := by
  let ⟨_,ok,refs,_⟩ := valid
  change checkArgsMatchV2 [argument aid off,.slicePtr q l]
    [accessor,Retained.indexSlice] = true at ok
  change entryRefsValidTb {} (entryMemoryWithCaller cm) 1 [accessor,Retained.indexSlice]
    [argument aid off,.slicePtr q l] [] = true at refs
  have right := bool_and_left (bool_and_left (bool_and_right (bool_and_left refs)))
  change (match refValidInMemTb (entryMemoryWithCaller cm) .shared indicesTy
      (.slicePtr q l) {} none [] with
    | .ok () => true | .error _ => false) = true at right
  refine ⟨?_,bool_and_left (bool_and_right ok)⟩
  cases eq : refValidInMemTb (entryMemoryWithCaller cm) .shared indicesTy
      (.slicePtr q l) {} none [] with
  | error k => rw [eq] at right; cases right
  | ok => rfl

theorem begin (valid : ValidEntryArgsTb retainBody (request cm aid off q l))
    (image : Search.Caller.Image (entryMemoryWithCaller cm) aid off fmt raw xs.length p len)
    (decoded : decodePage fmt raw = some (.leaf xs))
    (buffer : Buffer (entryMemoryWithCaller cm) q 0 ids) (size : ids.length = l.toNat) :
    ∃ s t w, let a := root aid off q l t w
      initStateTbWith retainProgram tbProgramMeta (request cm aid off q l) = .ok (a.atInput s) ∧
      Restorable a s s ∧ Top s 1 [] ∧ s.callerMem = cm ∧
      Source s a.handle fmt raw xs.length ∧ Buffer s.mem a.q 0 ids := by
  have resident := buffer.resident
  rw [size] at resident
  let ⟨s,t,w,start,ready,header⟩ := Search.Caller.enter method valid image resident
  let a := root aid off q l t w
  have leafRef : Ref s accessorStruct a.handle a.accessor := ⟨ready.accessorLive,header.valid,rfl⟩
  let ⟨validSlice,check⟩ := slice_ref valid
  have query : Ref s indicesTy a.slice a.indices := by
    refine ⟨ready.queryLive,?_,check⟩
    rw [ready.mem]
    exact validSlice
  refine ⟨s,t,w,start,Restorable.refl ⟨leafRef,query,ready.top.below⟩ (.start ready.top ?_),
    ready.top,ready.caller,
    ⟨aid,off,p,len,rfl,?_,ready.page,?_⟩,?_⟩
  · rw [ready.caller,ready.mem]
    exact restored_entry valid.1
  · rw [ready.mem]
    exact image
  · intro empty
    subst raw
    cases decoded
  · rw [ready.mem]
    exact buffer

private theorem complete {pr : Program} {s u : StateTb} {result : TerminalOut} (reach : Steps pr s u)
    (run : ∃ n, SharedBorrow.Run pr tbProgramMeta result u n)
    (fixed : programChoicesExactV2 pr = true) :
    ∃ n, SharedBorrow.Run pr tbProgramMeta result s n := by
  induction reach with
  | refl => exact run
  | tail _ step ih =>
    let ⟨n, r⟩ := run
    exact ih ⟨n + 1, .step
      ((TbChoice.step_iff (TbChoice.fixed_of_exact fixed _)).mp step) r⟩

noncomputable def leave (s : StateTb) (v : Val) (ls : List LocalSlot) :
    StepResult StateTb (TerminalOut × StateTb) :=
  match tbExitFrameAndClean s 1 ls with
  | .error k => .fault k
  | .ok z => .done (.returned ⟨v,extractReturnMemoryV2 z.callerMem z.mem ls⟩,
      {z with frames := []})

/-- Exit the outermost frame of either routine. The returned memory
contains no live temporaries, including any promoted iterator capture. -/
theorem terminal {pr : Program} {s u : StateTb} {input : Query}
    {v : Val} {slots : List LocalSlot}
    (start : initStateTbWith pr tbProgramMeta input = .ok s)
    (steps : Steps pr s u) (top : Top u 1 [])
    (caller : u.callerMem = input.callerMem)
    (restored : Anneal.MirSymExec.V2.ProgramExec.Restored u.callerMem u.mem)
    (retire : ∀ st : StateTb, tbRetireSlots st slots = .ok st)
    (exit : evalStepTbWithState pr tbProgramMeta 0 u = leave u v slots)
    (fixed : programChoicesExactV2 pr = true := by rfl) :
    WellFormedTbWith pr tbProgramMeta input ∧ ¬ DivergesTbWith pr tbProgramMeta input ∧
      ∀ out, BehaviorTbWith pr tbProgramMeta input out ↔ out = .returned ⟨v,input.callerMem⟩ := by
  let ⟨z,done,keep,_⟩ := clean top retire
  have result : evalStepTbWith pr tbProgramMeta 0 u =
      .done (.returned ⟨v,input.callerMem⟩) := by
    unfold evalStepTbWith
    rw [exit]
    unfold leave
    rw [done]
    dsimp only
    rw [keep.mem,keep.caller,restored.extract,caller]
  let ⟨_,run⟩ := complete steps ⟨1,.done result⟩ fixed
  exact SharedBorrow.Run.exact_result start run

end Removals
