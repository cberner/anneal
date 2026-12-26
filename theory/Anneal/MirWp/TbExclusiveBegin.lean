-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbExclusiveRun

@[expose] public section

namespace Anneal.MirWp.ReadTree
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.SharedBorrow Anneal.MirWp.ReadTree


namespace Exclusive
open Anneal.MirWp.ReadState

variable {s u v : StateTb} {aid r p q t id : Nat} {tree : Tree} {a : Allocation}
  {tail : List MiriFrameProtectors} {tags : List (AllocId × Nat)}

def Quiet (aid : AllocId) (frames : List MiriFrameProtectors) : Prop :=
  ∀ xs : List Nat, frames.foldl (fun acc f =>
    f.protectedTags.foldl (fun acc2 p => if Nat.beq p.1 aid then acc2 ++ [p.2] else acc2) acc) xs = xs

theorem Quiet.none (h : Quiet aid tail) : miriProtectedTagsOnAlloc aid tail = [] := h []

theorem Quiet.free (top : Top s id []) (empty : findAllocation aid s.mem.allocations = Option.none) :
    Quiet aid s.tbState.frames := by
  let ⟨xs,frames,_,_,valid⟩ := top
  rw [frames]
  intro init
  change xs.foldl (fun acc p => if Nat.beq p.1 aid then acc ++ [p.2] else acc) init = init
  have fold : ∀ ys : List (AllocId × Nat), Every (Protected s) ys →
      ys.foldl (fun acc p => if Nat.beq p.1 aid then acc ++ [p.2] else acc) init = init := by
    intro xs valid
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have ne : x.1 ≠ aid := by
        intro eq
        let ⟨_,_,_,find,_⟩ := valid x (.head _)
        rw [eq,empty] at find
        cases find
      rw [List.foldl,ifFalse (no_beq ne)]
      exact ih (fun a ha => valid a (.tail _ ha))
  exact fold xs valid

theorem registered {st : MiriTbState} (frames : st.frames = ⟨id,tags⟩ :: tail)
    (below : Below id tail) (aid q : Nat) :
    (miriRegisterProtectorOpt st (some id) aid q).frames = ⟨id,tags ++ [(aid,q)]⟩ :: tail := by
  dsimp only [miriRegisterProtectorOpt]
  rw [frames,List.map_cons]
  dsimp only
  rw [ifTrue (Nat.beq_refl _),older_map below]

abbrev ptr (aid : AllocId) : PtrVal := ⟨some aid,0,.isize⟩

abbrev adopt (s : StateTb) (st : MiriTbState) :=
  {s with tbState := st, nextTag := s.nextTag + 1}

abbrev enter (s : StateTb) (b d : MiriTbState) := adopt (push (adopt s b)) d

private theorem mutable_borrow {st : MiriTbState} {fid : Option Nat}
    {mode : MiriRetagMode} {writes : Bool}
    (step : miriReborrowTagRanged s.mem s.tbState fid aid s.nextTag p .mutable false
      mode writes { isFreeze := true } 0 8 = .ok (st,s.nextTag)) :
    tbReborrowOnePtr s fid mode writes .mutable false (ptr aid) (.ptrTag (some p)) { isFreeze := true } 8 =
      .ok (adopt s st,.ptrTag (some s.nextTag)) := by
  dsimp only [tbReborrowOnePtr,ptr,tbExtractPtrTag?]
  rw [show miriReborrowTagRanged s.mem s.tbState fid aid s.nextTag p .mutable false
    mode writes { isFreeze := true } (0 : UInt64).toNat 8 = _ from step]
  dsimp only
  rw [nat_beq_refl]
  rfl

theorem Owns.enter (h : Owns s aid r) (quiet : Quiet aid s.tbState.frames)
    (below : Below s.nextFrameId s.tbState.frames)
    (find : findAllocation aid s.mem.allocations = some a)
    (live : a.live = true) (mutable : a.mutability = .mut) :
    ∃ b d, tbReborrowOnePtr s none .default_ false .mutable false (ptr aid) (.ptrTag (some r)) { isFreeze := true } 8 =
      .ok (adopt s b,.ptrTag (some s.nextTag)) ∧
      miriBeginFrame b s.nextFrameId = .ok (push (adopt s b)).tbState ∧
      tbReborrowOnePtr (push (adopt s b)) (some s.nextFrameId) .fnEntry true .mutable false
        (ptr aid) (.ptrTag (some s.nextTag)) { isFreeze := true } 8 =
        .ok (Exclusive.enter s b d,.ptrTag (some (s.nextTag + 1))) ∧
      Running (Exclusive.enter s b d) aid r s.nextTag (s.nextTag + 1) ∧
      d.frames = ⟨s.nextFrameId,[(aid,s.nextTag + 1)]⟩ :: s.tbState.frames ∧
      Away s (Exclusive.enter s b d) aid := by
  let ⟨tr,top,bound,slot⟩ := h
  have fresh : ¬Known tr s.nextTag := fun ok => Nat.lt_irrefl _ (bound _ ok)
  let ⟨b,first,pending,frames⟩ := slot.reserve top fresh find live mutable quiet.none
  have old : Below s.nextFrameId b.frames := frames.symm ▸ below
  let ⟨start,_,openFrame⟩ := begin_frame (s := adopt s b) old
  let v := push (adopt s b)
  have registration : (miriRegisterProtectorOpt v.tbState (some s.nextFrameId)
      aid (s.nextTag+1)).frames = ⟨s.nextFrameId,[(aid,s.nextTag+1)]⟩ :: s.tbState.frames := by
    exact (registered (st := v.tbState) (tags := []) rfl old _ _).trans
      (congrArg (fun fs => ⟨s.nextFrameId,[(aid,s.nextTag+1)]⟩ :: fs) frames)
  have only : miriProtectedTagsOnAlloc aid (miriRegisterProtectorOpt v.tbState
      (some s.nextFrameId) aid (s.nextTag+1)).frames = [s.nextTag+1] := by
    rw [registration]
    unfold miriProtectedTagsOnAlloc
    rw [List.foldl]
    dsimp only [List.foldl]
    rw [nat_beq_refl]
    exact quiet [s.nextTag+1]
  have other : ¬Known (miriInsertChildTopo tr r s.nextTag) (s.nextTag+1) :=
    fun ok => Nat.lt_irrefl _ (child_bounds bound r _ ok)
  let ⟨d,second,held,registeredFrame⟩ := Slot.activate (st := v.tbState) pending top fresh
    other find live mutable openFrame.check only
  refine ⟨b,d,mutable_borrow first,start,mutable_borrow (s := v) second,
    ⟨tr,top,fresh,other,child_bounds (child_bounds bound r) _,held⟩,registeredFrame.trans registration,?_⟩
  intro i ne
  have diff := no_beq (Ne.symm ne)
  exact (miriReborrowTagRanged_preserves_other_alloc _ _ _ _ _ i _ _ _ _ _ _ _ _ _ _ diff second).trans
    (miriReborrowTagRanged_preserves_other_alloc _ s.tbState b _ _ i _ _ _ _ _ _ _ _ _ _ diff first)

end Exclusive
end Anneal.MirWp.ReadTree
