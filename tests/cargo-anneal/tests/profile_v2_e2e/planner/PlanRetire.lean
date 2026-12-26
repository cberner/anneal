-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanLifetime
public import PlanSlots

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Anneal.MirSymExec.V2.ProgramExec
open Search (Grows)
open Search.U64 (Safe Progress Advance)

namespace Frame

variable {s t u v : StateTb} {m : MemoryState} {f : Frame}

abbrev lastSlots (i j n b result : Nat) :=
  [word result,word n,word b,resident i,resident j,dead] ++
    Search.emptyPhase ++ Search.emptyPhase ++ [dead,unset]

/-- Release the key slot before the value slot, exactly as tbRetireSlots
walks the indirect arguments in local-index order. -/
theorem PairLive.retire_slots (h : PairLive f s u) (safe : Safe s) (n b result : Nat) :
    ∃ w, tbRetireSlots u (lastSlots s.mem.nextAllocId (s.mem.nextAllocId + 1) n b result) =
      .ok w ∧ Progress s w := by
  let i := s.mem.nextAllocId
  let j := i + 1
  let a := stackAlloc s.mem layout f.encoded true
  let b' := stackAlloc (f.one s.mem false) layout f.encoded true
  have diff : j ≠ i := Nat.succ_ne_self i
  have found : findAllocation i u.mem.allocations = some a := by
    rw [h.mem]
    change findAllocation i ((f.one s.mem true).allocations ++ [b']) = _
    rw [append_other _ (show b'.allocId ≠ i from diff)]
    exact find_extend safe.fresh _ _ _
  have clear : miriProtectedTagsOnAlloc i u.tbState.frames = [] := by
    rw [h.frames]
    exact safe.clear _ (Nat.le_refl _)
  let ⟨_,left⟩ := h.left
  let ⟨_,right⟩ := h.right
  let ⟨trees,first,other⟩ := release_stack left.tag left.root left.fresh clear found rfl
  let mid := ReadState.retire u i a trees
  have framed : Grows s mid := h.grow.retire (unused safe.fresh) found other
  have after : mid.mem = f.two s.mem false true := retire_first f safe.fresh h.mem
  have secondRoot := right.frame (FrameFor.retire found other diff)
  have second : findAllocation j mid.mem.allocations = some b' := by
    rw [after]
    exact find_extend (fresh_extend safe.fresh layout f.encoded false) _ _ _
  have unprotected : miriProtectedTagsOnAlloc j mid.tbState.frames = [] := by
    change miriProtectedTagsOnAlloc j u.tbState.frames = _
    rw [h.frames]
    exact safe.clear _ (Nat.le_succ _)
  let ⟨last,done,remaining⟩ := release_stack secondRoot.tag secondRoot.root secondRoot.fresh
    unprotected second rfl
  let out := ReadState.retire mid j b' last
  have final : out.mem = f.two s.mem false false :=
    retire_second f (fresh_extend safe.fresh layout f.encoded false) after
  have absent : findAllocation j s.mem.allocations = none := by
    have free := unused (fresh_extend safe.fresh layout f.encoded false)
    change findAllocation j (s.mem.allocations ++ [stackAlloc s.mem layout f.encoded false]) =
      none at free
    rw [append_other _ (show (stackAlloc s.mem layout f.encoded false).allocId ≠ j from
      Ne.symm diff)] at free
    exact free
  refine ⟨out,?_,⟨⟨framed.retire absent second remaining,h.next,h.caller,?_,?_⟩,h.frames⟩⟩
  · change (match deallocateLocalTb u (resident i) with
      | .error k => Except.error k
      | .ok z => tbRetireSlots z
        ([resident j,dead] ++ Search.emptyPhase ++ Search.emptyPhase ++ [dead,unset])) = _
    rw [first]
    change (match deallocateLocalTb mid (resident j) with
      | .error k => Except.error k
      | .ok z => tbRetireSlots z
        ([dead] ++ Search.emptyPhase ++ Search.emptyPhase ++ [dead,unset])) = _
    rw [done]
    rfl
  · rw [final]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
  · intro cm restored
    rw [final]
    exact (restored.extend_dead layout f.encoded).extend_dead layout f.encoded

private theorem remaining_slots {idx : Nat}
    (close : tbExitFrameAndClean u idx [] = .ok v) (slots : List LocalSlot) :
    tbExitFrameAndClean u idx slots = tbRetireSlots v slots := by
  unfold tbExitFrameAndClean at close
  unfold tbExitFrameAndClean
  cases he : miriExitCallFrame u.mem u.tbState idx with
  | err => rw [he] at close; cases close
  | ok state =>
    rw [he] at close
    cases close
    rfl

theorem PairLive.clean_slots (h : PairLive f t u) (safe : Safe s) (base : Preserve s t)
    (top : Top t s.nextFrameId s.tbState.frames) (n b result : Nat) :
    ∃ w, tbExitFrameAndClean u s.nextFrameId
        (lastSlots t.mem.nextAllocId (t.mem.nextAllocId + 1) n b result) = .ok w ∧ Progress s w := by
  let ⟨z,closed,pres,frames⟩ := clean (h.top top) (slots := []) (fun _ => rfl)
  rw [remaining_slots closed,base.mem]
  exact (h.keep pres frames base).retire_slots safe n b result

end Frame
end Removals.Plan
