-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchMemory
public import ReadReturn

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument)

/-- Shared by the constructor and three accessor sites that read the
PageImpl backing buffer. Call and return adapters specify the caller's
frame and concrete destination, independently of the data read. -/
abbrev readCall (entry id : Nat) (off : UInt64) (k : Link) (t : TbTagVal) : PageCall :=
  ⟨entry,k,id,off,t⟩

theorem Buffer.memory_call {s : StateTb} {id : Nat} {off : UInt64} {tag : TbTagVal}
    {p : PtrVal} {len : UInt64} {raw : Bytes}
    {ls ls' : List LocalSlot} {ts : List TbTagVal} {ts' : TbTagVal → List TbTagVal}
    {entry owner b i dst target : Nat} {outer : Link} {tys : List MirTy}
    (h : Buffer s id off p len raw) (shared : Shared s pageImplTy (argument id off) tag)
    (valid : Valid s.mem [(pageRef,argument id off)] [pageRef] [argument id off])
    (below : Below s.nextFrameId s.tbState.frames)
    (call : evalStepTbWith (entryProgForBody program entry) {} 0 s =
      continuing (enterCalleeTb {} (entryProgForBody program entry)
      (outer.frame owner b i ls ts) outer.rest s memoryId memoryBody
      [(pageRef,argument id off)] [tag] (localPlace dst) (some target)))
    (dest : ∀ u, resolvePlaceDestTb tys ls ts u (localPlace dst) slice = .ok (imm dst,u))
    (prev : get ls dst = some unset)
    (wr : Borrowed.set ls dst (live (data p len)) = some ls')
    (tags : ∀ y, Borrowed.set ts dst y = some (ts' y))
    (ret : ∀ z tv y, let k := nextLink s (outer.frame owner b i ls ts) outer.rest dst target
      let c := readCall entry id off k tv
      let current := c.done z (data p len) y
      evalStepTbWithState (entryProgForBody program entry) {} 0 current =
        retView current s.nextFrameId (c.slots (live (data p len)) dead dead)
          outer owner target dst tys ls ts (data p len) y) :
    ∃ w r, Steps (entryProgForBody program entry) s (outer.atPc w owner target 0 ls' (ts' r)) ∧
      Stable s w ∧ View w (data p len) r raw := by
  let k := nextLink s (outer.frame owner b i ls ts) outer.rest dst target
  have args : Params s [pageRef] [argument id off] [tag] := .shared shared .nil
  let ⟨u,_,start,pres,top,ready⟩ := direct (s := s) (p := entryProgForBody program entry)
    (id := memoryId) (body := memoryBody) valid below args rfl rfl rfl call
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ tv _ _ _ inner more =>
    cases more
    let c := readCall entry id off k tv
    let ⟨z,y,body,same,view⟩ := PageCall.memory (c := c)
      (h.keep pres) inner top.below
    let st := c.done z (data p len) y
    have eq : Stable z st := overlay _ _
    let slots := c.slots (live (data p len)) dead dead
    let ⟨v,exitOk,stable,final⟩ := restore (eq.top (same.top top)) (slots := slots)
      (fun _ => rfl) ((pres.trans same.toPreserve).trans eq.toPreserve) rfl
    have returned := view.keep (eq.toPreserve.trans final)
    let ⟨ok,disjoint,valid⟩ := returned.returnValid
    let ⟨w,r,run,after,fresh⟩ := returned.live.share
    have write := write_at view.check (dest w) prev wr (tags r)
    refine ⟨w,r,start.thenDo (body.thenDo (Steps.one ?_)),stable.trans after,
      returned.retag after.mem fresh⟩
    unfold evalStepTbWith
    rw [ret z tv y]
    unfold retView
    rw [exitOk]
    dsimp only
    rw [ok,disjoint,valid,run]
    dsimp only
    rw [write]
    rfl

end Branch
