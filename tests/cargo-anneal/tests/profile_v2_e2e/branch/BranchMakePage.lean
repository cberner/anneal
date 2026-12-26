-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchMake

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument)

namespace Build

variable {a : Build} {s z : StateTb} {p : PtrVal} {len : UInt64} {raw xs : Bytes}
  {n : Nat} {v : Val} {t r : TbTagVal}

theorem limitBelow {u : StateTb} (h : Stable s u)
    (below : Below s.nextFrameId s.tbState.frames) :
    Below u.nextFrameId u.tbState.frames := by
  rw [h.frames]
  exact fun f hf => Nat.lt_of_lt_of_le (below f hf) h.next

theorem getPage (page : PageData s a.id a.off p len raw)
    (shared : Shared s pageImplTy a.page a.loan)
    (clear : Clear a.k) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u t, Steps a.prog (a.initial s) (a.loaded u (data p len) t) ∧
      Stable s u ∧ View u (data p len) t raw := by
  have ref : Ref s pageImplTy a.page a.loan := ⟨shared,page.valid,rfl⟩
  have loan : ∃ z y, Steps a.prog (a.atPage s 7 11 unset unset .none .none)
      (a.invoke z y) ∧ Stable s z ∧ Ref z pageImplTy a.page y := by
    exact borrow (src := 1) (dst := 37)
      (ts' := fun y => a.tags .none .none .none .none .none y .none)
      ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨z,y,first,keep,child⟩ := loan
  let st := a.invoke z y
  have eq : Stable z st := overlay _ _
  let ls := a.slots unset unset unset unset unset unset unset unset unset unset dead dead dead dead
  let ts := a.clean
  have call : evalStepTbWith a.prog {} 0 st =
      guarded a.k memoryBody
      (enterCalleeTb {} a.prog (a.k.frame 9 7 12 ls ts) a.k.rest st
        memoryId memoryBody [(pageRef,a.page)] [y] (localPlace 36) (some 8)) := rfl
  have prior := keep.trans eq
  let h := page.keep prior.toPreserve
  let ⟨u,t,next,pres,out⟩ := h.buffer.memory_call (entry := a.entry)
    (outer := a.k) (owner := 9) (b := 7) (i := 12) (dst := 36) (target := 8)
    (tys := body_9.locals) (ls := ls) (ts := ts)
    (ls' := a.slots unset unset unset unset unset unset unset unset (live (data p len))
      unset dead dead dead dead)
    (ts' := fun r => a.tags .none .none .none .none r .none .none)
    (child.live.keep eq.toPreserve) h.call (limitBelow prior below) (call.trans (clear.run _))
    (fun _ => rfl) rfl rfl (fun _ => rfl) (fun _ _ _ => rfl)
  exact ⟨u,t,(a.enter s).thenDo (first.thenDo next),prior.trans pres,out⟩

end Build

end Branch
