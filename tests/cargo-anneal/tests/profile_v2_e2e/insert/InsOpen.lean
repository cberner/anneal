-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsMemory

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Branch (pageImplTy data)

variable {s : StateTb} {f : Inspect} {p : PtrVal} {len : UInt64} {raw : Bytes}

abbrev before (f : Inspect) (s : StateTb) :=
  outer.atPc s 2 0 4 (f.opening unset unset unset unset dead dead) f.clean

abbrev request (f : Inspect) (s : StateTb) (t : TbTagVal) :=
  outer.atPc s 2 0 5 (f.opening unset unset unset (live f.d.page) dead dead)
    (f.tags .none .none .none t .none .none)

abbrev obtained (f : Inspect) (s : StateTb) (v : Val) (t : TbTagVal) :=
  outer.atPc s 2 1 0 (f.opening unset unset (live v) unset dead dead)
    (f.tags .none .none t .none .none .none)

theorem start (h : PageRef s f.d f.pt p len raw) :
    ∃ u t, Steps prog (f.initial s) (f.request u t) ∧
      Stable s u ∧ PageRef u f.d t p len raw := by
  have init : Steps prog (f.initial s) (f.before s) :=
    Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))
  have ready : ∃ u t, Steps prog (f.before s) (f.request u t) ∧
      Stable s u ∧ Ref u pageImplTy f.d.page t := by
    exact borrow (src := 1) (dst := 10)
      (ts' := fun t => f.tags .none .none .none t .none .none)
      h.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,step,keep,child⟩ := ready
  have row := h.keep keep.toPreserve
  exact ⟨u,t,init.thenDo step,keep,row.buffer,child,row.nested⟩

theorem fetch (h : PageRef s f.d f.pt p len raw) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u t, Steps prog (f.initial s) (f.obtained u (data p len) t) ∧
      Stable s u ∧ View u (data p len) t raw := by
  let ⟨v,x,first,prior,child⟩ := start h
  let st := f.request v x
  have eq : Stable v st := overlay _ _
  have call : ∃ u t, Steps prog st (f.obtained u (data p len) t) ∧
      Stable st u ∧ View u (data p len) t raw := by
    exact PageRef.memory (b := 0) (i := 5) (dst := 9) (target := 1)
      (ls := f.opening unset unset unset unset dead dead) (ts := f.clean)
      (ts' := fun t => f.tags .none .none t .none .none .none)
      (child.keep eq.toPreserve) (Make.limitBelow (prior.trans eq) below)
      rfl (fun _ => rfl) rfl rfl (fun _ => rfl) (fun _ _ _ => rfl)
  let ⟨u,t,step,keep,view⟩ := call
  exact ⟨u,t,first.thenDo step,prior.trans (eq.trans keep),view⟩

end Insert.Inspect
