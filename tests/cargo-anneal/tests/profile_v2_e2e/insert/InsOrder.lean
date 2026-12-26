-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsCapacity
public import InsNumberRead

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Branch (pageImplTy pageRef)
open Number (numTag)

abbrev post (f : Inspect) (id : Nat) (out : LocalSlot := unset) :=
  f.first out (slot id) ++ List.replicate 10 dead ++ [unset]
abbrev orderSlots (f : Inspect) (id : Nat) (large order page loan : LocalSlot) :=
  f.post id ++ [Search.unit,large,order,page,loan] ++ List.replicate 4 dead ++ [unset] ++ tail29
abbrev orderTags (f : Inspect) (page loan : TbTagVal) :=
  f.entryTags ++ List.replicate 14 .none ++ [page,loan] ++ List.replicate 42 .none
abbrev preNumber (f : Inspect) (s : StateTb) (id : Nat) :=
  outer.atPc s 2 6 10 (f.orderSlots id unset unset unset unset) f.clean
abbrev requestNumber (f : Inspect) (s : StateTb) (id : Nat) (t : TbTagVal) :=
  outer.atPc s 2 6 11 (f.orderSlots id unset unset unset (live f.d.page)) (f.orderTags .none t)
abbrev received (f : Inspect) (s : StateTb) (id pg : Nat) :=
  outer.atPc s 2 7 0 (f.orderSlots id unset unset (live (Number.value pg)) unset)
    (f.orderTags numTag .none)

variable {s : StateTb} {f : Inspect} {p : PtrVal} {len : UInt64} {raw : Bytes}
    {id pg : Nat} {t : TbTagVal}

theorem prepareNumber (f : Inspect) (s : StateTb) (id : Nat) :
    Steps prog (f.afterMax s id false) (f.preNumber s id) := by
  let cleared := outer.atPc s 2 6 5 (f.post id ++ List.replicate 9 dead ++ [unset] ++ tail29)
    f.clean
  let staged := outer.atPc s 2 6 8 (f.orderSlots id unset unset dead dead) f.clean
  refine Steps.thenDo (t := cleared) ?_ (Steps.thenDo (t := staged) ?_ ?_)
  · exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl))))
  · exact Steps.move rfl (Steps.move rfl (Steps.one rfl))
  · exact Steps.move rfl (Steps.one rfl)

theorem lendNumber (h : PageRef s f.d f.pt p len raw) (id : Nat) :
    ∃ u t, Steps prog (f.afterMax s id false) (f.requestNumber u id t) ∧
      Stable s u ∧ PageRef u f.d t p len raw := by
  have ready : ∃ u t, Steps prog (f.preNumber s id) (f.requestNumber u id t) ∧
      Stable s u ∧ Ref u pageImplTy f.d.page t := by
    exact borrow (src := 1) (dst := 23) (ts' := f.orderTags .none)
      h.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,step,keep,child⟩ := ready
  let row := h.keep keep.toPreserve
  exact ⟨u,t,(f.prepareNumber s id).thenDo step,keep,row.buffer,child,row.nested⟩

theorem callNumber (h : PageRef s f.d t p len raw)
    (data : Number.Stored s.mem f.d.pid f.d.off pg) (below : Below s.nextFrameId s.tbState.frames)
    (id : Nat) :
    ∃ w, Steps prog (f.requestNumber s id t) (f.received w id pg) ∧ Stable s w := by
  let st := f.requestNumber s id t
  have eq : Stable s st := overlay _ _
  let ls := f.orderSlots id unset unset unset unset
  let ts := f.clean
  let caller := outer.frame 2 6 11 ls ts
  let k := nextLink st caller [] 22 7
  have args : Params st [pageRef] [f.d.page] [t] :=
    .shared (h.ref.live.keep eq.toPreserve) .nil
  let ⟨u,_,start,pres,top,ready⟩ := direct (s := st) (p := prog)
    (id := 9) (body := body_9) (caller := caller) (rest := []) (dst := 22) (target := 7)
    (h.keep eq.toPreserve).valid below args rfl rfl rfl rfl
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ tv _ _ _ inner more =>
    cases more
    let reader := k.atPc u 9 0 0 [unset,live f.d.page] [.none,tv]
    have opened : Preserve s reader :=
      (eq.toPreserve.trans pres).trans (overlay _ _).toPreserve
    have field : Number.Stored reader.mem f.d.pid f.d.off pg := by rw [opened.mem]; exact data
    let ⟨z,projected,keep⟩ := field.project (inner.keep (overlay _ _).toPreserve)
    let saved := [live (Number.value pg),live f.d.page]
    let dest := k.atPc z 9 0 1 saved [numTag,tv]
    have body : Steps prog reader dest := by
      exact Steps.one (statement (body := body_9) rfl rfl rfl rfl
        (assign (s' := z) rfl rfl projected (write_local (Number.valid data.order) rfl rfl rfl) rfl))
    have seen : Stable u dest := (overlay _ _).trans (keep.trans (overlay _ _))
    let ⟨w,last,final⟩ := pop (p := prog) (slots := saved) (k := outer) (id := 2)
      (target := 7) (dst := 22) (tys := body_2.locals) (ls := ls) (ts := ts)
      (ls' := f.orderSlots id unset unset (live (Number.value pg)) unset)
      (ts' := f.orderTags numTag .none) (tag := numTag) (pres.trans seen.toPreserve)
      (seen.top top) (fun _ => rfl) (Number.valid data.order) (fun _ => rfl) rfl rfl rfl rfl
    exact ⟨w,start.thenDo (body.thenDo last),eq.trans final⟩

end Insert.Inspect
