-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafSlice
public import LeafBounds

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

abbrev Key.scan (b : Key) (xs : List LocalSlot) :=
  b.varLocals ([word (tableAt b.i),dead,dead,dead,unset,unset] ++ xs)

abbrev Key.scanTags (b : Key) (xs : List TbTagVal) :=
  [.none,b.t] ++ List.replicate 25 .none ++ xs

abbrev emptyRange := [dead,dead,dead,dead,dead,unset,unset,dead,unset,dead,dead,dead]

abbrev Key.loadSlots (b : Key) (x z : LocalSlot) :=
  b.scan (List.replicate 8 unset ++ [x] ++ emptyRange ++ [z])

abbrev Key.loadTags (b : Key) (x z : TbTagVal) :=
  b.scanTags (List.replicate 8 .none ++ [x] ++ List.replicate 12 .none ++ [z])

abbrev Key.loading (b : Key) (s : StateTb) (pc : Nat) (x z : LocalSlot) (t w : TbTagVal) :=
  b.k.atPc s keyEndId 12 pc (b.loadSlots x z) (b.loadTags t w)

structure Window where
  k : Key
  p : PtrVal
  len : UInt64
  original : TbTagVal
  loan : TbTagVal

abbrev Window.start (w : Window) := tableAt w.k.i
abbrev Window.stop (w : Window) := w.start + 4
abbrev Window.page (w : Window) := Val.slicePtr w.p w.len
abbrev Window.piece (w : Window) := portion w.p w.start w.stop

abbrev Window.loaded (w : Window) (s : StateTb) :=
  w.k.loading s 13 (live w.page) (live w.page) w.loan w.original

variable {s : StateTb} {b : Key} {raw : Bytes}

theorem load_ready (b : Key) (s : StateTb) :
    Steps b.prog (b.varAt s) (b.loading s 11 unset unset .none .none) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem load_page (table : Table s b.ac raw) (shared : Shared s Anneal.Redb.LeafField.leaf b.ac b.t) :
    ∃ u p n t, Steps b.prog (b.varAt s)
        (b.loading u 12 unset (live (.slicePtr p n)) .none t) ∧ Stable s u ∧
      View u (.slicePtr p n) t raw ∧ LimitedAt u.mem p := by
  let st := b.loading s 11 unset unset .none .none
  have ready : Stable s st := overlay _ _
  let ⟨id,off,p,n,arg,field,page,limit⟩ := table.keep ready.toPreserve
  have source := shared.keep ready.toPreserve
  rw [arg] at source
  let ls := b.loadSlots unset unset
  let ts := b.loadTags .none .none
  let t := pageTag st id off
  let ⟨u,copy,keep⟩ := field.copy source ls ts
  have project : evalOperandToSlotTb keyEndBody.locals ls ts st (.copy pagePlace) =
      readFieldTb st id off 4 16 slice b.t ls ts := by
    unfold ls Key.loadSlots Key.scan Key.varLocals Key.endHead
    rw [arg]
    rfl
  have operand : evalOperandToSlotTb keyEndBody.locals ls ts st (.copy pagePlace) =
      .ok (slice,some (.slicePtr p n),t,ls,ts,u) := project.trans copy
  have view := page.keep keep.toPreserve
  have rhs : evalRvalueTb {} (some 48) keyEndBody.locals ls ts st slice
      (.use (.copy pagePlace)) [] = .ok (.slicePtr p n,t,ls,ts,u) := by
    have ok : refsValidInMemTb u.mem slice (.slicePtr p n) (lookupLocalFacts 48 [])
        (lookupPointeeSize 48 []) [] [] = .ok () := view.ref.valid
    dsimp only [evalRvalueTb]
    rw [operand]
    dsimp only
    rw [ok]
    rfl
  refine ⟨u,p,n,t,Steps.thenDo (load_ready b s) (Steps.one ?_),
    ready.trans keep,view,by rw [keep.mem]; exact limit⟩
  exact statement (body := keyEndBody) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl rhs (write_local view.check rfl rfl rfl) rfl)

theorem load_borrow (table : Table s b.ac raw) (shared : Shared s Anneal.Redb.LeafField.leaf b.ac b.t) :
    ∃ u p n t w, Steps b.prog (b.varAt s) (Window.loaded ⟨b,p,n,t,w⟩ u) ∧ Stable s u ∧
      View u (.slicePtr p n) w raw ∧ LimitedAt u.mem p := by
  let ⟨z,p,n,t,load,keep,view,limit⟩ := load_page (b := b) table shared
  have loan : ∃ u w, Steps b.prog (b.loading z 12 unset (live (.slicePtr p n)) .none t)
      (b.loading u 13 (live (.slicePtr p n)) (live (.slicePtr p n)) w t) ∧ Stable z u ∧ Ref u bytes (.slicePtr p n) w :=
    borrow (p := b.prog) (k := b.k) (body := keyEndBody) (id := keyEndId) (b := 12) (i := 12)
      (ts' := fun w => b.loadTags w t) view.ref rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,w,step,after,fresh⟩ := loan
  exact ⟨u,p,n,t,w,Steps.thenDo load step,keep.trans after,
    view.retag after.mem fresh.live,by rw [after.mem]; exact limit⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured


abbrev offsetBlock := 13
abbrev offsetWord := 28
abbrev offsetTemp := 46

abbrev Window.scan (w : Window) (xs ys : List LocalSlot) (tmp : LocalSlot := dead) :=
  w.k.scan (xs ++ ys ++ [tmp,dead,live w.page])

abbrev Window.tags (w : Window) (xs : List TbTagVal) (tmp : TbTagVal := .none) :=
  w.k.scanTags (xs ++ List.replicate 10 .none ++ [tmp,.none,w.original])

end Search
