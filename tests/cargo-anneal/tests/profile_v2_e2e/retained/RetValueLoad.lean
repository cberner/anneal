-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueLocate

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

open Search (Table View LimitedAt bytes slice pageTag pagePlace portion halfOpen packedSlice packedTag
  get_core try_core packed_valid disc disc_valid eval_switch use_slice binary)

/-- Relative to the key path, the value path scans the second table.
The captured temporary slots differ even though both read a u32. -/
structure Scan where
  p : ValueArgs
  pos : Nat

abbrev Scan.scan (b : Scan) (xs : List LocalSlot) :=
  initialSlots b.p ++ nextRow b.pos ++ noExtra ++ xs

abbrev Scan.scanTags (b : Scan) (xs : List TbTagVal) :=
  [.none,b.p.t] ++ List.replicate 49 .none ++ xs

abbrev emptyRange := [dead,dead,dead,dead,dead,unset,unset,dead,unset,dead,dead,dead]

abbrev Scan.loadSlots (b : Scan) (x z : LocalSlot) :=
  b.scan (List.replicate 8 unset ++ [x] ++ emptyRange ++ [z])

abbrev Scan.loadTags (b : Scan) (x z : TbTagVal) :=
  b.scanTags (List.replicate 8 .none ++ [x] ++ List.replicate 12 .none ++ [z])

abbrev Scan.loading (b : Scan) (s : StateTb) (pc : Nat) (x z : LocalSlot) (t w : TbTagVal) :=
  b.p.k.atPc s valueEndId 29 pc (b.loadSlots x z) (b.loadTags t w)

structure Window where
  k : Scan
  p : PtrVal
  len : UInt64
  original : TbTagVal
  loan : TbTagVal

abbrev Window.start (w : Window) := w.k.pos
abbrev Window.stop (w : Window) := w.start + 4
abbrev Window.page (w : Window) := Val.slicePtr w.p w.len
abbrev Window.piece (w : Window) := portion w.p w.start w.stop

abbrev Window.loaded (w : Window) (s : StateTb) :=
  w.k.loading s 13 (live w.page) (live w.page) w.loan w.original

variable {s : StateTb} {b : Scan} {raw : Bytes}

theorem load_ready [UnitEntry] (b : Scan) (s : StateTb) :
    Steps selected (located b.p s b.pos) (b.loading s 11 unset unset .none .none) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem load_page [UnitEntry] (table : Table s b.p.v raw) (shared : Shared s accessorStruct b.p.v b.p.t) :
    ∃ u p n t, Steps selected (located b.p s b.pos)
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
  have project : evalOperandToSlotTb valueEndBody.locals ls ts st (.copy pagePlace) =
      readFieldTb st id off 4 16 slice b.p.t ls ts := by
    unfold ls Scan.loadSlots Scan.scan initialSlots head
    rw [arg]
    rfl
  have operand : evalOperandToSlotTb valueEndBody.locals ls ts st (.copy pagePlace) =
      .ok (slice,some (.slicePtr p n),t,ls,ts,u) := project.trans copy
  have view := page.keep keep.toPreserve
  have rhs : evalRvalueTb {} (some 72) valueEndBody.locals ls ts st slice
      (.use (.copy pagePlace)) [] = .ok (.slicePtr p n,t,ls,ts,u) := by
    have ok : refsValidInMemTb u.mem slice (.slicePtr p n) (lookupLocalFacts 72 [])
        (lookupPointeeSize 72 []) [] [] = .ok () := view.ref.valid
    dsimp only [evalRvalueTb]
    rw [operand]
    dsimp only
    rw [ok]
    rfl
  refine ⟨u,p,n,t,Steps.thenDo (load_ready b s) (Steps.one ?_),
    ready.trans keep,view,by rw [keep.mem]; exact limit⟩
  exact statement (body := valueEndBody) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl rhs (write_local view.check rfl rfl rfl) rfl)

theorem load_borrow [UnitEntry] (table : Table s b.p.v raw) (shared : Shared s accessorStruct b.p.v b.p.t) :
    ∃ u p n t w, Steps selected (located b.p s b.pos) (Window.loaded ⟨b,p,n,t,w⟩ u) ∧ Stable s u ∧
      View u (.slicePtr p n) w raw ∧ LimitedAt u.mem p := by
  let ⟨z,p,n,t,load,keep,view,limit⟩ := load_page (b := b) table shared
  have loan : ∃ u w, Steps selected (b.loading z 12 unset (live (.slicePtr p n)) .none t)
      (b.loading u 13 (live (.slicePtr p n)) (live (.slicePtr p n)) w t) ∧ Stable z u ∧ Ref u bytes (.slicePtr p n) w :=
    borrow (p := selected) (k := b.p.k) (body := valueEndBody) (id := valueEndId) (b := 29) (i := 12)
      (ts' := fun w => b.loadTags w t) view.ref rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,w,step,after,fresh⟩ := loan
  exact ⟨u,p,n,t,w,Steps.thenDo load step,keep.trans after,
    view.retag after.mem fresh.live,by rw [after.mem]; exact limit⟩

end Removals.ValueEnd
