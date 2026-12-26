-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchCheck

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Child

abbrev restSlots := List.replicate 13 dead ++ [unset,unset]

abbrev widthSlots (b : Indexed) (out arg : LocalSlot) :=
  [unset,live b.ac,word b.i,dead,dead,dead,dead,dead,unset,unset,unset,unset,word 16,out,arg,
    unset,unset,dead,dead,dead,unset,unset] ++ restSlots

abbrev widthTags (b : Indexed) (t : TbTagVal) :=
  [TbTagVal.none,b.t] ++ List.replicate 12 .none ++ [t] ++ List.replicate 22 .none

noncomputable abbrev widthSite (b : Indexed) : Site :=
  ⟨b.entry,b.k,3,body_3.locals,4,3,13,widthSlots b,widthTags b⟩

abbrev sizeSlots (b : Indexed) (n : Nat) (out _ : LocalSlot) :=
  [unset,live b.ac,word b.i,dead,dead,dead,dead,dead,unset,unset,word (childStart n),dead,dead,
   dead,dead,unset,unset,unset,out,dead,unset,unset] ++ restSlots

noncomputable abbrev sizeSite (b : Indexed) (n : Nat) : Site :=
  ⟨b.entry,b.k,3,body_3.locals,7,4,18,sizeSlots b n,fun _ => widthTags b .none⟩

variable {s : StateTb} {b : Indexed} {n : Nat}

theorem to_width (b : Indexed) (s : StateTb) :
    Steps b.prog (Column.pages.checked b s) ((widthSite b).before s) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 3 3 9
    ([unset,live b.ac,word b.i,dead,dead,dead,dead,dead,unset,unset,unset,unset,unset,dead,dead,unset,unset,
      dead,dead,dead,unset,unset] ++
      restSlots) (widthTags b .none)) rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem to_size (b : Indexed) (s : StateTb) (hn : n ≤ 65535) :
    Steps b.prog ((widthSite b).after s (n+1)) ((sizeSite b n).startSize s) := by
  have product := fit_product (by decide : 16 ≤ 24) (Nat.succ_le_succ hn)
  have base := fit_header (by decide : 16 ≤ 24) (Nat.succ_le_succ hn)
  have mul := Fits.mul (fit_count (by decide : 16 ≤ 65535)) (children_fits hn) product
  have add := Fits.add (fit_count (by decide : 8 ≤ 65535)) product base
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (sizeOp (.inl rfl) rfl rfl mul) product.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 3 6 1
    ([unset,live b.ac,word b.i,dead,dead,dead,dead,dead,unset,unset,unset,word (16*(n+1)),
      word 16,word (n+1),dead,unset,unset,dead,dead,dead,unset,unset] ++
      restSlots) (widthTags b .none))
    (assignAt rfl rfl rfl rfl rfl rfl rfl product.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr rfl) rfl rfl add) base.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 3 7 1
    ([unset,live b.ac,word b.i,dead,dead,dead,dead,dead,unset,unset,word (childStart n),word (16*(n+1)),
      dead,dead,dead,unset,unset,dead,dead,dead,unset,unset] ++
      restSlots) (widthTags b .none))
    (assignAt rfl rfl rfl rfl rfl rfl rfl base.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem to_load (b : Indexed) (s : StateTb) (hn : n ≤ 65535) (hi : b.i ≤ n) :
    Steps b.prog ((sizeSite b n).after s 8)
      ((Load.child (childOffset n b.i)).before b s) := by
  have fit := fit_count (Nat.le_trans hi hn)
  have product := fit_product (by decide : 8 ≤ 24)
    (Nat.le_trans (Nat.le_trans hi hn) (by decide : 65535 ≤ 65536))
  have base := fit_header (by decide : 16 ≤ 24) (Nat.succ_le_succ hn)
  have to := fit_child hn (Nat.le_succ_of_le hi)
  have mul := Fits.mul (fit_count (by decide : 8 ≤ 65535)) fit product
  have add := Fits.add base product to
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (sizeOp (.inl rfl) rfl rfl mul) product.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 3 9 1
    ([unset,live b.ac,word b.i,dead,dead,dead,dead,dead,unset,unset,word (childStart n),dead,dead,
      dead,dead,unset,unset,word (8*b.i),word 8,word b.i,unset,unset] ++
      restSlots) (widthTags b .none))
    (assignAt rfl rfl rfl rfl rfl rfl rfl product.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr rfl) rfl rfl add) to.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 3 10 1
    ([unset,live b.ac,word b.i,dead,dead,dead,dead,dead,unset,word (childOffset n b.i),word (childStart n),
      dead,dead,dead,dead,unset,unset,word (8*b.i),dead,dead,unset,unset] ++
      restSlots) (widthTags b .none))
    (assignAt rfl rfl rfl rfl rfl rfl rfl to.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 3 10 6
    (Load.childInit b (childOffset n b.i) ++ List.replicate 3 unset ++
      List.replicate 10 dead ++ [unset,unset]) (widthTags b .none)) rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem offset (h : Receiver s b.ac b.t n) (clear : Clear b.k) (hi : b.i ≤ n) :
    ∃ u, Steps b.prog (Column.pages.begin b s)
        ((Load.child (childOffset n b.i)).before b u) ∧ Stable s u := by
  let ⟨u,start,ku⟩ := Column.pages.check (b := b) h clear (Nat.lt_succ_of_le hi)
  have self := h.keep ku
  let ⟨v,call,kv⟩ := (widthSite b).run self (read_children u b.ac n h.header.fit)
    clear (fun _ => clear) (borrow (ts' := widthTags b) (self.header.ref self.shared)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
    (fun _ _ => rfl) (fun _ => rfl) rfl rfl rfl (fun _ _ _ => rfl)
  let ⟨w,size,kw⟩ := (sizeSite b n).size (self.keep kv).below rfl
    (fun _ => rfl) rfl rfl rfl (fun _ => rfl)
  refine ⟨w,?_,ku.trans (kv.trans kw)⟩
  exact Steps.thenDo start (Steps.thenDo (to_width b u) (Steps.thenDo call
    (Steps.thenDo (to_size b v h.header.fit)
      (Steps.thenDo size (to_load b w h.header.fit hi)))))

end Child
end Branch
