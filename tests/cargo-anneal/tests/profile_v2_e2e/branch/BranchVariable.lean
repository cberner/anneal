-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchTag

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace End

abbrev pastOffset := List.replicate 16 dead ++ [unset,unset,dead,unset,dead,dead,unset]

abbrev row (b : Indexed) (ls : List LocalSlot) :=
  [unset,live b.ac,word b.i,dead,unset] ++ fixed ++ ls ++ pastOffset

abbrev sizeSlotsVar (b : Indexed) (x _ : LocalSlot) :=
  row b [unset,unset,unset,unset,x,dead,unset,dead,dead,unset,unset,dead,dead,dead,unset,unset]

noncomputable abbrev varSize (b : Indexed) : Site :=
  ⟨b.entry,b.k,6,body_6.locals,6,7,21,sizeSlotsVar b,fun _ => tags b⟩

abbrev childSlots (b : Indexed) (x y : LocalSlot) :=
  row b [unset,unset,unset,word 24,dead,dead,unset,x,y,unset,unset,dead,dead,dead,unset,unset]

abbrev childTags (b : Indexed) (t : TbTagVal) :=
  [TbTagVal.none,b.t] ++ List.replicate 23 .none ++ [t] ++ List.replicate 30 .none

noncomputable abbrev varChildren (b : Indexed) : Site :=
  ⟨b.entry,b.k,6,body_6.locals,9,6,24,childSlots b,childTags b⟩

abbrev toScale (b : Indexed) (s : StateTb) (n : Nat) :=
  b.k.atPc s 6 13 0 (row b [unset,word (branchTable n),dead,dead,dead,dead,unset,dead,
    dead,unset,unset,unset,word 4,dead,unset,unset]) (tags b)

abbrev offset (n i : Nat) := branchTable n + 4*i

variable {s : StateTb} {b : Indexed} {n : Nat}

theorem size_ready (b : Indexed) (s : StateTb) :
    Steps b.prog (arm b s none) ((varSize b).startSize s) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 6 6 4
    (row b [unset,unset,dead,dead,dead,dead,unset,dead,dead,unset,unset,dead,dead,dead,unset,unset]) (tags b)) rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem child_ready (b : Indexed) (s : StateTb) :
    Steps b.prog ((varSize b).after s 8) ((varChildren b).before s) := by
  have fit : Fits (8 + 16) := by unfold Fits; decide
  have plus := Fits.add (fit_count (by decide : 8 ≤ 65535))
    (fit_count (by decide : 16 ≤ 65535)) fit
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 6 8 0
    (row b [unset,unset,unset,unset,word 8,word 16,unset,dead,dead,unset,unset,
      dead,dead,dead,unset,unset]) (tags b)) rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr rfl) rfl rfl plus) fit.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 6 9 1
    (row b [unset,unset,unset,word 24,word 8,word 16,unset,dead,dead,unset,unset,dead,dead,dead,unset,unset]) (tags b))
    (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem var_table (b : Indexed) (s : StateTb) (hn : n ≤ 65535) :
    Steps b.prog ((varChildren b).after s (n+1)) (toScale b s n) := by
  have prod := fit_product (Nat.le_refl 24) (Nat.succ_le_succ hn)
  have base := fit_header (Nat.le_refl 24) (Nat.succ_le_succ hn)
  have mul := Fits.mul (fit_count (by decide : 24 ≤ 65535)) (children_fits hn) prod
  have add := Fits.add (fit_count (by decide : 8 ≤ 65535)) prod base
  unfold toScale
  rw [branch_table]
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (sizeOp (.inl rfl) rfl rfl mul) prod.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 6 11 1
    (row b [unset,unset,word (24*(n+1)),word 24,dead,dead,unset,word (n+1),
      dead,unset,unset,dead,dead,dead,unset,unset]) (tags b))
    (assignAt rfl rfl rfl rfl rfl rfl rfl prod.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr rfl) rfl rfl add) base.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 6 12 1
    (row b [unset,word (8 + 24*(n+1)),word (24*(n+1)),dead,dead,dead,
      unset,dead,dead,unset,unset,dead,dead,dead,unset,unset]) (tags b))
    (assignAt rfl rfl rfl rfl rfl rfl rfl base.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem var_offset (b : Indexed) (s : StateTb) (hn : n ≤ 65535) (hi : b.i < n) :
    Steps b.prog (toScale b s n) ((Load.endpoint (offset n b.i)).before b s) := by
  have fit := fit_count (Nat.le_trans (Nat.le_of_lt hi) hn)
  have start : Fits (branchTable n) := by
    rw [branch_table]
    exact fit_header (Nat.le_refl 24) (Nat.succ_le_succ hn)
  have base := fit_separator hn (Nat.le_of_lt hi)
  have prod : Fits (4*b.i) := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) base
  have mul := Fits.mul (fit_count (by decide : 4 ≤ 65535)) fit prod
  have add := Fits.add start prod base
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (sizeOp (.inl rfl) rfl rfl mul) prod.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 6 14 1
    (row b [unset,word (branchTable n),dead,dead,dead,dead,unset,dead,dead,
      unset,unset,word (4*b.i),word 4,word b.i,unset,unset]) (tags b))
    (assignAt rfl rfl rfl rfl rfl rfl rfl prod.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr rfl) rfl rfl add) base.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 6 15 1
    (row b [word (offset n b.i),word (branchTable n),dead,dead,dead,dead,
      unset,dead,dead,unset,unset,word (4*b.i),dead,dead,unset,unset]) (tags b))
    (assignAt rfl rfl rfl rfl rfl rfl rfl base.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 6 15 5
    (Load.endInit b (offset n b.i) ++ List.replicate 2 unset ++
      List.replicate 14 dead ++ [unset,unset,dead,unset,dead,dead,unset]) (tags b)) rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 6 15 9
    (Load.endInit b (offset n b.i) ++ List.replicate 6 unset ++
      List.replicate 10 dead ++ [unset,unset,dead,unset,dead,dead,unset]) (tags b)) rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem locate (h : Receiver s b.ac b.t n) (clear : Clear b.k) (hi : b.i < n) :
    ∃ u, Steps b.prog (arm b s none) ((Load.endpoint (offset n b.i)).before b u) ∧
      Stable s u := by
  let ⟨v,size,kv⟩ := (varSize b).size h.below rfl (fun _ => rfl) rfl rfl rfl (fun _ => rfl)
  have self := h.keep kv
  let ⟨u,call,ku⟩ := (varChildren b).run self (read_children v b.ac n h.header.fit)
    clear (fun _ => clear) (borrow (ts' := childTags b) (self.header.ref self.shared)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
    (fun _ _ => rfl) (fun _ => rfl) rfl rfl rfl (fun _ _ _ => rfl)
  refine ⟨u,?_,kv.trans ku⟩
  exact Steps.thenDo (size_ready b s) (Steps.thenDo size (Steps.thenDo (child_ready b v)
    (Steps.thenDo call (Steps.thenDo (var_table b u h.header.fit)
      (var_offset b u h.header.fit hi)))))

end End
end Branch
