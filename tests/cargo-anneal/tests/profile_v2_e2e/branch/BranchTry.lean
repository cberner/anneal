-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchBounds

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Separator

variable {b : Indexed} {s : StateTb} {n x y : Nat} {width : Option Nat} {raw : Bytes}

theorem bounds (h : Receiver s b.ac b.t n) (widths : Widths s.mem b.ac width)
    (table : Table s b.ac raw) (clear : Clear b.k) (hi : b.i < n)
    (lo : branchPositions width raw n b.i = some x)
    (stop : branchPositions width raw n (b.i+1) = some y) (fx : Fits x) (fy : Fits y) :
    ∃ u, Steps b.prog (Column.keys.begin b s) ((callAt b (some x)).after u (someWord y) tagged) ∧
      Stable s u := by
  have small := fit_count (Nat.le_trans (Nat.le_of_lt hi) h.header.fit)
  let ⟨v,check,kv⟩ := Column.keys.check (b := b) h clear hi
  let ⟨_,_,loan,kr,firstRef⟩ := lend (b := b) none (h.keep kv) small
  have firstKeep := kv.trans kr
  let ⟨w,start,kw⟩ := get_offset (b := b) firstRef (widths.keep firstKeep.toPreserve)
    (table.keep firstKeep.toPreserve) clear hi lo fx
  have after := firstKeep.trans kw
  let ⟨_,_,loan',kz,lastRef⟩ := lend (b := b) (some x) (h.keep after) small
  have lastKeep := after.trans kz
  let ⟨u,last,ku⟩ := (callAt b (some x)).endpoint lastRef (widths.keep lastKeep.toPreserve)
    (table.keep lastKeep.toPreserve) clear hi stop fy clear rfl (fun _ => rfl) rfl rfl rfl
    (fun _ _ _ _ => rfl)
  exact ⟨u,Steps.thenDo check (Steps.thenDo (ready b v) (Steps.thenDo loan
    (Steps.thenDo start (Steps.thenDo (between b w x) (Steps.thenDo loan' last))))),
    lastKeep.trans ku⟩

abbrev flow (y : Nat) := Val.adtVal 0 (.tuple [usize y])

abbrev trying (b : Indexed) (s : StateTb) (x y : Nat) :=
  b.k.atPc s 5 5 2 (first b (some x) (live (someWord y)) dead dead)
    (firstTags b (some x) tagged .none)

abbrev row (b : Indexed) (x y : Nat) (old test : LocalSlot) :=
  [unset,live b.ac,word b.i,dead,dead,dead,dead,dead,unset,word x,
    dead,dead,unset,live (flow y),old,dead,dead,test,dead,unset] ++
    List.replicate 11 dead ++ [unset]

abbrev fromTry (b : Indexed) (s : StateTb) (x y : Nat) :=
  b.k.atPc s 5 6 0 (row b x y unset unset) (Column.keys.tags b .none)

abbrev choose (b : Indexed) (s : StateTb) (x y : Nat) :=
  b.k.atPc s 5 6 3 (row b x y dead (live (disc none))) (Column.keys.tags b .none)

abbrev accepted (b : Indexed) (s : StateTb) (x y : Nat) :=
  b.k.atPc s 5 8 0 (row b x y dead unset) (Column.keys.tags b .none)

theorem check_flow (b : Indexed) (s : StateTb) (x : Nat) (fy : Fits y) :
    Steps b.prog ((callAt b (some x)).after s (someWord y) tagged) (accepted b s x y) := by
  let st := trying b s x y
  have before : Steps b.prog ((callAt b (some x)).after s (someWord y) tagged) st :=
    Steps.move rfl (Steps.one rfl)
  have valid : checkValV2 (flow y) ty_23 = true := by
    change (checkValV2 (usize y) uint && true) = true
    rw [fy.valid]
    rfl
  have call : execCoreCallTb {} 13 {} st (.tryBranchOption uint)
      [(.option uint,someWord y)] [tagged] ty_23 [] = (.ok (flow y) st.mem,.none,st) := rfl
  have branch : Steps b.prog st (fromTry b s x y) :=
    Steps.one (eval_core (s'' := st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl call
      (write_at valid rfl rfl rfl rfl))
  have test : Steps b.prog (fromTry b s x y) (choose b s x y) := by
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl (disc_valid none) rfl rfl rfl rfl)
  exact Steps.thenDo before (Steps.thenDo branch (Steps.thenDo test (Steps.one
    (eval_switch (bits := BitVec.ofNat 128 0) rfl rfl rfl rfl rfl rfl rfl rfl))))

theorem accept (b : Indexed) (s : StateTb) (x : Nat) (fy : Fits y) :
    Steps b.prog (accepted b s x y) ((Load.key x y).before b s) := by
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fy.valid rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fy.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 5 8 5
    (Load.keyInit b x y ++ List.replicate 9 dead ++ [unset]) (Column.keys.tags b .none)) rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 5 8 8
    (Load.keyInit b x y ++ List.replicate 3 unset ++ List.replicate 6 dead ++ [unset])
    (Column.keys.tags b .none)) rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

end Separator
end Branch
