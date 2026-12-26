-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchSection

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument readField startByte)

namespace End

noncomputable abbrev begin (b : Indexed) (s : StateTb) :=
  b.k.atPc s 6 0 0 (initLocalsLoop body_6 [b.ac,usize b.i] 0 body_6.locals)
    (tbInitCallLocalTags 2 [b.t,.none] 0 body_6.locals)

abbrev done (b : Indexed) (s : StateTb) (x : Nat) (ls : List LocalSlot) (ts : List TbTagVal) :=
  b.k.atPc s 6 28 0 (live (someWord x) :: ls) (tagged :: ts)

def Run (b : Indexed) (s : StateTb) (x : Nat) : Prop :=
  ∃ u ls ts, Steps b.prog (begin b s) (done b u x ls ts) ∧
    Stable s u ∧ (∀ st, tbRetireSlots st ls = .ok st)

abbrev tail := [dead,dead,dead,dead,dead,dead,unset,dead,dead,unset,unset,dead,dead,dead,
  unset,unset] ++ List.replicate 16 dead ++ [unset,unset,dead,unset,dead,dead,unset]

abbrev fixed := [dead,unset,dead,dead,dead,dead,dead,dead,dead,unset,unset,unset]

abbrev tags (b : Indexed) := [TbTagVal.none,b.t] ++ List.replicate 54 .none

abbrev tagSlots (b : Indexed) (d : LocalSlot) :=
  [unset,live b.ac,word b.i,unit,d] ++ fixed ++ tail

abbrev mention (b : Indexed) (s : StateTb) :=
  b.k.atPc s 6 0 1 (tagSlots b unset) (tags b)

abbrev before (b : Indexed) (s : StateTb) :=
  b.k.atPc s 6 0 2 (tagSlots b unset) (tags b)

abbrev test (b : Indexed) (s : StateTb) (w : Option Nat) :=
  b.k.atPc s 6 0 3 (tagSlots b (live (disc w))) (tags b)

abbrev arm (b : Indexed) (s : StateTb) (w : Option Nat) :=
  b.k.atPc s 6 (if w.isSome then 1 else 6) 0 (tagSlots b unset) (tags b)

variable {s : StateTb} {b : Indexed} {aid n : Nat} {off : UInt64} {w : Option Nat}

theorem mention_width (h : Width s.mem aid off 0 w 32) (arg : b.ac = argument aid off) :
    Steps b.prog (begin b s) (before b s) := by
  have result : readPlaceV2 body_6.locals (tagSlots b unset) s.mem false (widthPlace 2) =
      .ok (widthTy,some (optWidth w),tagSlots b unset,s.mem) := by
    let ⟨a,base,_,_⟩ := h.backing
    have inside : isInBounds a off.toNat 32 = true := nat_ble_true base.bound
    have load := h.load
    rw [h.offset] at load
    unfold tagSlots
    rw [arg]
    let ls := [unset,live (argument aid off),word b.i,unit,unset] ++ fixed ++ tail
    change readField s.mem aid off 0 16 widthTy ls 32 = _
    unfold readField
    rw [base.find]
    dsimp only
    have small : Nat.blt (startByte off 0) (Nat.pow 2 64) = true := nat_blt_true (u64_toNat_lt off)
    rw [base.aligned,base.live,inside,small,load]
    rfl
  refine Steps.move (t := mention b s) rfl (Steps.one (statement (body := body_6) rfl rfl rfl rfl ?_))
  change (match (match readPlaceV2 body_6.locals (tagSlots b unset) s.mem false (widthPlace 2) with
      | .error k => Except.error k
      | .ok (ty,_,_,_) => .ok ty) with
    | .error k => (StepResult.fault k : StepResult StateTb TerminalOut)
    | .ok ty => match placeMentionZstDerefV2 (widthPlace 2) ty with
      | true => .fault .unsupported
      | false => .step (before b s)) = _
  rw [result]
  rfl

theorem discr (h : Width s.mem aid off 0 w 32) (arg : b.ac = argument aid off)
    (shared : Shared s ty_4 b.ac b.t) :
    ∃ u, evalRvalueTb {} (some 4) body_6.locals (tagSlots b unset) (tags b) s (.int .isize true)
      (.discriminant (widthPlace 2)) [] =
        .ok (disc w,.none,tagSlots b unset,tags b,u) ∧ Stable s u := by
  rw [arg] at shared
  let ⟨u,testOk,keep⟩ := discr_read_range h (branch_range shared)
  let ⟨a,base,_,_⟩ := h.backing
  let ls := [unset,live (argument aid off),word b.i,unit,unset] ++ fixed ++ tail
  have slots : tagSlots b unset = ls := by unfold tagSlots ls; rw [arg]
  refine ⟨u,?_,keep⟩
  rw [slots]
  dsimp only [evalRvalueTb,widthPlace]
  rw [show Trusted.MirSemantics.getElem? body_6.locals 1 = some receiver from rfl,
    show Trusted.MirSemantics.getElem? ls 1 = some (live (argument aid off)) from rfl]
  dsimp only [live,receiver]
  rw [show Trusted.MirSemantics.getElem? (tags b) 1 = some b.t from rfl]
  dsimp only [Option.getD,readSlotValTb,tbTouchIndexProjs,resolveIndexProjsV2,consResolvedProjV2]
  rw [show layoutOfTyV2 ty_4 = some ⟨32,3⟩ from rfl]
  dsimp only [argument]
  rw [show projectMemoryPlaceTb s aid (tbExtractPtrTag? b.t) off.toNat ty_4 []
    [.field 2 widthTy] = .ok (widthTy,startByte off 0,s) from rfl]
  dsimp only
  rw [show layoutOfTyV2 widthTy = some ⟨16,3⟩ from rfl]
  have inside : isInBounds a off.toNat 32 = true := nat_ble_true base.bound
  rw [base.find]
  dsimp only
  have small : Nat.blt (startByte off 0) (Nat.pow 2 64) = true := nat_blt_true (u64_toNat_lt off)
  rw [base.aligned,base.live,inside,small,testOk]
  rfl

theorem choose (h : Receiver s b.ac b.t n) (width : Widths s.mem b.ac w) :
    ∃ u, Steps b.prog (begin b s) (arm b u w) ∧ Stable s u := by
  let ⟨aid,off,arg,field,_⟩ := width
  have base := asWidth field
  let st := before b s
  have init : Stable s st := overlay _ _
  let ⟨u,rhs,keep⟩ := discr (s := st) (b := b) base arg (h.shared.keep init.toPreserve)
  have load : Steps b.prog st (test b u w) :=
    Steps.one (statement (body := body_6) rfl rfl rfl rfl
      (assign (s' := u) rfl rfl rhs (write_local (disc_valid w) rfl rfl rfl) rfl))
  refine ⟨u,Steps.thenDo (mention_width base arg) (Steps.thenDo load (Steps.one ?_)),init.trans keep⟩
  exact eval_switch (bits := BitVec.ofNat 128 (flagWord w))
    rfl rfl rfl rfl rfl rfl rfl (by cases w <;> rfl)

end End
end Branch
