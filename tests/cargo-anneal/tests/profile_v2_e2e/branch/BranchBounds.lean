-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchOffset

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Separator

abbrev slots (b : Indexed) (xs ys : List LocalSlot) :=
  [unset,live b.ac,word b.i,dead,dead,dead,dead,dead,unset] ++ xs ++ ys ++
    [unset,dead,unset] ++ List.replicate 11 dead ++ [unset]

abbrev first (b : Indexed) (lo : Option Nat) (x y z : LocalSlot) :=
  match lo with
  | none => slots b [x,y,z] [dead,dead,dead,dead,dead]
  | some l => slots b [word l,dead,dead] [unset,unset,x,y,z]

abbrev firstTags (b : Indexed) (lo : Option Nat) (x y : TbTagVal) :=
  [TbTagVal.none,b.t] ++ List.replicate (if lo.isSome then 12 else 7) .none ++
    [x,y] ++ List.replicate (if lo.isSome then 16 else 21) .none

noncomputable abbrev callAt (b : Indexed) (lo : Option Nat) : IndexCall :=
  ⟨b.entry,b.k,5,body_5.locals,if lo.isSome then 4 else 3,if lo.isSome then 5 else 4,
    if lo.isSome then 9 else 10,
    if lo.isSome then 14 else 9,first b lo,firstTags b lo⟩

abbrev lending (b : Indexed) (s : StateTb) (lo : Option Nat) (x : LocalSlot)
    (t : TbTagVal) (after : Nat) :=
  b.k.atPc s 5 (if lo.isSome then 4 else 3) ((if lo.isSome then 6 else 7)+after)
    (first b lo unset x dead) (firstTags b lo .none t)

variable {b : Indexed} {s : StateTb} {n x y : Nat} {t : TbTagVal}
  {width : Option Nat} {raw : Bytes}

theorem lend (lo : Option Nat) (h : Receiver s b.ac b.t n) (hi : Fits b.i) :
    ∃ u t, Steps b.prog (lending b s lo unset .none 0)
      ((callAt b lo).submit u b.ac t b.i) ∧ Stable s u ∧ Receiver u b.ac t n := by
  have loan : ∃ u t, Steps b.prog (lending b s lo unset .none 0)
      (lending b u lo (live b.ac) t 1) ∧ Stable s u ∧ Ref u ty_4 b.ac t := by
    cases lo with
    | none =>
      exact borrow (ts' := firstTags b none .none) (h.header.ref h.shared)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
    | some l =>
      exact borrow (ts' := firstTags b (some l) .none) (h.header.ref h.shared)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,step,keep,ref⟩ := loan
  refine ⟨u,t,Steps.thenDo step ?_,keep,h.header.keep keep.toPreserve,ref.live,(h.keep keep).below⟩
  cases lo <;> exact Steps.move rfl (Steps.one
    (assignAt rfl rfl rfl rfl rfl rfl rfl hi.valid rfl rfl rfl rfl))

theorem get_offset (h : Receiver s b.ac t n) (widths : Widths s.mem b.ac width)
    (table : Table s b.ac raw) (clear : Clear b.k) (hi : b.i < n)
    (pos : branchPositions width raw n b.i = some x) (fit : Fits x) :
    ∃ u, Steps b.prog ((callAt b none).submit s b.ac t b.i)
      ((callAt b none).after u (usize x) .none) ∧ Stable s u := by
  have small := Nat.le_trans (Nat.le_of_lt hi) h.header.fit
  let a := callAt b none
  let ⟨u,r,call,keep,top,self⟩ := a.enter 7 body_7 h small clear rfl rfl rfl
  let c := a.callee s b.ac r b.i
  let ⟨z,run,pres⟩ := Offset.key_offset (b := c) self (widths.keep keep)
    (table.keep keep) clear (Nat.le_of_lt hi) pos fit
  let st := Offset.done c z x
  have done : Stable z st := overlay _ _
  have after := pres.trans done
  have ret : evalStepTbWithState b.prog tbProgramMeta 0 st =
      retDirect st s.nextFrameId ([word x,live b.ac,word b.i] ++ List.replicate 7 dead ++ [unset])
        b.k 5 4 9 body_5.locals (first b none unset unset unset)
        (firstTags b none .none .none) uint (usize x) .none := rfl
  have back : ∃ out, Steps b.prog st (a.after out (usize x) .none) ∧ Stable s out :=
    pop (keep.trans after.toPreserve) (after.top top)
      (slots := [word x,live b.ac,word b.i] ++ List.replicate 7 dead ++ [unset])
      (tag := .none) (tys := body_5.locals) (ls := first b none unset unset unset)
      (ts := firstTags b none .none .none) (dst := 9)
      (fun _ => rfl) fit.valid (fun _ => rfl) rfl rfl rfl ret
  let ⟨out,return_,stable⟩ := back
  exact ⟨out,Steps.thenDo call (Steps.thenDo run return_),stable⟩

theorem ready (b : Indexed) (s : StateTb) :
    Steps b.prog (Column.keys.checked b s) (lending b s none unset .none 0) :=
  Steps.move rfl (Steps.one rfl)

theorem between (b : Indexed) (s : StateTb) (x : Nat) :
    Steps b.prog ((callAt b none).after s (usize x) .none)
      (lending b s (some x) unset .none 0) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

end Separator
end Branch
