-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchIndex
public import BranchCompare
public import BranchChild

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Stop

abbrev block : Stop → Nat
  | .hit .. => 10
  | .miss .. => 21

abbrev target : Stop → Nat
  | .hit .. => 12
  | .miss .. => 22

abbrev pc : Stop → Nat
  | .hit .. => 8
  | .miss .. => 10

abbrev dst : Stop → Nat
  | .hit .. => 26
  | .miss .. => 56

abbrev middle : Stop → List LocalSlot
  | .hit lo hi mid v _ =>
    [word lo,word hi,dead,unit,unit,unset,dead,dead,word mid,dead,dead,
     live (.ordering .equal),dead,dead,live v,dead,dead,dead,unset]
  | .miss lo hi =>
    [word lo,word hi,dead,dead,unit,dead,dead,dead,dead,dead,dead,dead,
     dead,dead,dead,dead,dead,dead,unset]

abbrev slots (stop : Stop) (a : Frame) (page ret arg idx : LocalSlot) :=
  let xs := [word stop.index,page,ret,arg,idx]
  match stop with
  | .hit .. => a.args.locals unset stop.middle xs
  | .miss .. => a.args.locals unset stop.middle (miss := xs)

abbrev tags (stop : Stop) (a : Frame) (page ret arg : TbTagVal) :=
  [TbTagVal.none,a.args.accessorTag,a.args.queryTag] ++
    match stop with
    | .hit _ _ _ _ t =>
      List.replicate 14 .none ++ [t] ++ List.replicate 7 .none ++ [page,ret,arg] ++
        List.replicate 33 .none
    | .miss .. => List.replicate 52 .none ++ [page,ret,arg,.none,.none,.none]

noncomputable abbrev site (stop : Stop) (a : Frame) : IndexCall :=
  ⟨a.entry,a.link,a.id,a.body.locals,stop.block,stop.target,stop.pc,stop.dst,
    stop.slots a unset,stop.tags a .none⟩

abbrev lending (stop : Stop) (a : Frame) (s : StateTb) (x : LocalSlot)
    (t : TbTagVal) (after : Nat) :=
  a.link.atPc s a.id stop.block (stop.pc-3+after)
    (stop.slots a unset unset x dead) (stop.tags a .none .none t)

abbrev exhausted (a : Frame) (s : StateTb) (lo hi : Nat) :=
  a.link.atPc s a.id 21 2
    (a.args.locals unset (middle (.miss lo hi))) a.args.tags

abbrev clearedLocals (a : Frame) (s : StateTb) (lo hi : Nat) :=
  a.link.atPc s a.id 16 5
    (a.args.locals unset
      [word lo,word hi,dead,unit,unit,unset,dead,dead,dead,dead,dead,dead,
       dead,dead,dead,dead,dead,dead,unset]) a.args.tags

theorem drop_pair (a : Frame) (s : StateTb) (lo hi : Nat) :
    Steps a.prog (a.branch s lo hi 16) (clearedLocals a s lo hi) := by
  unfold Frame.branch clearedLocals Frame.id
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

abbrev skipDebug (a : Frame) (s : StateTb) (lo hi : Nat) :=
  let ls := [unset,live a.args.accessor,live a.args.query] ++ (middle (.miss lo hi)) ++
    [dead,unset] ++ List.replicate 5 dead ++
    [dead,unset,unset,dead,unset,unit,flag false] ++ List.replicate 9 dead ++
    [unset] ++ assertEqSlots ++ List.replicate 5 dead ++ assertEqCopies
  a.link.atPc s a.id 16 10 ls a.args.tags

theorem debug_flag (a : Frame) (s : StateTb) (lo hi : Nat) :
    Steps a.prog (a.branch s lo hi 16) (skipDebug a s lo hi) := by
    refine Steps.thenDo (drop_pair a s lo hi) ?_
    unfold clearedLocals skipDebug Frame.id
    cases a.fixed <;> (
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      exact Steps.one (assignAt (x := .bool false) (tag := .none) rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl))

theorem drain (a : Frame) (s : StateTb) (lo hi : Nat) :
    Steps a.prog ((miss lo hi).atExit a s) (exhausted a s lo hi) := by
  refine Steps.thenDo (debug_flag a s lo hi) ?_
  unfold skipDebug exhausted Frame.id
  cases a.fixed <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

theorem prepare (stop : Stop) (a : Frame) (s : StateTb) (fit : Fits stop.index) :
    Steps a.prog (stop.atExit a s) (stop.lending a s unset .none 0) := by
  cases stop with
  | miss lo hi =>
    refine Steps.thenDo (drain a s lo hi) ?_
    unfold exhausted lending Frame.id
    cases a.fixed <;> (
      refine Steps.move rfl ?_
      refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      exact Steps.one rfl)
  | hit lo hi mid v t =>
    change Steps _ (a.arm s lo hi mid v t .equal 10) _
    unfold Frame.arm lending Frame.id
    cases a.fixed <;> (
      refine Steps.move rfl ?_
      refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      exact Steps.one rfl)

variable {s : StateTb} {a : Frame} {n : Nat}

theorem lend (stop : Stop) (h : Receiver s a.args.accessor a.args.accessorTag n)
    (fit : Fits stop.index) :
    ∃ u t, Steps a.prog (stop.atExit a s)
      ((stop.site a).submit u a.args.accessor t stop.index) ∧
      Stable s u ∧ Receiver u a.args.accessor t n := by
  have loan : ∃ u t, Steps a.prog (stop.lending a s unset .none 0)
      (stop.lending a u (live a.args.accessor) t 1) ∧ Stable s u ∧ Ref u ty_4 a.args.accessor t := by
    unfold lending Frame.id
    cases stop with
    | miss lo hi =>
      cases a.fixed <;>
        exact borrow (ts' := (miss lo hi).tags a .none .none) (h.header.ref h.shared)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
    | hit lo hi mid v t =>
      cases a.fixed <;>
        exact borrow (ts' := (hit lo hi mid v t).tags a .none .none) (h.header.ref h.shared)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,step,keep,ref⟩ := loan
  refine ⟨u,t,Steps.thenDo (prepare stop a s fit) (Steps.thenDo step ?_),keep,
    h.header.keep keep.toPreserve,ref.live,(h.keep keep).below⟩
  unfold lending IndexCall.submit site Frame.id
  cases stop <;> cases a.fixed <;> exact Steps.move rfl (Steps.one
    (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl))

theorem push (stop : Stop) {t : TbTagVal}
    (h : Receiver s a.args.accessor t n) (clear : Clear a.link) (small : stop.index ≤ 65535) :
    ∃ u r, Steps a.prog ((stop.site a).submit s a.args.accessor t stop.index)
        (Column.pages.begin ((stop.site a).callee s a.args.accessor r stop.index) u) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧
      Receiver u a.args.accessor r n := by
  refine (stop.site a).enter 3 body_3 h small clear rfl rfl ?_
  unfold IndexCall.prog IndexCall.saved IndexCall.submit site Frame.id
  cases stop <;> cases a.fixed <;> rfl

theorem clear (stop : Stop) (a : Frame) (s : StateTb) (ok : Clear a.link) :
    Clear ((stop.site a).next s) := by
  unfold Clear heapFrame IndexCall.next IndexCall.saved site Frame.id
  cases a.fixed <;> exact ok

end Stop
end Branch
