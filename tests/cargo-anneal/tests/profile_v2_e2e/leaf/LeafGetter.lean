-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafSection

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

abbrev varRest : List LocalSlot :=
  List.replicate 4 dead ++ [unset, unset] ++ List.replicate 14 dead ++
    [unset, unset, dead, unset, dead, dead, dead, unset]

abbrev slotsBeforeRead := [dead, dead, dead, dead, unset, unset, unset]

abbrev Key.endHead (b : Key) (x y : LocalSlot) :=
  [unset, live b.ac, word b.i, x, y]

abbrev Key.countSlots (b : Key) (x y : LocalSlot) :=
  b.endHead unset (word b.i) ++ [x,y,dead,unset,dead,unset,dead,dead,dead] ++
    slotsBeforeRead ++ varRest

abbrev Key.startSlots (b : Key) (x y : LocalSlot) :=
  [unset, live b.ac, word b.i, unset, dead, x, y, dead, dead, dead, unset]

abbrev Key.fixedSlots (b : Key) (w : Nat) (x y : LocalSlot) :=
  b.endHead unset dead ++ [dead,dead,unit,unset,word w,unset,unset,x,y] ++
    slotsBeforeRead ++ varRest

abbrev Key.endTags (b : Key) :=
  [.none,b.t] ++ List.replicate 47 .none

abbrev Key.startTags (b : Key) :=
  [.none,b.t] ++ List.replicate 9 .none

/-- The three unary getter calls made by key_start / key_end. -/
inductive Getter where
  | count
  | start
  | fixed (width : Nat)

namespace Getter

abbrev caller : Getter → Nat
  | .start => keyStartId
  | _ => keyEndId

abbrev block : Getter → Nat
  | .count => 0
  | .start => 1
  | .fixed _ => 4

abbrev pc : Getter → Nat
  | .start => 4
  | _ => 6

abbrev dst : Getter → Nat
  | .fixed _ => 12
  | _ => 5

abbrev isSection : Getter → Bool
  | .count => false
  | _ => true

abbrev slots (g : Getter) (b : Key) : LocalSlot → LocalSlot → List LocalSlot :=
  match g with
  | .count => b.countSlots
  | .start => b.startSlots
  | .fixed w => b.fixedSlots w

abbrev tags (g : Getter) (b : Key) (t : TbTagVal) : List TbTagVal :=
  match g with
  | .count => [.none,b.t] ++ List.replicate 4 .none ++ [t] ++ List.replicate 42 .none
  | .start => [.none,b.t] ++ List.replicate 4 .none ++ [t] ++ List.replicate 4 .none
  | .fixed _ => [.none,b.t] ++ List.replicate 11 .none ++ [t] ++ List.replicate 35 .none

abbrev before (g : Getter) (b : Key) (s : StateTb) :=
  b.k.atPc s g.caller g.block (g.pc-1) (g.slots b unset unset) (g.tags b .none)

abbrev calling (g : Getter) (b : Key) (s : StateTb) (t : TbTagVal) :=
  b.k.atPc s g.caller g.block g.pc (g.slots b unset (live b.ac)) (g.tags b t)

abbrev saved (g : Getter) (b : Key) :=
  b.k.frame g.caller g.block g.pc (g.slots b unset unset) (g.tags b .none)

abbrev next (g : Getter) (b : Key) (s : StateTb) (t : TbTagVal) : Key :=
  {b with k := nextLink s (g.saved b) b.k.rest g.dst (g.block+1), t := t}

abbrev after (g : Getter) (b : Key) (s : StateTb) (x : Nat) :=
  b.k.atPc s g.caller (g.block + 1) 0 (g.slots b (word x) unset) (g.tags b .none)

abbrev callee (g : Getter) := if g.isSection then sectionId else countId

noncomputable abbrev body (g : Getter) := if g.isSection then sectionBody else countBody
noncomputable abbrev tys (g : Getter) := match g with
  | .start => keyStartBody.locals
  | _ => keyEndBody.locals

noncomputable abbrev begin (g : Getter) (b : Key) (s : StateTb) :=
  if g.isSection then b.sectionBegin s else numAt b.k s b.ac b.t 0 unset

abbrev done (g : Getter) (b : Key) (s : StateTb) (x : Nat) :=
  if g.isSection then b.sectionDone s x else numAt b.k s b.ac b.t 1 (word x)

abbrev retire (g : Getter) (b : Key) (x : Nat) :=
  if g.isSection then [word x, live b.ac, dead] ++ emptyPhase ++ emptyPhase
    else [word x, live b.ac]

abbrev result (g : Getter) (fmt : Layout) (n : Nat) :=
  if g.isSection then keyBase fmt n else n

end Getter

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace Getter

variable {s z : StateTb} {b : Key} {n : Nat} {fmt : Layout} {t : TbTagVal}

theorem prepare (g : Getter) (h : Ref s Anneal.Redb.LeafField.leaf b.ac b.t) :
    ∃ u t, Steps b.prog (g.before b s) (g.calling b u t) ∧ Stable s u ∧
      Ref u Anneal.Redb.LeafField.leaf b.ac t := by
  cases g with
  | count =>
    exact borrow (ts' := tags (count) b) h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (fun _ => rfl) rfl
  | start =>
    exact borrow (ts' := tags (start) b) h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (fun _ => rfl) rfl
  | fixed w =>
    exact borrow (ts' := tags (fixed w) b) h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (fun _ => rfl) rfl

theorem push (g : Getter) (h : Receiver s b.ac b.t n) (loan : Shared s Anneal.Redb.LeafField.leaf b.ac t) :
    ∃ u v, Steps b.prog (g.calling b s t) (g.begin (g.next b s v) u) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧ Receiver u b.ac v n := by
  let st := g.calling b s t
  have ready : Stable s st := overlay _ _
  have params : Params st [accessor] [b.ac] [t] := .shared (loan.keep ready.toPreserve) .nil
  have callOk : evalStepTbWith b.prog tbProgramMeta 0 st = continuing
      (enterCalleeTb tbProgramMeta b.prog (g.saved b) b.k.rest st g.callee g.body
        [(accessor,b.ac)] [t] (localPlace g.dst) (some (g.block + 1))) := by
    unfold st
    cases g <;> rfl
  have md : lookupBodyTbMeta g.callee g.body.tbMeta [] = {} := by cases g <;> rfl
  have sig : (g.body.locals.drop 1).take g.body.argumentCount = [accessor] := by cases g <;> rfl
  let ⟨u,ts,step,pres,top,live⟩ := direct (s := st) (p := b.prog) (body := g.body)
    h.header.call h.below params rfl md sig callOk
  have keep := ready.toPreserve.trans pres
  cases live with
  | plain bad _ => cases bad
  | @shared _ _ v _ _ _ inner more =>
    cases more
    refine ⟨u,v,?_,keep,top,h.header.keep keep,inner,top.below⟩
    unfold st at step
    cases g <;> exact step

theorem body_run (g : Getter) (h : Receiver s b.ac b.t n) (widths : Widths s.mem b.ac fmt) :
    ∃ u, Steps b.prog (g.begin b s) (g.done b u (g.result fmt n)) ∧ Stable s u := by
  cases g with
  | count => exact num_pairs b.entry b.k h.header h.shared
  | start => exact key_section_start (b := b) h widths
  | fixed _ => exact key_section_start (b := b) h widths

theorem resume (g : Getter) (b : Key) (t : TbTagVal) (pres : Preserve s z)
    (top : Top z s.nextFrameId s.tbState.frames) {x : Nat} (fit : Fits x) :
    ∃ u, Steps b.prog (g.done (g.next b s t) z x) (g.after b u x) ∧ Stable s u := by
  let st := g.done (g.next b s t) z x
  have ready : Stable z st := by unfold st; cases g <;> exact overlay _ _
  have ret : evalStepTbWithState b.prog tbProgramMeta 0 st =
      retDirect st s.nextFrameId (g.retire b x) b.k g.caller (g.block+1) g.dst g.tys
        (g.slots b unset unset) (g.tags b .none) uint (usize x) .none := by
    unfold st
    cases g <;> rfl
  exact pop (pres.trans ready.toPreserve) (ready.top top)
    (slots := g.retire b x) (tys := g.tys) (ls := g.slots b unset unset)
    (ts := g.tags b .none) (dst := g.dst) (old := none)
    (fun _ => by cases g <;> rfl) fit.valid (fun _ => by cases g <;> rfl)
    (by cases g <;> rfl) (by cases g <;> rfl) (by cases g <;> rfl) ret

theorem run (g : Getter) (h : Receiver s b.ac b.t n) (widths : Widths s.mem b.ac fmt) :
    ∃ u, Steps b.prog (g.before b s) (g.after b u (g.result fmt n)) ∧ Stable s u := by
  have fit : Fits (g.result fmt n) := by
    cases g with
    | count => exact Nat.lt_of_le_of_lt h.header.fit (by decide)
    | start => exact base_fits h.header.fit fmt
    | fixed _ => exact base_fits h.header.fit fmt
  let ⟨u, t, borrow, keep, ref⟩ := g.prepare (b := b) (h.header.ref h.shared)
  let ⟨v, r, call, pres, top, recv⟩ := g.push (b := b) (h.keep keep) ref.live
  let ⟨z, body, after⟩ := g.body_run (b := g.next b u r) recv
    (widths.keep (keep.toPreserve.trans pres))
  let ⟨out, ret, final⟩ := g.resume b r (pres.trans after.toPreserve) (after.top top) fit
  exact ⟨out, Steps.thenDo borrow (Steps.thenDo call (Steps.thenDo body ret)), keep.trans final⟩

end Getter

end Search
