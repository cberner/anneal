-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafGetter

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {b : Key} {s : StateTb} {j n x : Nat} {fmt : Layout}

abbrev Key.previous (b : Key) (s : StateTb) (x : LocalSlot) (t : TbTagVal) (pc : Nat) :=
  b.k.atPc s keyStartId 3 pc [unset,live b.ac,word b.i,unset,dead,dead,dead,x,dead,dead,unset]
    ([.none,b.t] ++ List.replicate 5 .none ++ [t,.none,.none,.none])

abbrev Key.prevSlots (b : Key) (x y z : LocalSlot) :=
  [x,live b.ac,word b.i,unset,dead,dead,dead,y,z,dead,unset]

abbrev Key.prevTags (b : Key) (x t : TbTagVal) :=
  [x,b.t] ++ List.replicate 5 .none ++ [t,.none,.none,.none]

abbrev Key.prevCall (b : Key) (s : StateTb) (j : Nat) (t : TbTagVal) :=
  b.k.atPc s keyStartId 4 2 (b.prevSlots unset (live b.ac) (word j)) (b.prevTags .none t)

abbrev Key.prevSaved (b : Key) :=
  b.k.frame keyStartId 4 2 (b.prevSlots unset unset unset) b.startTags

abbrev Key.prevKey (b : Key) (s : StateTb) (j : Nat) (t : TbTagVal) : Key :=
  {b with k := nextLink s b.prevSaved b.k.rest 0 5, i := j, t := t}

abbrev Key.prevAfter (b : Key) (s : StateTb) (x : Nat) :=
  b.k.atPc s keyStartId 5 0 (b.prevSlots (live (someWord x)) unset unset) (b.prevTags tagged .none)

abbrev Key.fromIndex (b : Key) (s : StateTb) (x : Nat) :=
  b.boundDone s false x ([live b.ac,word b.i] ++ List.replicate 7 dead ++ [unset])
    ([b.t] ++ List.replicate 9 .none)

theorem first_index (b : Key) (s : StateTb) (eq : b.i = 0) :
    Steps b.prog (b.boundBegin s false) (Getter.start.before b s) := by
  unfold Key.boundBegin Getter.before Getter.slots Key.startSlots
  rw [eq]
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem first_done (b : Key) (s : StateTb) (fit : Fits x) :
    Steps b.prog (Getter.start.after b s x) (b.fromIndex s x) := by
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (fit.someResult rfl) fit.option rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem first_run (h : Receiver s b.ac b.t n) (widths : Widths s.mem b.ac fmt)
    (eq : b.i = 0) : BoundRun b s false (keyBase fmt n) := by
  let ⟨u, core, stable⟩ := Getter.start.run (b := b) h widths
  have steps := Steps.thenDo (first_index b s eq) (Steps.thenDo core
    (first_done b u (base_fits h.header.fit fmt)))
  exact ⟨u, _, _, steps, stable, fun _ => rfl⟩

theorem previous_index (b : Key) (s : StateTb) (eq : b.i = j + 1) (fit : Fits b.i) :
    Steps b.prog (b.boundBegin s false) (b.previous s unset .none 2) := by
  unfold Key.boundBegin Key.previous
  rw [eq] at fit ⊢
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (equal_op rfl rfl fit.succ_nonzero) rfl rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem previous_step (b : Key) (s : StateTb) (t : TbTagVal)
    (eq : b.i = j + 1) (fit : Fits b.i) :
    Steps b.prog (b.previous s (live b.ac) t 3) (b.prevCall s j t) := by
  unfold Key.previous Key.prevCall Key.prevSlots
  rw [eq] at fit ⊢
  have pred : Fits j := Nat.lt_trans (Nat.lt_succ_self _) fit
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (sizeOp (.inr (.inl rfl)) rfl rfl fit.pred) pred.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl pred.valid rfl rfl rfl rfl) ?_
  exact Steps.one rfl

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured
open Anneal.Redb.Retained

variable {b : Key} {s z : StateTb} {j n x : Nat} {fmt : Layout} {raw : Bytes} {t : TbTagVal}

theorem prev_prepare (h : Receiver s b.ac b.t n)
    (eq : b.i = j+1) (fit : Fits b.i) :
    ∃ u t, Steps b.prog (b.boundBegin s false) (b.prevCall u j t) ∧ Stable s u ∧
      Shared u Anneal.Redb.LeafField.leaf b.ac t := by
  have loan : ∃ u t, Steps b.prog (b.previous s unset .none 2)
      (b.previous u (live b.ac) t 3) ∧ Stable s u ∧ Ref u Anneal.Redb.LeafField.leaf b.ac t :=
    borrow (ts' := b.prevTags .none) (h.header.ref h.shared) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,re,keep,valid⟩ := loan
  exact ⟨u,t,Steps.thenDo (previous_index b s eq fit) (Steps.thenDo re
    (previous_step b u t eq fit)),keep,valid.live⟩

theorem prev_push (h : Receiver s b.ac b.t n) (loan : Shared s Anneal.Redb.LeafField.leaf b.ac t)
    (fit : j ≤ 65535) :
    ∃ u v, Steps b.prog (b.prevCall s j t) ((b.prevKey s j v).boundBegin u true) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧ Receiver u b.ac v n := by
  let st := b.prevCall s j t
  have ready : Stable s st := overlay _ _
  have params : Params st [accessor,uint] [b.ac,usize j] [t,.none] :=
    .shared (loan.keep ready.toPreserve) (.plain rfl .nil)
  have callOk : evalStepTbWith b.prog tbProgramMeta 0 st = continuing
      (enterCalleeTb tbProgramMeta b.prog b.prevSaved b.k.rest st keyEndId keyEndBody
        [(accessor,b.ac),(uint,usize j)] [t,.none] (localPlace 0) (some 5)) := rfl
  let ⟨u,ts,step,pres,top,live⟩ := direct (s := st) (p := b.prog) (body := keyEndBody)
    (indexed h.header fit) h.below params rfl rfl rfl callOk
  have keep := ready.toPreserve.trans pres
  cases live with
  | plain bad _ => cases bad
  | @shared _ _ v _ _ _ inner more =>
    cases more with
    | plain _ rest =>
      cases rest
      exact ⟨u,v,step,keep,top,h.header.keep keep,inner,top.below⟩

theorem prev_resume (b : Key) (j : Nat) (t : TbTagVal) (pres : Preserve s z)
    (top : Top z s.nextFrameId s.tbState.frames) (fit : Fits x)
    (ls : List LocalSlot) (ts : List TbTagVal) (free : ∀ st, tbRetireSlots st ls = .ok st) :
    ∃ u, Steps b.prog ((b.prevKey s j t).boundDone z true x ls ts)
      (b.fromIndex u x) ∧ Stable s u := by
  let st := (b.prevKey s j t).boundDone z true x ls ts
  have ready : Stable z st := overlay _ _
  have ret : evalStepTbWithState b.prog tbProgramMeta 0 st =
      retDirect st s.nextFrameId (live (someWord x) :: ls) b.k keyStartId 5 0 keyStartBody.locals
        (b.prevSlots unset unset unset) b.startTags (.option uint) (someWord x) tagged := rfl
  have resume : ∃ u, Steps b.prog st (b.prevAfter u x) ∧ Stable s u :=
    pop (pres.trans ready.toPreserve) (ready.top top)
      (slots := live (someWord x) :: ls) (tys := keyStartBody.locals)
      (ls := b.prevSlots unset unset unset) (ts := b.startTags) (dst := 0)
      (tag := tagged) (fun st => free st) fit.option (fun _ => rfl) rfl rfl rfl ret
  let ⟨u, done, keep⟩ := resume
  refine ⟨u, Steps.thenDo done ?_, keep⟩
  exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

def EndCalls (s : StateTb) (ac : Val) (fmt : Layout) (raw : Bytes) (n : Nat) : Prop :=
  ∀ {u : StateTb} (b : Key) {x}, Preserve s u → b.ac = ac →
    Receiver u b.ac b.t n → b.i < n →
    keyPositions fmt raw n (b.i + 1) = some x → x ≤ raw.length →
    BoundRun b u true x

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured
open Anneal.Redb.Retained

variable {s u : StateTb} {b : Key} {ac : Val} {j n x : Nat} {fmt : Layout} {raw : Bytes}

theorem previous_run (endKeys : EndCalls s ac fmt raw n) (pres : Preserve s u) (eq : b.ac = ac)
    (self : Receiver u b.ac b.t n) (i : b.i = j+1) (bound : b.i < n)
    (pos : keyPositions fmt raw n b.i = some x) (size : Fits raw.length)
    (limit : x ≤ raw.length) : BoundRun b u false x := by
  have fit : Fits b.i := Nat.lt_of_lt_of_le bound (Nat.le_trans self.header.fit (by decide))
  have prev : j < n := Nat.lt_trans (by rw [i]; exact Nat.lt_succ_self _) bound
  let ⟨v,t,prepare,keep,loan⟩ := prev_prepare (b := b) self i fit
  let ⟨z,r,call,stable,top,child⟩ :=
    prev_push (b := b) (self.keep keep) loan (Nat.le_trans (Nat.le_of_lt prev) self.header.fit)
  rw [i] at pos
  let ⟨k,ls,ts,run,after,plain⟩ := endKeys (b.prevKey v j r)
    ((pres.trans keep.toPreserve).trans stable) eq child prev pos limit
  let ⟨out,done,final⟩ := prev_resume b j r (stable.trans after.toPreserve)
    (after.top top) (Nat.lt_of_le_of_lt limit size) ls ts plain
  exact ⟨out, _, _, Steps.thenDo prepare (Steps.thenDo call (Steps.thenDo run done)),
    keep.trans final, fun _ => rfl⟩

theorem key_start (endKeys : EndCalls s ac fmt raw n) (widths : Widths s.mem ac fmt)
    (size : Fits raw.length) : EndpointCalls s ac fmt raw n := by
  intro u b last x pres arg self bound pos limit
  cases last with
  | true => exact endKeys b pres arg self bound pos limit
  | false =>
    change keyPositions fmt raw n b.i = some x at pos
    cases i : b.i with
    | zero =>
      have base : keyPositions fmt raw n 0 = some (keyBase fmt n) := by
        unfold keyPositions keyBase
        cases fmt.keyWidth <;> rfl
      rw [i,base] at pos
      have data : Widths u.mem b.ac fmt := by rw [arg]; exact widths.keep pres
      cases pos
      exact first_run (b := b) self data i
    | succ j => exact previous_run (b := b) endKeys pres arg self i bound pos size limit

end Search
