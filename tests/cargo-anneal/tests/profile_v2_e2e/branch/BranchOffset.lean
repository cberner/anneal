-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchEnd
public import BranchIndex

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

variable {s : StateTb} {v : Val} {t : TbTagVal} {n i x : Nat} {width : Option Nat} {raw : Bytes}

/-- Both key_offset(i+1) and key(i) read the same endpoint through the
checked key_end(i) call. The second call is followed by a try branch. -/
theorem IndexCall.endpoint (a : IndexCall) (self : Receiver s v t n)
    (widths : Widths s.mem v width) (page : Table s v raw) (clear : Clear a.k)
    (hi : i < n) (pos : branchPositions width raw n (i+1) = some x) (fit : Fits x)
    (nextClear : Clear (a.next s))
    (push : evalStepTbWith a.prog tbProgramMeta 0 (a.submit s v t i) =
      guarded a.k body_6
      (enterCalleeTb tbProgramMeta a.prog a.saved a.k.rest (a.submit s v t i) 6 body_6
        [(receiver,v),(uint,usize i)] [t,.none] (localPlace a.dst) (some a.target)))
    (dest : ∀ u, resolvePlaceDestTb a.tys (a.slots unset unset unset) (a.tags .none .none) u
        (localPlace a.dst) (.option uint) = .ok (imm a.dst,u))
    (empty : get (a.slots unset unset unset) a.dst = some unset)
    (write : set (a.slots unset unset unset) a.dst (live (someWord x)) =
      some (a.slots (live (someWord x)) unset unset))
    (tags : set (a.tags .none .none) a.dst tagged = some (a.tags tagged .none))
    (ret : ∀ z r ls ts, let st := End.done (a.callee s v r i) z x ls ts
      evalStepTbWithState a.prog tbProgramMeta 0 st =
        retDirect st s.nextFrameId (live (someWord x) :: ls) a.k a.caller a.target a.dst a.tys
          (a.slots unset unset unset) (a.tags .none .none) (.option uint) (someWord x) tagged) :
    ∃ u, Steps a.prog (a.submit s v t i) (a.after u (someWord x) tagged) ∧ Stable s u := by
  have small := Nat.le_trans (Nat.le_of_lt hi) self.header.fit
  let ⟨u,r,call,keep,top,h⟩ := a.enter 6 body_6 self small clear rfl rfl push
  let b := a.callee s v r i
  let ⟨z,ls,ts,run,pres,free⟩ := End.key_end (b := b) h (widths.keep keep)
    (page.keep keep) nextClear hi pos fit
  have done : Stable z (End.done b z x ls ts) := overlay _ _
  have after := pres.trans done
  let ⟨out,return_,stable⟩ := pop (keep.trans after.toPreserve) (after.top top)
    (slots := live (someWord x) :: ls) (fun st => free st)
    fit.option dest empty write tags (ret z r ls ts)
  exact ⟨out,Steps.thenDo call (Steps.thenDo run return_),stable⟩

namespace Offset

noncomputable abbrev begin (b : Indexed) (s : StateTb) := IndexCall.start 7 body_7 b s

abbrev tags (b : Indexed) := [TbTagVal.none,b.t] ++ List.replicate 9 .none

abbrev done (b : Indexed) (s : StateTb) (x : Nat) :=
  b.k.atPc s 7 7 1 ([word x,live b.ac,word b.i] ++ List.replicate 7 dead ++ [unset]) (tags b)

abbrev firstSlots (b : Indexed) (x t : LocalSlot) :=
  [x,live b.ac,word b.i,unset,dead,t,dead,dead,dead,dead,unset]

abbrev firstTags (b : Indexed) (t : TbTagVal) :=
  [TbTagVal.none,b.t,.none,.none,.none,t] ++ List.replicate 5 .none

noncomputable abbrev firstSite (b : Indexed) : Site :=
  ⟨b.entry,b.k,7,body_7.locals,1,3,0,firstSlots b,firstTags b⟩

variable {b : Indexed} {j : Nat}

theorem at_zero (b : Indexed) (s : StateTb) (eq : b.i = 0) :
    Steps b.prog (begin b s) ((firstSite b).before s) := by
  unfold begin IndexCall.start Site.before firstSite firstSlots
  rw [eq]
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem first (h : Receiver s b.ac b.t n) (widths : Widths s.mem b.ac width)
    (clear : Clear b.k) (eq : b.i = 0) :
    ∃ u, Steps b.prog (begin b s) (done b u (branchStart width n)) ∧ Stable s u := by
  let ⟨u,call,keep⟩ := (firstSite b).run h (Section.read_start (b := b) widths h.header.fit)
    clear (fun _ => clear) (borrow (ts' := firstTags b) (h.header.ref h.shared)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
    (fun _ _ => rfl) (fun _ => rfl) rfl rfl rfl (fun _ _ _ => rfl)
  refine ⟨u,Steps.thenDo (at_zero b s eq) (Steps.thenDo call ?_),keep⟩
  exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

abbrev prevSlots (b : Indexed) (x y z : LocalSlot) :=
  [unset,live b.ac,word b.i,unset,dead,dead,x,y,z,dead,unset]

abbrev prevTags (b : Indexed) (x t : TbTagVal) :=
  [.none,b.t,.none,.none,.none,.none,x,t,.none,.none,.none]

noncomputable abbrev prev (b : Indexed) : IndexCall :=
  ⟨b.entry,b.k,7,body_7.locals,4,5,2,6,prevSlots b,prevTags b⟩

abbrev previous (b : Indexed) (s : StateTb) (x : LocalSlot) (t : TbTagVal) (pc : Nat) :=
  b.k.atPc s 7 3 pc [unset,live b.ac,word b.i,unset,dead,dead,unset,x,dead,dead,unset]
    (prevTags b .none t)

theorem at_successor (b : Indexed) (s : StateTb) (eq : b.i = j + 1) (fit : Fits b.i) :
    Steps b.prog (begin b s) (previous b s unset .none 3) := by
  unfold begin IndexCall.start previous
  rw [eq] at fit ⊢
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (equal_op rfl rfl fit.succ_nonzero) rfl rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem subtract (b : Indexed) (s : StateTb) (t : TbTagVal)
    (eq : b.i = j + 1) (fit : Fits b.i) :
    Steps b.prog (previous b s (live b.ac) t 4) ((prev b).submit s b.ac t j) := by
  unfold previous IndexCall.submit prev prevSlots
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

theorem after_prev (b : Indexed) (s : StateTb) (fit : Fits x) :
    Steps b.prog ((prev b).after s (someWord x) tagged) (done b s x) := by
  let st := b.k.atPc s 7 5 2 (prevSlots b (live (someWord x)) dead dead)
    (prevTags b tagged .none)
  have core : execCoreCallTb {} 0 {} st (.optionUnwrap uint) [(.option uint,someWord x)]
      [tagged] uint [] = (.ok (usize x) st.mem,.none,st) := by
    change tbUnwrapSome {} 0 [] st uint (usize x) .none = _
    unfold tbUnwrapSome
    dsimp only
    rw [fit.valid]
    rfl
  have prep : Steps b.prog ((prev b).after s (someWord x) tagged) st :=
    Steps.move rfl (Steps.one rfl)
  refine Steps.thenDo prep (Steps.move
    (eval_core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      core (write_at fit.valid rfl rfl rfl rfl)) ?_)
  exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

theorem later (h : Receiver s b.ac b.t n) (widths : Widths s.mem b.ac width) (table : Table s b.ac raw)
    (clear : Clear b.k) (eq : b.i = j + 1) (hi : j < n)
    (pos : branchPositions width raw n (j+1) = some x) (fit : Fits x) :
    ∃ u, Steps b.prog (begin b s) (done b u x) ∧ Stable s u := by
  have small : Fits b.i := by rw [eq]; exact fit_count (Nat.le_trans hi h.header.fit)
  have loan : ∃ u t, Steps b.prog (previous b s unset .none 3)
      (previous b u (live b.ac) t 4) ∧ Stable s u ∧ Ref u ty_4 b.ac t :=
    borrow (ts' := prevTags b .none) (h.header.ref h.shared) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨v,t,borrow_,keep,ref⟩ := loan
  have self : Receiver v b.ac t n := ⟨h.header.keep keep.toPreserve,ref.live,(h.keep keep).below⟩
  let ⟨u,call,stable⟩ := (prev b).endpoint self (widths.keep keep.toPreserve)
    (table.keep keep.toPreserve) clear hi pos fit clear rfl (fun _ => rfl) rfl rfl rfl
    (fun _ _ _ _ => rfl)
  exact ⟨u,Steps.thenDo (at_successor b s eq small) (Steps.thenDo borrow_
    (Steps.thenDo (subtract b v t eq small) (Steps.thenDo call (after_prev b u fit)))),
    keep.trans stable⟩

/-- An in-bounds separator starts either at the key section itself or
at the preceding separator's checked end. -/
theorem key_offset (h : Receiver s b.ac b.t n) (widths : Widths s.mem b.ac width)
    (table : Table s b.ac raw) (clear : Clear b.k) (hi : b.i ≤ n)
    (pos : branchPositions width raw n b.i = some x) (fit : Fits x) :
    ∃ u, Steps b.prog (begin b s) (done b u x) ∧ Stable s u := by
  cases eq : b.i with
  | zero =>
    rw [eq,show branchPositions width raw n 0 = some (branchStart width n)
        from by cases width <;> rfl] at pos
    cases pos
    exact first (b := b) h widths clear eq
  | succ j =>
    rw [eq] at pos hi
    exact later (b := b) h widths table clear eq hi pos fit

end Offset
end Branch
