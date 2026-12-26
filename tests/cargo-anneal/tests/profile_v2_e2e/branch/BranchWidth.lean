-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchSize
public import ReadProject
public import LeafWidths

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument Field)

/-- A branch stores one optional separator width. The relative offsets
in the variable-width case use the page table instead. -/
def Widths (m : MemoryState) (v : Val) (w : Option Nat) : Prop :=
  ∃ aid off, v = argument aid off ∧ Field m aid off 0 16 widthTy (optWidth w) 32 ∧
    ∀ n, w = some n → Fits n

variable {s u : StateTb} {v : Val} {w : Option Nat}

theorem Widths.keep (h : Widths s.mem v w) (pres : Preserve s u) : Widths u.mem v w := by
  rw [pres.mem]
  exact h

namespace Section

abbrev extra := [dead,dead,dead,dead,unset,unset]
abbrev row := [dead,dead,dead,dead,dead,unset,dead,dead,unset,unset]
abbrev shortRow := [dead,dead,dead,dead,unset,dead,dead,unset,unset]

abbrev slots (v : Val) (x y : LocalSlot) := [unset,live v,x,y] ++ row ++ extra ++ shortRow
abbrev tags (t a : TbTagVal) := [TbTagVal.none,t,.none,a] ++ List.replicate 25 .none

noncomputable abbrev beginning : Getter :=
  ⟨8,body_8,20,1,fun v x => word x :: (slots v dead dead).tail,fun t => tags t .none⟩

abbrev before (b : Indexed) (s : StateTb) :=
  b.k.atPc s 8 0 2 (slots b.ac unset unset) (tags b.t .none)
abbrev arg (b : Indexed) (s : StateTb) (p : PtrVal) (t : TbTagVal) :=
  b.k.atPc s 8 0 3 (slots b.ac unset (live (.ptr p))) (tags b.t t)
abbrev switch (b : Indexed) (s : StateTb) (test : Bool) :=
  b.k.atPc s 8 1 0 (slots b.ac (flag test) unset) (tags b.t .none)

variable {b : Indexed} {n : Nat}

theorem test (self : Receiver s b.ac b.t n) (width : Widths s.mem b.ac w) :
    ∃ u, Steps b.prog (beginning.start b.k s b.ac b.t) (switch b u w.isNone) ∧
      Stable s u := by
  let ⟨aid,off,eq,field,_⟩ := width
  let p := widthPtr aid off 0
  let st := before b s
  have prep : Steps b.prog (beginning.start b.k s b.ac b.t) st := Steps.move rfl (Steps.one rfl)
  have init : Stable s st := overlay _ _
  have shared := self.shared.keep init.toPreserve
  rw [eq] at shared
  let ⟨v,t,project,pres,loan⟩ := Width.project (branch := true) (locals := body_8.locals)
    (s := st) (i := 2) (ls := slots b.ac unset unset) (ts := tags b.t .none)
    (asWidth field) 3 shared rfl rfl rfl (by rw [eq]; rfl) rfl
  have lend : Steps b.prog st (arg b v p t) :=
    Steps.one (statement (body := body_8) rfl rfl rfl rfl
      (assign (s' := v) rfl rfl project (write_local rfl rfl rfl rfl) rfl))
  have atCall : Stable v (arg b v p t) := overlay _ _
  have keep := (init.trans pres).trans atCall
  have h : Width (arg b v p t).mem aid off 0 w 32 := by rw [keep.mem]; exact asWidth field
  let ⟨u,exec,stable⟩ := h.core (loan.keep atCall.toPreserve) (self.keep keep).below 2
  refine ⟨u,Steps.thenDo prep (Steps.thenDo lend (Steps.one ?_)),keep.trans stable⟩
  exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl exec
    (write_at rfl rfl rfl rfl rfl)

end Section
end Branch
