-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchPack
public import BranchPortion
public import BranchTry

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Separator

abbrev returnSlots (b : Indexed) (v obj : Val) :=
  [live (packedSlice false v),live b.ac,word b.i,dead,dead,dead,dead,dead,unset] ++
    List.replicate 8 dead ++ [unset,dead,unset] ++ List.replicate 11 dead ++ [live obj]

abbrev done (b : Indexed) (s : StateTb) (v obj : Val) (t tag : TbTagVal) :=
  b.k.atPc s 5 13 0 (returnSlots b v obj)
    ([packedTag t,b.t] ++ List.replicate 29 .none ++ [tag])

namespace Access

abbrev packed (c : Access) (s : StateTb) (v : Val) (t r z : TbTagVal) :=
  c.b.k.atPc s 5 12 5
    (live (packedSlice false v) :: (c.locals [unset,live v,live v,dead] [dead,dead,dead]).tail)
    (packedTag z :: (c.tags .none r t .none).tail)

variable {s : StateTb} {v : Val} {q t : TbTagVal} {xs : Bytes}

theorem result_some (c : Access) (t r : TbTagVal) (view : View s v q xs) :
    ∃ u z, Steps c.b.prog (c.packing s v t r q) (c.packed u v t r z) ∧
      Stable s u ∧ View u v z xs := by
  let st := c.packing s v t r q
  have init : Stable s st := overlay _ _
  let ⟨u,z,eval,pres,good⟩ := pack
    (ls := c.locals [live v,live v,live v,dead] [dead,dead,dead])
    (ls' := c.locals [unset,live v,live v,dead] [dead,dead,dead])
    (ts := c.tags q r t .none) (ts' := c.tags .none r t .none)
    (view.keep init.toPreserve) rfl
  refine ⟨u,z,Steps.one ?_,init.trans pres,good⟩
  exact statement (body := body_5) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl eval (write_local (packed_valid good false) rfl rfl rfl) rfl)

theorem finish (c : Access) (s : StateTb) (v : Val) (t r z : TbTagVal) :
    Steps c.b.prog (c.packed s v t r z) (done c.b s v c.w.object z c.w.original) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem output (c : Access) (view : View s v t xs) :
    ∃ u z, Steps c.b.prog (c.result s v t) (done c.b u v c.w.object z c.w.original) ∧
      Stable s u ∧ View u v z xs := by
  let ⟨_,r,_,loan,keep,ready⟩ := c.reborrow view
  let ⟨u,z,some_,after,good⟩ := c.result_some t r ready
  exact ⟨u,z,Steps.thenDo loan (Steps.thenDo some_ (c.finish u v t r z)),keep.trans after,good⟩

end Access

/-- Lookup of one visible separator, from the two indexed offset reads
through the PageImpl memory call, range check and borrowed Option result. -/
theorem key {s : StateTb} {b : Indexed} {n : Nat} {width : Option Nat} {raw xs : Bytes}
    (h : Receiver s b.ac b.t n) (widths : Widths s.mem b.ac width)
    (page : Table s b.ac raw) (clear : Clear b.k) (hi : b.i < n)
    (interval : KeyInterval raw (branchPositions width raw n) b.i xs) :
    ∃ u v obj t tag, Steps b.prog (Column.keys.begin b s) (done b u v obj t tag) ∧
      Stable s u ∧ View u v t xs := by
  let ⟨x,y,lo,stop,le,bound,eq⟩ := interval
  subst xs
  have fy : Fits y := Nat.lt_of_le_of_lt bound page.size
  have fx : Fits x := Nat.lt_of_le_of_lt le fy
  let ⟨r,limits,kr⟩ := bounds (b := b) h widths page clear hi lo stop fx fy
  let ⟨z,w,load,kz,view,limit⟩ := (Load.key x y).window (b := b) (h.keep kr)
    (page.keep kr.toPreserve) clear
  let c : Access := ⟨b,x,y,w⟩
  have before := kr.trans kz
  let ⟨_,v,_,get_,seen,part⟩ := Access.take (c := c) view limit (h.keep before).below le bound
  let ⟨u,t,finish,after,good⟩ := c.output part
  refine ⟨u,v,w.object,t,w.original,?_,before.trans (seen.trans after),good⟩
  exact Steps.thenDo limits (Steps.thenDo (check_flow b r x fy)
    (Steps.thenDo (accept b r x fy) (Steps.thenDo load (Steps.thenDo get_ finish))))

end Separator
end Branch
