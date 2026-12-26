-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchSlice

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Separator

structure Access where
  b : Indexed
  x : Nat
  y : Nat
  w : Window

namespace Access

abbrev begin (c : Access) (s : StateTb) := (Load.key c.x c.y).windowAt c.b s c.w

abbrev locals (c : Access) (head tail : List LocalSlot) :=
  Load.keyInit c.b c.x c.y ++ head ++ [live c.w.page,dead] ++ tail ++ [live c.w.object]

abbrev tags (c : Access) (arg loan value src : TbTagVal) :=
  [TbTagVal.none,c.b.t] ++ List.replicate 20 .none ++
    [arg,loan,value,src,c.w.returned,.none,.none,.none,.none,c.w.original]

abbrev pair (c : Access) (s : StateTb) :=
  c.b.k.atPc s 5 11 7
    (c.locals [unset,unset,unset,live c.w.page] [unset,word c.x,word c.y])
    (c.tags .none .none .none c.w.loan)

abbrev ready (c : Access) (s : StateTb) :=
  c.b.k.atPc s 5 11 10
    (c.locals [unset,unset,unset,live c.w.page] [live (halfOpen c.x c.y),dead,dead])
    (c.tags .none .none .none c.w.loan)

abbrev result (c : Access) (s : StateTb) (v : Val) (t : TbTagVal) :=
  c.b.k.atPc s 5 12 0
    (c.locals [unset,unset,live v,unset] [unset,dead,dead]) (c.tags .none .none t .none)

abbrev lending (c : Access) (s : StateTb) (v : Val) (t : TbTagVal) :=
  c.b.k.atPc s 5 12 2
    (c.locals [unset,unset,live v,dead] [dead,dead,dead]) (c.tags .none .none t .none)

abbrev lent (c : Access) (s : StateTb) (v : Val) (t r : TbTagVal) :=
  c.b.k.atPc s 5 12 3
    (c.locals [unset,live v,live v,dead] [dead,dead,dead]) (c.tags .none r t .none)

abbrev packing (c : Access) (s : StateTb) (v : Val) (t r q : TbTagVal) :=
  c.b.k.atPc s 5 12 4
    (c.locals [live v,live v,live v,dead] [dead,dead,dead]) (c.tags q r t .none)

variable {c : Access} {s : StateTb} {raw xs : Bytes} {v : Val} {t : TbTagVal}

theorem range (c : Access) (s : StateTb) (fx : Fits c.x) (fy : Fits c.y) :
    Steps c.b.prog (c.begin s) (c.ready s) := by
  have prep : Steps c.b.prog (c.begin s) (c.pair s) := by
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fx.valid rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl fy.valid rfl rfl rfl rfl)
  refine Steps.thenDo prep ?_
  unfold ready halfOpen
  rw [show UInt64.ofNat c.x = UInt64.ofNat (BitVec.ofNat 128 c.x).toNat from congrArg _ fx.bits.symm,
    show UInt64.ofNat c.y = UInt64.ofNat (BitVec.ofNat 128 c.y).toNat from congrArg _ fy.bits.symm]
  exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

theorem take (page : View s c.w.page c.w.loan raw)
    (limit : LimitedAt s.mem c.w.ptr) (below : Below s.nextFrameId s.tbState.frames)
    (le : c.x ≤ c.y) (bound : c.y ≤ raw.length) :
    ∃ u v t, Steps c.b.prog (c.begin s) (c.result u v t) ∧
      Stable s u ∧ View u v t ((raw.drop c.x).take (c.y-c.x)) := by
  have fy : Fits c.y := Nat.lt_of_le_of_lt bound page.size
  have fx : Fits c.x := Nat.lt_of_le_of_lt le fy
  have keep : Stable s (c.ready s) := overlay _ _
  let ⟨u,v,t,exec,pres,view⟩ := index_at (page.keep keep.toPreserve) below limit le bound 24
  refine ⟨u,v,t,Steps.thenDo (c.range s fx fy) (Steps.one ?_),keep.trans pres,view⟩
  exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exec (write_at view.check rfl rfl rfl rfl)

theorem reborrow (c : Access) (view : View s v t xs) :
    ∃ u r q, Steps c.b.prog (c.result s v t) (c.packing u v t r q) ∧ Stable s u ∧ View u v q xs := by
  have first : ∃ u r, Steps c.b.prog (c.lending s v t) (c.lent u v t r) ∧
      Stable s u ∧ Ref u bytes v r :=
    borrow (ts' := fun r => c.tags .none r t .none) view.ref
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨z,r,one,keep,ref⟩ := first
  have second : ∃ u q, Steps c.b.prog (c.lent z v t r) (c.packing u v t r q) ∧
      Stable z u ∧ Ref u bytes v q :=
    borrow (ts' := fun q => c.tags q r t .none) ref
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,q,two,pres,next⟩ := second
  have stable := keep.trans pres
  exact ⟨u,r,q,Steps.thenDo (Steps.move rfl (Steps.one rfl)) (Steps.thenDo one two),
    stable,view.retag stable.mem next.live⟩

end Access
end Separator
end Branch
