-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import SearchFetch
public import LeafSlice

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {p : PtrVal} {len : UInt64} {s : StateTb} {tv : TbTagVal} {raw : Bytes}
  {x y : Nat}

theorem index_core {v : Val} (page : View s v tv raw)
    (below : Below s.nextFrameId s.tbState.frames) (limit : PageLimit s.mem v)
    (le : x ≤ y) (bound : y ≤ raw.length) :
    ∃ (z : StateTb) (key : Val) (t : TbTagVal),
      execCoreCallTb {} 4 {} s indexOp [(slice,v), (.range uint, halfOpen x y)]
        [tv,.none] slice [] = (.ok key z.mem,t,z) ∧
      Stable s z ∧ View z key t ((raw.drop x).take (y-x)) := by
  let ⟨p, n, shape, plain⟩ := page.data
  subst v
  exact index_at page below (limit p n rfl) le bound 4

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

abbrev Data.indexAt (d : Data) (s : StateTb) (x y : Nat) :=
  d.key.k.atPc s 24 4 4 (d.locals unset unset (live (halfOpen x y)) (List.replicate 8 dead))
    (d.tags (List.replicate 8 .none))

abbrev Data.taken (d : Data) (s : StateTb) (v : Val) (t : TbTagVal) :=
  d.key.k.atPc s 24 5 0
    ([unset, live d.key.ac, word d.key.i, unset, live v, unset, unset] ++
      List.replicate 8 dead ++ [live d.page])
    ([.none, d.key.t, .none, .none, t] ++ List.replicate 10 .none ++ [d.original])

abbrev Data.loanAt (d : Data) (s : StateTb) (pc : Nat) (v : Val) (t : TbTagVal)
    (tmp out : LocalSlot) (tmpTag outTag : TbTagVal) :=
  d.key.k.atPc s 24 5 pc
    ([out, live d.key.ac, word d.key.i, tmp, live v] ++ List.replicate 10 dead ++ [live d.page])
    ([outTag, d.key.t, .none, tmpTag, t] ++ List.replicate 10 .none ++ [d.original])

variable {s : StateTb} {d : Data} {x y : Nat} {raw : Bytes}

theorem index_range (d : Data) (s : StateTb) (hx : Fits x) (hy : Fits y) :
    Steps d.key.prog (d.pair s x y) (d.indexAt s x y) := by
  have left := bv_toNat_ofNat_of_lt (w := 128) (Nat.lt_trans hx (by decide))
  have right := bv_toNat_ofNat_of_lt (w := 128) (Nat.lt_trans hy (by decide))
  unfold Data.indexAt halfOpen
  rw [show UInt64.ofNat x = UInt64.ofNat (BitVec.ofNat 128 x).toNat from congrArg _ left.symm,
    show UInt64.ofNat y = UInt64.ofNat (BitVec.ofNat 128 y).toNat from congrArg _ right.symm]
  exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

theorem Data.index (page : View s d.page d.loan raw)
    (below : Below s.nextFrameId s.tbState.frames) (limit : PageLimit s.mem d.page)
    (le : x ≤ y) (bound : y ≤ raw.length) :
    ∃ u v t, Steps d.key.prog (d.indexAt s x y) (d.taken u v t) ∧
      Stable s u ∧ View u v t ((raw.drop x).take (y-x)) := by
  let st := d.indexAt s x y
  have eq : Stable s st := overlay _ _
  let ⟨u, v, t, exec, pres, view⟩ := index_core (page.keep eq.toPreserve) below limit le bound
  refine ⟨u, v, t, Steps.one ?_, eq.trans pres, view⟩
  exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exec (write_at view.check rfl rfl rfl rfl)

theorem Data.finish {v : Val} {t : TbTagVal} (d : Data) (view : View s v t raw) :
    ∃ u w, Steps d.key.prog (d.taken s v t) (d.key.done u v d.page w d.original) ∧
      Stable s u ∧ View u v w raw := by
  have cleanup : Steps d.key.prog (d.taken s v t)
      (d.loanAt s 2 v t unset unset .none .none) := Steps.move rfl (Steps.one rfl)
  have first : ∃ u x, Steps d.key.prog (d.loanAt s 2 v t unset unset .none .none)
      (d.loanAt u 3 v t (live v) unset x .none) ∧ Stable s u ∧ Ref u bytes v x :=
    borrow (ts' := fun x => [.none,d.key.t,.none,x,t] ++ List.replicate 10 .none ++ [d.original])
      view.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, x, re, pres, ref⟩ := first
  have second : ∃ z w, Steps d.key.prog (d.loanAt u 3 v t (live v) unset x .none)
      (d.loanAt z 4 v t (live v) (live v) x w) ∧ Stable u z ∧ Ref z bytes v w :=
    borrow (ts' := fun w => [w,d.key.t,.none,x,t] ++ List.replicate 10 .none ++ [d.original])
      ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨z, w, step, keep, fresh⟩ := second
  have same := pres.trans keep
  exact ⟨z, w, Steps.thenDo cleanup (Steps.thenDo re
    (Steps.thenDo step (Steps.move rfl (Steps.one rfl)))), same,
    view.retag same.mem fresh.live⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured


theorem key_body {s : StateTb} {ac : Val} {fmt : Layout} {raw : Bytes} {xs : List Entry}
    (decode : decodePage fmt raw = some (.leaf xs)) (backing : Table s ac raw)
    (calls : EndpointCalls s ac fmt raw (keys xs).length) :
    KeyBody s ac (keys xs) := by
  intro u b key pres eq recv bound read
  let ⟨x,y,first,last,le,endOk,shape⟩ := key_interval decode read
  have source : Table u b.ac raw := by rw [eq]; exact backing.keep pres
  let ⟨z,page,t,w,load,stable,view,lim⟩ := Key.page_start (b := b) source recv.shared
  let d : Data := ⟨b,page,t,w⟩
  have call : EndpointCalls s d.key.ac fmt raw (keys xs).length := by
    change EndpointCalls s b.ac fmt raw (keys xs).length
    rw [eq]
    exact calls
  let ⟨v,compute,keep⟩ := Data.both (d := d) call (pres.trans stable.toPreserve)
    (recv.keep stable) bound view.size first last le endOk
  have fitY : Fits y := Nat.lt_of_le_of_lt endOk view.size
  have fitX : Fits x := Nat.lt_of_le_of_lt le fitY
  have same := stable.trans keep
  have limitV : PageLimit v.mem page := by rw [keep.mem]; exact lim
  let ⟨q,k,f,sub,after,piece⟩ := Data.index (d := d) (view.keep keep.toPreserve)
    (recv.keep same).below limitV le endOk
  let ⟨out,r,finish,preserve,valid⟩ := d.finish piece
  refine ⟨out,k,page,r,w,
    Steps.thenDo load (Steps.thenDo compute (Steps.thenDo (index_range d v fitX fitY)
      (Steps.thenDo sub finish))), (same.trans after).trans preserve, ?_⟩
  rw [shape]
  exact valid

end Search
