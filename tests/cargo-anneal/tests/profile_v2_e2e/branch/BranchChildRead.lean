-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchChildOffset
public import BranchSlice

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Child

structure Access where
  b : Indexed
  x : Nat
  w : Window

namespace Access

abbrev slots (c : Access) (out arg : LocalSlot) (tail : List LocalSlot) :=
  Load.childInit c.b c.x ++ [unset,unset,unset,unset,out,arg,live c.w.page,dead] ++
    tail ++ [unset,live c.w.object]

abbrev tags (c : Access) (out arg : TbTagVal) :=
  [TbTagVal.none,c.b.t] ++ List.replicate 24 .none ++ [out,arg,c.w.returned] ++
    List.replicate 7 .none ++ [c.w.original]

abbrev reading (c : Access) (n : LocalSlot) :=
  c.slots unset (live c.w.page) [unset,word c.x,unset,word c.x,n]

noncomputable abbrev size (c : Access) : Site :=
  ⟨c.b.entry,c.b.k,3,body_3.locals,11,9,34,fun x _ => c.reading x,
    fun _ => c.tags .none c.w.loan⟩

abbrev pair (c : Access) (s : StateTb) :=
  c.b.k.atPc s 3 13 3 (c.slots unset (live c.w.page)
    [unset,word c.x,word (c.x+8),dead,dead]) (c.tags .none c.w.loan)

abbrev ready (c : Access) (s : StateTb) :=
  c.b.k.atPc s 3 13 6 (c.slots unset (live c.w.page)
    [live (halfOpen c.x (c.x+8)),dead,dead,dead,dead]) (c.tags .none c.w.loan)

abbrev result (c : Access) (s : StateTb) (v : Val) (t : TbTagVal) :=
  c.b.k.atPc s 3 14 0 (c.slots (live v) unset [unset,dead,dead,dead,dead]) (c.tags t .none)

abbrev begin (c : Access) (s : StateTb) := (Load.child c.x).windowAt c.b s c.w
abbrev part (c : Access) (raw : Bytes) := (raw.drop c.x).take 8

variable {s : StateTb} {raw : Bytes}

theorem prepare (c : Access) (s : StateTb) (fit : Fits c.x) :
    Steps c.b.prog (c.begin s) (c.size.startSize s) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  exact Steps.one rfl

theorem range (c : Access) (s : StateTb) (fit : Fits c.x) (bound : Fits (c.x+8)) :
    Steps c.b.prog (c.size.after s 8) (c.ready s) := by
  have add := fit.add (fit_count (by decide : 8 ≤ 65535)) bound
  have steps : Steps c.b.prog (c.size.after s 8) (c.pair s) := by
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
      (binary (.inr rfl) rfl rfl add) bound.pair rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl bound.valid rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl
  refine Steps.thenDo steps ?_
  unfold ready halfOpen
  rw [show UInt64.ofNat c.x = UInt64.ofNat (BitVec.ofNat 128 c.x).toNat from congrArg _ fit.bits.symm,
    show UInt64.ofNat (c.x+8) = UInt64.ofNat (BitVec.ofNat 128 (c.x+8)).toNat
      from congrArg _ bound.bits.symm]
  exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

theorem run (c : Access) (view : View s c.w.page c.w.loan raw)
    (limit : LimitedAt s.mem c.w.ptr) (below : Below s.nextFrameId s.tbState.frames)
    (bound : c.x+8 ≤ raw.length) :
    ∃ u v t, Steps c.b.prog (c.begin s) (c.result u v t) ∧
      Stable s u ∧ View u v t (c.part raw) := by
  have endFit : Fits (c.x+8) := Nat.lt_of_le_of_lt bound view.size
  have fit : Fits c.x := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) endFit
  let ⟨u,call,pres⟩ := c.size.size below rfl (fun _ => rfl) rfl rfl rfl (fun _ => rfl)
  have keep := pres.trans (show Stable u (c.ready u) from overlay _ _)
  have fresh : Below (c.ready u).nextFrameId (c.ready u).tbState.frames := by
    rw [keep.frames]
    exact fun f hf => Nat.lt_of_lt_of_le (below f hf) keep.next
  let ⟨w,v,t,exec,stable,page⟩ := index_at (view.keep keep.toPreserve) fresh
    (by rw [keep.mem]; exact limit) (Nat.le_add_right c.x 8) bound 26
  rw [Nat.add_sub_cancel_left] at page
  refine ⟨w,v,t,Steps.thenDo (c.prepare s fit)
    (Steps.thenDo call (Steps.thenDo (c.range u fit endFit) (Steps.one ?_))),keep.trans stable,page⟩
  exact eval_core (s'' := w) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exec (write_at page.check rfl rfl rfl rfl)

end Access
end Child
end Branch
