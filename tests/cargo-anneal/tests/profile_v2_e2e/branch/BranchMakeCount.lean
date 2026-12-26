-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchMakeSlice
public import InsCount

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument)

namespace Build

variable {a : Build} {s z : StateTb} {p : PtrVal} {len : UInt64} {raw xs : Bytes}
  {n : Nat} {v : Val} {t r : TbTagVal}

open Insert.Header

abbrev atBytes (a : Build) (s : StateTb) (v : Val) (t : TbTagVal) (x : Val) (y : TbTagVal)
    (bb i : Nat) (w arr res input : LocalSlot) :=
  a.k.atPc s 9 bb i
    (a.slots unset unset w arr res input (live x) dead (live v) dead dead dead dead dead)
    (a.tags .none .none y .none t .none .none)

theorem decode (a : Build) (v : Val) (t y : TbTagVal) {x : Val} {b : TbTagVal}
    (view : View s x b xs) (below : Below s.nextFrameId s.tbState.frames)
    (size : xs.length = 2) :
    ∃ u, Steps a.prog (a.toArray s v t x y b)
      (a.atBytes u v t x y 12 0 (live (word16 xs)) unset dead dead) ∧ Stable s u := by
  let st := a.toArray s v t x y b
  have eq : Stable s st := overlay _ _
  let ⟨u,result,stable⟩ := Search.ByteArray.from_slice format (view.keep eq.toPreserve) below size 32
  let atPc := a.atBytes u v t x y
  have call : Steps a.prog st (atPc 10 0 unset unset (live (arrayResult xs)) unset) := by
    exact Steps.one (eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      result (write_at (Search.ByteArray.validResult format size) rfl rfl rfl rfl))
  let wait := atPc 10 1 unset unset (live (arrayResult xs)) dead
  have unwrap : Steps a.prog (atPc 10 0 unset unset (live (arrayResult xs)) unset)
      (atPc 11 0 unset (live (arrayBytes xs)) unset dead) := by
    refine Steps.move (t := wait) rfl (Steps.one ?_)
    exact eval_core (s'' := wait) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (Search.ByteArray.unwrap format wait 31 size)
      (write_at (Search.ByteArray.valid size) rfl rfl rfl rfl)
  let next := atPc 11 1 unset (live (arrayBytes xs)) dead dead
  have read : Steps a.prog (atPc 11 0 unset (live (arrayBytes xs)) unset dead)
      (atPc 12 0 (live (word16 xs)) unset dead dead) := by
    refine Steps.move (t := next) rfl (Steps.one ?_)
    exact eval_core (s'' := next) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (Insert.Header.int_from_array next 30 size) (write_at (word16Valid size) rfl rfl rfl rfl)
  exact ⟨u,call.thenDo (unwrap.thenDo read),eq.trans stable⟩

abbrev lastBorrow (a : Build) (s : StateTb) (n : Nat) :=
  a.k.atPc s 9 12 6 (a.slots unset (word n) dead dead dead dead dead dead dead dead dead
    unset dead dead) a.clean

theorem readCount (page : PageData s a.id a.off p len raw)
    (shared : Shared s pageImplTy a.page a.loan)
    (clear : Clear a.k) (below : Below s.nextFrameId s.tbState.frames)
    (count : readWord raw 2 2 = some n) :
    ∃ u, Steps a.prog (a.initial s) (a.lastBorrow u n) ∧ Stable s u ∧ Fits n := by
  unfold readWord at count
  have bound : 4 ≤ raw.length := by
    cases Nat.lt_or_ge raw.length 4 with
    | inl small => rw [ite_eq_right (Nat.not_le_of_lt small)] at count; cases count
    | inr fits => exact fits
  rw [ite_eq_left bound] at count
  have word : wordValue (pairBytes raw) = n := Option.some.inj count
  rw [← word]
  have size : (pairBytes raw).length = 2 := slice_size (a := 2) bound
  let ⟨u,t,first,ku,view⟩ := getPage (a := a) page shared clear below
  let ⟨w,x,y,b,part,kw,bytes⟩ := a.getPair view (limitBelow ku below)
    (page.buffer.keep ku.toPreserve).limit bound
  let ⟨z,next,kz⟩ := a.decode (data p len) t y bytes (limitBelow (ku.trans kw) below) size
  have fit : Fits (wordValue (pairBytes raw)) := Nat.lt_trans (word_bound size) (by decide)
  refine ⟨z,first.thenDo (part.thenDo (next.thenDo ?_)),ku.trans (kw.trans kz),fit⟩
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (Insert.Header.cast_word rfl size) fit.valid rfl rfl rfl rfl) ?_
  exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

end Build

end Branch
