-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsNewSlice
public import InsCount

@[expose] public section

namespace Insert.Make

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search

open Insert.Header

variable {s : StateTb} {a : Make} {t b : TbTagVal} {v : Val} {xs raw : Bytes}

abbrev readAt (a : Make) (s : StateTb) (v : Val) (t : TbTagVal) (block i : Nat)
    (word16 arr res input : LocalSlot) :=
  a.k.atPc s leafConstructorId block i
    (a.slots unset unset word16 arr res input (live v) dead dead dead dead dead dead)
    (a.tags .none .none t .none .none .none .none)

abbrev toWord (a : Make) (s : StateTb) (v : Val) (t : TbTagVal) (xs : Bytes) :=
  a.readAt s v t 10 0 (live (word16 xs)) unset dead dead

theorem decode (a : Make) (view : View s v b xs) (below : Below s.nextFrameId s.tbState.frames)
    (size : xs.length = 2) (t : TbTagVal) :
    ∃ u, Steps prog (a.toArray s v b t) (a.toWord u v t xs) ∧ Stable s u := by
  let st := a.toArray s v b t
  have eq : Stable s st := overlay _ _
  let ⟨u,result,stable⟩ := Search.ByteArray.from_slice format (view.keep eq.toPreserve) below size 31
  have call : Steps prog st (a.readAt u v t 8 0 unset unset (live (arrayResult xs)) unset) := by
    exact Steps.one (eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      result (write_at (Search.ByteArray.validResult format size) rfl rfl rfl rfl))
  let wait := a.readAt u v t 8 1 unset unset (live (arrayResult xs)) dead
  have unwrap : Steps prog (a.readAt u v t 8 0 unset unset (live (arrayResult xs)) unset)
      (a.readAt u v t 9 0 unset (live (arrayBytes xs)) unset dead) := by
    refine Steps.move (t := wait) rfl (Steps.one ?_)
    exact eval_core (s'' := wait) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (Search.ByteArray.unwrap format wait 30 size)
      (write_at (Search.ByteArray.valid size) rfl rfl rfl rfl)
  let invoke := a.readAt u v t 9 1 unset (live (arrayBytes xs)) dead dead
  have read : Steps prog (a.readAt u v t 9 0 unset (live (arrayBytes xs)) unset dead)
      (a.toWord u v t xs) := by
    refine Steps.move (t := invoke) rfl (Steps.one ?_)
    exact eval_core (s'' := invoke) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (Header.int_from_array invoke 29 size) (write_at (word16Valid size) rfl rfl rfl rfl)
  exact ⟨u,call.thenDo (unwrap.thenDo read),eq.trans stable⟩

abbrev lastBorrow (a : Make) (s : StateTb) (n : Nat) :=
  a.k.atPc s leafConstructorId 10 5
    (a.slots unset (word n) dead dead dead dead dead dead dead unset dead dead dead) a.clean

theorem readCount (page : View s a.page a.loan raw)
    (below : Below s.nextFrameId s.tbState.frames) (limit : LimitedAt s.mem a.p)
    (bound : 4 ≤ raw.length) :
    ∃ u, Steps prog (a.initial s) (a.lastBorrow u (wordValue (pairBytes raw))) ∧ Stable s u := by
  have size : (pairBytes raw).length = 2 := slice_size (a := 2) bound
  let ⟨w,v,b,t,first,keep,part⟩ := prepare page below limit bound
  let ⟨u,next,last⟩ := decode a part (limitBelow keep below) size t
  have fit : Fits (wordValue (pairBytes raw)) := Nat.lt_trans (word_bound size) (by decide)
  refine ⟨u,first.thenDo (next.thenDo ?_),keep.trans last⟩
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (Header.cast_word rfl size) fit.valid rfl rfl rfl rfl) ?_
  exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

end Insert.Make
