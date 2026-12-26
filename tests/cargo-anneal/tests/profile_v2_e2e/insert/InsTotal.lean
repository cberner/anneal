-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsOwner
public import RetLargeTotal
public import RetLargeMeasure
public import RetValueEnd

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Removals (UnitEntry)
open Removals.Large (Receiver)

variable {s : StateTb} {id n : Nat} {tv : TbTagVal} {fmt : Layout}
  {raw : Bytes} {xs : List Entry}

local instance : UnitEntry := ⟨2⟩

/-- Both calls in the inserter run total_length and its actual value_end
and key_end callees. The return is the occupied length of the decoded
leaf, independently of slack bytes at the end of its backing allocation. -/
theorem Owner.total (h : Owner s id fmt raw xs.length)
    (decoded : decodePage fmt raw = some (.leaf xs)) (fits : LeafFits fmt raw xs)
    (small : Fits raw.length) (below : Below s.nextFrameId s.tbState.frames)
    (child : Shared s leaf (addr id) tv)
    {b i dst target : Nat} {ls ls' : List LocalSlot} {ts : List TbTagVal}
    (call : evalStepTbWith prog {} 0 s = continuing (enterCalleeTb {} prog
      (outer.frame 2 b i ls ts) outer.rest s 4 body_4 [(accessor,addr id)] [tv]
      (localPlace dst) (some target)))
    (dest : ∀ u, resolvePlaceDestTb body_2.locals ls ts u (localPlace dst) uint =
      .ok (imm dst,u))
    (prev : Borrowed.get ls dst = some unset)
    (wr : Borrowed.set ls dst (Borrowed.word (Space.occupied fmt xs)) = some ls')
    (tags : Borrowed.set ts dst .none = some ts)
    (ret : ∀ z y, let k := nextLink s (outer.frame 2 b i ls ts) outer.rest dst target
      let r : Receiver := ⟨k,addr id,y⟩
      let current := r.finished z (Space.occupied fmt xs)
      evalStepTbWithState prog {} 0 current = retDirect current s.nextFrameId
        (r.finalSlots (Space.occupied fmt xs)) outer 2 target dst body_2.locals ls ts uint
        (usize (Space.occupied fmt xs)) .none) :
    ∃ w, Steps prog s (outer.atPc w 2 target 0 ls' ts) ∧ Stable s w := by
  let ⟨base,start,measure⟩ := Removals.Large.measured decoded fits
  have pos : 0 < xs.length := by
    cases xs with
    | nil => exact False.elim (fits.1 rfl)
    | cons _ _ => exact Nat.zero_lt_succ _
  let k := nextLink s (outer.frame 2 b i ls ts) outer.rest dst target
  have args : Params s [accessor] [addr id] [tv] := .shared child .nil
  let ⟨u,_,push,pres,top,ready⟩ := direct (s := s) (p := prog) (id := 4) (body := body_4)
    h.page.header.call below args rfl rfl rfl call
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ y _ _ _ inner more =>
    cases more
    let r : Receiver := ⟨k,addr id,y⟩
    have input := h.page.keep pres
    let ⟨z,body,same⟩ := Receiver.total (r := r)
      ((Removals.ValueEnd.readers fits small).value base start) input top.below
      (input.header.ref inner) pos small measure fits.2.2.2
    let cur := r.finished z (Space.occupied fmt xs)
    have eq : Stable z cur := overlay _ _
    have bound : Fits (Space.occupied fmt xs) := Nat.lt_of_le_of_lt fits.2.2.2 small
    let ⟨last,done,keep⟩ := pop (p := prog) (slots := r.finalSlots (Space.occupied fmt xs))
      (tys := body_2.locals) (ls := ls) (ts := ts) (dst := dst)
      ((pres.trans same.toPreserve).trans eq.toPreserve) (eq.top (same.top top))
      (fun _ => rfl) bound.valid dest prev wr tags (ret z y)
    exact ⟨last,push.thenDo (body.thenDo done),keep⟩

end Insert.Inspect
