-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorWidth

namespace Separator.Entry

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {e : Entry} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

abbrev parameters (e : Entry) (out a b : LocalSlot) :=
  e.head ++ [dead, dead, dead, dead, unset, dead, out, a, b] ++ List.replicate 10 dead ++ unused

abbrev step (e : Entry) (s : StateTb) (i : Nat) (out a b : LocalSlot) (l r : TbTagVal) :=
  Caller.root.atPc s 0 11 i (e.parameters out a b) (e.tags 18 [l, r])

abbrev calling (e : Entry) (s : StateTb) (l r : TbTagVal) :=
  e.step s 10 unset (live e.a.val) (live e.b.val) l r

abbrev saved (e : Entry) :=
  Caller.root.frame 0 11 10 (e.parameters unset unset unset) (e.tags 3 [])

abbrev next (e : Entry) (s : StateTb) := nextLink s e.saved [] 17 12

abbrev after (e : Entry) (s : StateTb) (v : Val) (t : TbTagVal) :=
  Caller.root.atPc s 0 12 0 (e.parameters (live (cow v)) unset unset) (e.tags 17 [wrapped t])

theorem params (h : e.Ready s xs ys) :
    ∃ z a b, Steps prog (e.released s) (e.calling z a b) ∧ Stable s z ∧
      e.a.At z a xs ∧ e.b.At z b ys := by
  let boot (i : Nat) (ls : List LocalSlot) := Caller.root.atPc s 0 11 i (e.slots ls) (e.tags 3 [])
  have setup : Steps prog (e.released s) (e.step s 7 unset unset dead .none .none) := by
    refine Steps.move (t := boot 2 [unit, unset]) rfl ?_
    refine Steps.move (t := boot 3 [unit, unset]) rfl ?_
    refine Steps.move (t := boot 4 [unit]) rfl ?_
    refine Steps.move (t := boot 5 []) rfl ?_
    refine Steps.move (t := e.step s 6 unset dead dead .none .none) rfl ?_
    exact Steps.one rfl
  let mid (u : StateTb) (t : TbTagVal) (i : Nat) (x : LocalSlot) :=
    e.step u i unset (live e.a.val) x t .none
  have left : ∃ u t, Steps prog (e.step s 7 unset unset dead .none .none)
      (mid u t 8 dead) ∧ Stable s u ∧ Ref u bytes e.a.val t :=
    Borrowed.borrow (src := 1) (dst := 18) (ts' := fun t => e.tags 18 [t, .none])
      h.left.view.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, t, one, before, a⟩ := left
  have right : ∃ z r, Steps prog (mid u t 9 unset)
      (e.calling z t r) ∧ Stable u z ∧ Ref z bytes e.b.val r :=
    Borrowed.borrow (src := 2) (dst := 19) (ts' := fun r => e.tags 18 [t, r])
      (h.keep before).right.view.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ => rfl) rfl
  let ⟨z, r, two, after, b⟩ := right
  have keep := before.trans after
  exact ⟨z, t, r, (setup.thenDo one).thenDo (Steps.move rfl two), keep,
    h.left.retag keep.toPreserve (a.live.keep after.toPreserve),
    h.right.retag keep.toPreserve b.live⟩

theorem enter (h : e.Ready s xs ys) (a : e.a.At s l xs) (b : e.b.At s r ys) :
    ∃ z x y, Steps prog (e.calling s l r) ((e.method (e.next s) x y).start z) ∧
      Preserve s z ∧ Top z s.nextFrameId s.tbState.frames ∧
      (e.method (e.next s) x y).Ready z xs ys := by
  let q := e.calling s l r
  have frame : Stable s q := overlay _ _
  have valid : Valid q.mem (actual e.a e.b) types (Separator.args e.a e.b) :=
    Separator.valid a.plain b.plain a.view.check b.view.check
  have params : Params q types (Separator.args e.a e.b) [l, r] :=
    .shared (a.view.live.keep frame.toPreserve)
      (.shared (b.view.live.keep frame.toPreserve) .nil)
  let ⟨z, tags, push, keep, top, input⟩ := direct (p := prog) (body := ByteMir.body_3)
    (s := q) (caller := e.saved) (rest := []) (id := 3) (dst := 17) (target := 12)
    valid h.below params rfl rfl rfl rfl
  have pres := frame.toPreserve.trans keep
  cases input with
  | plain bad _ => cases bad
  | shared left more =>
    cases more with
    | plain bad _ => cases bad
    | shared right rest =>
      cases rest
      exact ⟨z, _, _, push, pres, top, a.retag pres left, b.retag pres right,
        h.safe.enter pres top, top.below⟩

end Separator.Entry
