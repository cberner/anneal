-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorCallback

namespace Separator

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

open Anneal.Redb.KeyOrder (common)
open Anneal.Redb.KeyOrder.Prefix (Calls Invariant equalByte)
open Anneal.MirSymExec.V2.ProgramExec (Fresh)

namespace Cursor

-- Count is the number of equal pairs already compared. At the top of
-- each iteration, no temporary allocation from an earlier pair is live.
structure Source (c : Cursor) (base : StateTb) (xs ys : List UInt8) : Prop where
  left : c.a.At base c.lt xs
  right : c.b.At base c.rt ys
  safe : Safe base
  below : Below base.nextFrameId base.tbState.frames

structure Ready (base : StateTb) (xs ys : List UInt8) (s : StateTb)
    (i : Nat) (left right : List UInt8) : Prop where
  progress : Progress base s
  lhs : xs.drop i = left
  rhs : ys.drop i = right

-- The caller owns the pair until control returns from the closure. The
-- callback has a protected shared loan for the duration of its frame.
inductive Active (c : Cursor) (base : StateTb) (xs ys : List UInt8) :
    StateTb → Nat → MemPlace → UInt8 → UInt8 → List UInt8 → List UInt8 → Prop where
  | called {s t u : StateTb} {i : Nat} {x y : UInt8} {left right : List UInt8}
      {v : Local} {tag : TbTagVal}
      (ready : Ready base xs ys s i (x :: left) (y :: right))
      (saved : Saved s t v.layout v.raw)
      (older : t.tbState.frames = s.tbState.frames)
      (push : Preserve t u)
      (top : Top u t.nextFrameId t.tbState.frames)
      (input : (c.call t.nextFrameId i s.mem.nextAllocId tag).Input u x y) :
      Active c base xs ys ((c.call t.nextFrameId i s.mem.nextAllocId tag).start u)
        i ⟨s.mem.nextAllocId, 0⟩ x y left right

abbrev invariant (c : Cursor) (base : StateTb) (xs ys : List UInt8) : Invariant :=
  ⟨Ready base xs ys, Active c base xs ys, Progress base⟩

variable {c : Cursor} {base s : StateTb} {xs ys left right : List UInt8}
  {i : Nat} {x y : UInt8}

theorem Source.next (h : c.Source base xs ys)
    (ready : Ready base xs ys s i (x :: left) (y :: right)) :
    ∃ t arg tag slot start,
      prefixPairTb s c.site.pair c.site.l c.site.r c.site.lt c.site.rt i =
        .ok (t, arg, tag, slot) ∧
      c.site.enter t i arg tag slot = .step start ∧
      Active c base xs ys start i slot x y left right := by
  let ⟨z, a, first, before, l⟩ := (h.left.grow ready.progress.grow).item ready.lhs
  let ⟨w, b, second, after, r⟩ :=
    ((h.right.grow ready.progress.grow).keep before.toPreserve).item ready.rhs
  have prior := ready.progress.trans (.stable (before.trans after))
  have fresh := (prior.safe h.safe).fresh
  let v := Local.pair a b
  let id := w.mem.nextAllocId
  let slot : MemPlace := ⟨id, 0⟩
  let ⟨t, tag, placed, keep, ref⟩ := v.promote (dst := 0) (src := 0)
    (tys := [v.ty]) (ls := [live v.val]) (ts := [v.tags])
    (ls' := [.indirect slot]) (ts' := [.none]) fresh rfl rfl rfl rfl rfl
  have packed := (v.save fresh).keep keep.toPreserve
  have frames : t.tbState.frames = w.tbState.frames := keep.frames
  have below : Below t.nextFrameId t.tbState.frames := by
    rw [frames]
    exact fun f hf => Nat.lt_of_lt_of_le (prior.below h.below f hf) packed.next
  have stored := (v.placed fresh).grow (.ofPreserve keep.toPreserve)
  have lt := (l.grow (.ofPreserve after.toPreserve)).grow packed.grow
  have rt := r.grow packed.grow
  let ⟨u, q, step, push, top, loan⟩ := c.enter i below stored lt rt ref
  let g := Grows.ofPreserve push
  refine ⟨t, Local.pointer id, tag, slot, _, ?_, step,
    .called (v := v) (s := w) (tag := q) ⟨prior, ready.lhs, ready.rhs⟩
      packed frames push top ⟨loan, a, b, stored.grow g, lt.grow g, rt.grow g⟩⟩
  change prefixPairTb s ByteMir.ty_7 c.a.ptr c.b.ptr c.lt c.rt i = _
  unfold prefixPairTb
  dsimp only [ByteMir.ty_7]
  rw [first]
  dsimp only
  rw [second]
  dsimp only
  erw [placed]
  rfl

private theorem advance {xs tail : List UInt8} (eq : xs.drop i = x :: tail) :
    xs.drop (i + 1) = tail := by
  rw [← List.drop_drop, eq]
  rfl

theorem Source.calls (h : c.Source base xs ys) : Calls c.site (c.invariant base xs ys) := by
  refine ⟨fun ready => ready.progress, fun ready => h.next ready, ?_⟩
  intro start i slot x y left right active
  cases active with
  | @called s t u i x y left right v tag ready saved older push top input =>
    have safe := ready.progress.safe h.safe
    have fresh : Fresh u.mem := by rw [push.mem]; exact saved.available
    have clear : ∀ id, u.mem.nextAllocId ≤ id →
        miriProtectedTagsOnAlloc id u.tbState.frames = [] := by
      intro id hi
      rw [clear_frame top fresh id hi, older]
      rw [push.mem, saved.mem] at hi
      exact safe.clear _ (Nat.le_trans (Nat.le_succ _) hi)
    let ⟨z, steps, body, frames⟩ := Invocation.run input top.below fresh clear
    have returned : Progress u z := ⟨body.advance, frames⟩
    let ⟨w, done, preserve, previous⟩ :=
      c.leave i s.mem.nextAllocId tag t (equalByte x y) (returned.top top)
    have scope := ((Scope.keep push).trans body).trans (.keep preserve)
    let ⟨last, free, final, same⟩ := saved.pop scope
      (by rw [previous, older]; exact safe.clear _ (Nat.le_refl _))
    have progress := ready.progress.trans
      ⟨final.advance, same.trans (previous.trans older)⟩
    exact ⟨_, w, last, steps, done, free, progress, fun _ =>
      ⟨progress, advance ready.lhs, advance ready.rhs⟩⟩

end Cursor

end Separator
