-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorEnter

namespace Separator.Entry

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {e : Entry} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

variable {v : Val} {t : TbTagVal} {raw : List UInt8}

theorem checked (h : View s v t raw) :
    entryRefsValidTb {} s.mem 0 [ByteMir.ty_2] [cow v] [] = true ∧
    spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 0 [ByteMir.ty_2] [cow v] []) = true ∧
    tbReturnOwnedTreeOk [] s.mem ByteMir.ty_2 (cow v) = true := by
  refine ⟨?_, ?_, ?_⟩
  · have ok : refsValidInMemTb s.mem ByteMir.ty_2 (cow v) (lookupLocalFacts 0 [])
        (lookupPointeeSize 0 []) [] [] = .ok () := Cow.valid h
    dsimp only [entryRefsValidTb, tbRefsValidList]
    rw [ok]
    let ⟨⟨id, off, w⟩, n, eq, _⟩ := h.data
    subst v
    cases id <;> rfl
  all_goals
    let ⟨⟨id, off, w⟩, n, eq, _⟩ := h.data
    subst v
    cases id <;> rfl

noncomputable def resume (e : Entry) (s : StateTb) (id : Nat) (slots : List LocalSlot)
    (v : Val) (t : TbTagVal) : StepResult StateTb (TerminalOut × StateTb) :=
  match tbExitFrameAndClean s id slots with
  | .error k => .fault k
  | .ok z =>
    if !entryRefsValidTb {} z.mem 0 [ByteMir.ty_2] [cow v] [] ||
        !spansPairwiseDisjoint (tbEntryValueSpans {} z.mem 0 [ByteMir.ty_2] [cow v] []) ||
        !tbReturnOwnedTreeOk [] z.mem ByteMir.ty_2 (cow v) then .fault .undefined
    else match tbReborrowVal z none .default_ false ByteMir.ty_2 (cow v) (wrapped t)
        {} none [] [] with
      | .error k => .fault k
      | .ok (w, r) => match writePlaceTb ByteMir.body_0.locals
          (e.parameters unset unset unset) (e.tags 3 []) w (localPlace 17) ByteMir.ty_2
          (cow v) r with
        | .error k => .fault k
        | .ok (ls, ts, out) => .step (Caller.root.atPc out 0 12 0 ls ts)

theorem leave (e : Entry) (x y : TbTagVal)
    (top : Top u s.nextFrameId s.tbState.frames)
    (before : Advance s u) (view : View u v t raw) :
    ∃ z q, Steps prog ((e.method (e.next s) x y).done u v t) (e.after z v q) ∧
      Progress s z ∧ View z v q raw := by
  let m := e.method (e.next s) x y
  let st := m.done u v t
  have frame : Stable u st := overlay _ _
  have exit : evalStepTbWithState prog {} 0 st =
      e.resume st s.nextFrameId (m.slots v) v t := rfl
  let ⟨w, done, keep, frames⟩ := clean (frame.top top)
    (slots := m.slots v) (fun _ => rfl)
  have h := view.keep (frame.toPreserve.trans keep)
  let ⟨ok, disjoint, owned⟩ := checked h
  let ⟨z, q, share, after, result⟩ := Cow.share h
  have pres := (frame.toPreserve.trans keep).trans after.toPreserve
  have wr : writePlaceTb ByteMir.body_0.locals (e.parameters unset unset unset)
      (e.tags 3 []) z (localPlace 17) ByteMir.ty_2 (cow v) (wrapped q) =
        .ok (e.parameters (live (cow v)) unset unset, e.tags 17 [wrapped q], z) :=
    write_at (Cow.check view) rfl rfl rfl rfl
  refine ⟨z, q, Steps.one ?_, ⟨before.trans (.preserve pres), after.frames.trans frames⟩,
    result⟩
  change evalStepTbWith prog {} 0 st = _
  unfold evalStepTbWith
  rw [exit]
  unfold resume
  rw [done]
  dsimp only
  rw [ok, disjoint, owned, share]
  dsimp only
  rw [wr]
  rfl

noncomputable abbrev answer (e : Entry) (xs ys : List UInt8) :=
  (e.method Caller.root e.t e.r).answer xs ys

theorem separate (h : e.Ready s xs ys) :
    ∃ z t raw, Steps prog (first s e.a e.b e.t e.r) (e.after z (e.answer xs ys) t) ∧
      Progress s z ∧ View z (e.answer xs ys) t raw := by
  let ⟨u, width, keep⟩ := route h
  let ⟨w, a, b, args, prior, left, right⟩ := params (h.grow keep)
  have before := keep.trans (.stable prior)
  let ⟨z, x, y, call, pushed, top, ready⟩ := enter (h.grow before) left right
  let ⟨v, t, raw, run, stayed, view⟩ := Method.run ready
  let ⟨out, r, ret, after, result⟩ := e.leave x y (stayed.top top)
    ((Advance.preserve pushed).trans stayed.toAdvance) view
  exact ⟨out, r, raw, ((width.thenDo args).thenDo call).thenDo (run.thenDo ret),
    before.trans after, result⟩

end Separator.Entry
