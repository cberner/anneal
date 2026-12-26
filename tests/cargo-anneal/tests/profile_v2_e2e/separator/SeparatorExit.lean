-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorForward

namespace Separator.Entry

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {e : Entry} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

variable {v : Val} {t : TbTagVal} {raw : List UInt8} {cm : CallerMemory}

def Stays (cm : CallerMemory) (v : Val) : Prop :=
  refsStayInCallerMem cm ByteMir.ty_2 (cow v) = true ∧
    ∀ m, hasEscapingRodataPtr cm m ByteMir.ty_2 (cow v) = false

theorem resident {a : Key} (input : Input cm a.ptr a.len xs) (n : UInt64) :
    Stays cm (.slicePtr a.ptr n) := by
  rcases a with ⟨⟨id, off, w⟩, len⟩
  cases id with
  | none => exact ⟨rfl, fun _ => rfl⟩
  | some id =>
    cases Caller.resident_byte input.plain with
    | inl h => cases h.1
    | inr backed =>
      let ⟨other, a, eq, found, _⟩ := backed
      change some id = some other at eq
      cases eq
      have here : findAllocation id cm.allocations = some a := found
      refine ⟨?_, ?_⟩
      · change (Option.isSome (findAllocation id cm.allocations) && true) = true
        rw [here]
        rfl
      · intro m
        change anyRodataAllocId cm m [id] = false
        rw [anyRodataAllocId, isRodataAllocId, here]
        rfl

theorem stays (e : Entry) (x : Input cm e.a.ptr e.a.len xs) (y : Input cm e.b.ptr e.b.len ys) :
    Stays cm (e.answer xs ys) := by
  let n := Anneal.Redb.KeyOrder.common xs ys + 1
  change Stays cm (if n < e.a.len.toNat ∧ n < e.b.len.toNat then
    .slicePtr e.b.ptr (UInt64.ofNat n) else e.a.val)
  by_cases cut : n < e.a.len.toNat ∧ n < e.b.len.toNat
  · rw [ite_eq_left cut]
    exact resident (a := e.b) y _
  · rw [ite_eq_right cut]
    exact resident (a := e.a) x _

noncomputable def returning (e : Entry) (s : StateTb) (v : Val) (t : TbTagVal) :
    StepResult StateTb (TerminalOut × StateTb) :=
  match tbExitFrameAndClean s 1 (e.finalSlots v dead) with
  | .error k => .fault k
  | .ok u =>
    if hasEscapingRodataPtr u.callerMem u.mem ByteMir.ty_2 (cow v) then .fault .unsupported
    else if !refsStayInCallerMem u.callerMem ByteMir.ty_2 (cow v) ||
        !entryRefsValidTb {} u.mem 0 [ByteMir.ty_2] [cow v] [] ||
        !spansPairwiseDisjoint (tbEntryValueSpans {} u.mem 0 [ByteMir.ty_2] [cow v] []) ||
        !tbReturnOwnedTreeOk [] u.mem ByteMir.ty_2 (cow v) then .fault .undefined
    else match tbReborrowVal u none .default_ false ByteMir.ty_2 (cow v) (wrapped t)
        {} none [] [] with
      | .error k => .fault k
      | .ok (z, _) => .done (.returned ⟨cow v, extractReturnMemoryV2 u.callerMem u.mem
          (e.finalSlots v dead)⟩, {z with frames := []})

theorem exit (e : Entry) (view : View s v t raw) (safe : Safe s) (top : Top s 1 [])
    (caller : s.callerMem = cm) (source : Stays cm v) :
    evalStepTbWith prog {} 0 (e.finalState s v t) = .done (.returned ⟨cow v, cm⟩) := by
  let q := e.finalState s v t
  have frame : Stable s q := overlay _ _
  have ret : evalStepTbWithState prog {} 0 q = e.returning q v t := rfl
  let ⟨u, done, keep, _⟩ := clean (frame.top top) (slots := e.finalSlots v dead) (fun _ => rfl)
  have saved := frame.toPreserve.trans keep
  have h := view.keep saved
  let ⟨ok, disjoint, owned⟩ := checked h
  let ⟨z, r, share, _⟩ := Cow.share h
  have rest : extractReturnMemoryV2 u.callerMem u.mem (e.finalSlots v dead) = cm := by
    rw [saved.mem, saved.caller, safe.restored.extract, caller]
  have eq := saved.caller.trans caller
  change evalStepTbWith prog {} 0 q = _
  unfold evalStepTbWith
  rw [ret]
  unfold returning
  rw [done]
  dsimp only
  rw [rest, eq, source.2, source.1, ok, disjoint, owned, share]
  rfl

theorem execute {a b : Key} (valid : validCallerMemory cm = true)
    (x : Input cm a.ptr a.len xs) (y : Input cm b.ptr b.len ys) :
    ValidEntryArgsTb ByteMir.body_0 (query cm a b) ∧
    Exact prog {} (query cm a b)
      (select a.ptr a.len b.ptr b.len (Anneal.Redb.KeyOrder.common xs ys)) := by
  let ⟨args, s, t, r, start, lhs, rhs, top, safe, caller⟩ := launch (a := a) (b := b) valid x y
  let e : Entry := ⟨a, b, t, r⟩
  have h : e.Ready s xs ys := ⟨lhs, rhs, safe, top.below⟩
  let ⟨u, p, raw, steps, before, view⟩ := separate h
  let ⟨z, q, move, after, out⟩ := e.forward view
  have keep := before.trans (.stable after)
  have last := e.exit out (keep.safe safe) (keep.top top)
    (keep.caller.trans caller) (e.stays x y)
  let ⟨_, run⟩ := Steps.follow (steps.thenDo move) ⟨1, .done last⟩
  exact ⟨args, SharedBorrow.Run.exact_result start run⟩

end Separator.Entry

namespace Separator
open Trusted.MirSemantics

theorem law : Law ByteMir.program ByteMir.tbProgramMeta := by
  refine ⟨rfl, rfl, ?_, rfl, ByteMir.body_0, ByteMir.body_3, rfl, rfl, rfl, rfl, ?_⟩
  · decide
  intro cm l n r m xs ys ok x y
  dsimp only
  intro lt
  let ⟨valid, exactRun⟩ := Entry.execute (a := ⟨l, n⟩) (b := ⟨r, m⟩) ok x y
  let ⟨same, contents⟩ := reads x y
  refine ⟨valid, ?_, contents, routes lt⟩
  rw [same]
  exact exactRun

end Separator
