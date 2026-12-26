-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorSlice

namespace Separator

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

abbrev cow (v : Val) := Val.adtVal 0 (.tuple [v])
abbrev wrapped (t : TbTagVal) := TbTagVal.some (.seq [t])

namespace Cow

variable {s : StateTb} {v : Val} {t : TbTagVal} {xs : List UInt8}

theorem check (h : View s v t xs) : checkValV2 (cow v) ByteMir.ty_2 = true := by
  change (checkValV2 v slice && true) = true
  rw [h.check]
  rfl

theorem valid (h : View s v t xs) :
    refsValidInMemTb s.mem ByteMir.ty_2 (cow v) {} none [] [] = .ok () := by
  let ⟨p, n, eq, _⟩ := h.data
  subst v
  change (match refValidInMemTb s.mem .shared bytes (.slicePtr p n) {} none [] with
    | Except.error k => Except.error k
    | Except.ok () => .ok ()) = _
  rw [h.ref.valid]

theorem share (h : View s v t xs) :
    ∃ u q, tbReborrowVal s none .default_ false ByteMir.ty_2 (cow v) (wrapped t)
      {} none [] [] = .ok (u, wrapped q) ∧ Stable s u ∧ View u v q xs := by
  let ⟨u, q, loan, keep, fresh⟩ := h.live.share
  refine ⟨u, q, ?_, keep, h.retag keep.mem fresh⟩
  change (match (match (match tbReborrowVal s none .default_ false slice v t {} none [] [] with
    | .error k => Except.error k
    | .ok (z, child) => .ok (z, [child])) with
    | .error k => Except.error k
    | .ok (z, children) => .ok (z, TbTagVal.seq children)) with
    | .error k => Except.error k
    | .ok (z, fields) => .ok (z, TbTagVal.some fields)) = _
  rw [loan]

variable {ls ls' : List LocalSlot} {ts ts' : List TbTagVal}

-- Constructing Cow::Borrowed and moving it to the wrapper's return
-- place each check the nested reference and give it a fresh shared tag.
theorem pack {src : Nat} (h : View s v t xs)
    (eval : evalArgOperandsTb ByteMir.body_3.locals ls ts s [.move (localPlace src)] =
      .ok ([(slice, v)], [t], ls', ts', s)) :
    ∃ u q, evalRvalueTb {} (some 0) ByteMir.body_3.locals ls ts s ByteMir.ty_2
      (.aggregateAdtEnum ByteMir.ty_2 0 [.move (localPlace src)]) [] =
        .ok (cow v, wrapped q, ls', ts', u) ∧ Stable s u ∧ View u v q xs := by
  let ⟨u, q, loan, keep, fresh⟩ := share h
  have ok : tbValidateAndRetagAggregate s ByteMir.ty_2 (.adtVal 0 (.tuple [v])) (.some (.seq [t]))
      (lookupLocalFacts 0 []) (lookupPointeeSize 0 []) [] [] = .ok (wrapped q, u) := by
    change tbValidateAndRetagAggregate s ByteMir.ty_2 (cow v) (wrapped t) {} none [] [] = _
    unfold tbValidateAndRetagAggregate
    rw [valid h, loan]
    rfl
  refine ⟨u, q, ?_, keep, fresh⟩
  dsimp only [evalRvalueTb]
  rw [eval]
  dsimp only [argValues]
  rw [ok]
  change (if !true || !(checkValV2 v slice && true) then Except.error FaultKind.unsupported
    else Except.ok (cow v, wrapped q, ls', ts', u)) = _
  rw [h.check]
  rfl

theorem forward (h : View s v t xs)
    (eval : evalOperandToSlotTb ByteMir.body_0.locals ls ts s (.move (localPlace 17)) =
      .ok (ByteMir.ty_2, some (cow v), wrapped t, ls', ts', s)) :
    ∃ u q, evalRvalueTb {} (some 0) ByteMir.body_0.locals ls ts s ByteMir.ty_2
      (.useRetag (.move (localPlace 17))) [] = .ok (cow v, wrapped q, ls', ts', u) ∧
      Stable s u ∧ View u v q xs := by
  let ⟨u, q, loan, keep, fresh⟩ := share h
  have ok : refsValidInMemTb s.mem ByteMir.ty_2 (cow v) (lookupLocalFacts 0 [])
      (lookupPointeeSize 0 []) [] [] = .ok () := valid h
  refine ⟨u, q, ?_, keep, fresh⟩
  dsimp only [evalRvalueTb]
  rw [eval]
  dsimp only
  rw [ok]
  dsimp only
  erw [loan]
  rfl

end Cow

end Separator
