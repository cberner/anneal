-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadCall

@[expose] public section

namespace Anneal.MirWp.ReadState
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

variable {s u : StateTb} {ty : MirTy} {v : Val} {tv : TbTagVal}

theorem Shared.share (h : Shared s ty v tv) :
    ∃ u t, tbReborrowVal s none .default_ false (.ref .shared ty) v tv { isFreeze := true } none [] [] =
      .ok (u,t) ∧ Stable s u ∧ Shared u ty v t := by
  cases h with
  | @ptr p _ n size range =>
    let ⟨u, t, step, keep, live⟩ := range.share false
    refine ⟨u, t, ?_, keep, .ptr size live⟩
    change (match tbPointeeSize ty none none with
      | none => Except.error FaultKind.unsupported
      | some sz => tbReborrowOnePtr s none .default_ false .shared false p tv { isFreeze := true } sz) = _
    rw [size]
    exact step
  | @slice p _ n len size range =>
    let ⟨u, t, step, keep, live⟩ := range.share false
    refine ⟨u, t, ?_, keep, .slice size live⟩
    change (match tbPointeeSize ty (some len.toNat) none with
      | none => Except.error FaultKind.unsupported
      | some sz => tbReborrowOnePtr s none .default_ false .shared false p tv { isFreeze := true } sz) = _
    rw [size]
    exact step

structure Ref (s : StateTb) (ty : MirTy) (v : Val) (tv : TbTagVal) : Prop where
  live : Shared s ty v tv
  valid : refValidInMemTb s.mem .shared ty v { isFreeze := true } none [] = .ok ()
  check : checkValV2 v (.ref .shared ty) = true

theorem Ref.keep (h : Ref s ty v tv) (pres : Preserve s u) : Ref u ty v tv :=
  ⟨h.live.keep pres, by rw [pres.mem, h.valid], h.check⟩

theorem Ref.deref (h : Ref s ty v tv) {src dst : Nat} {tys : List MirTy}
    {ls : List LocalSlot} {ts : List TbTagVal}
    (source : Trusted.MirSemantics.getElem? tys src = some (.ref .shared ty))
    (slot : Trusted.MirSemantics.getElem? ls src = some (.immediate (some v)))
    (tag : Trusted.MirSemantics.getElem? ts src = some tv)
    (same : MirTy.beq (.ref .shared ty) (.ref .shared ty) = true) :
    ∃ u t, evalRvalueTb { localFacts := [] } (some dst) tys ls ts s (.ref .shared ty)
      (.ref .shared ⟨src, [.deref]⟩) [] = .ok (v, t, ls, ts, u) ∧ Stable s u ∧ Ref u ty v t := by
  let ⟨u, t, step, pres, child⟩ := h.live.share
  refine ⟨u, t, ?_, pres, child, by rw [pres.mem, h.valid], h.check⟩
  change evalRefRvalueTb { localFacts := [] } dst tys ls ts s (.ref .shared ty) .shared ⟨src, [.deref]⟩ [] = _
  dsimp only [evalRefRvalueTb]
  rw [source, slot]
  dsimp only
  rw [tag]
  change (if !MirTy.beq (.ref .shared ty) (.ref .shared ty) then Except.error FaultKind.unsupported
    else match refValidInMemTb s.mem .shared ty v { isFreeze := true } none [] with
    | .error k => .error k
    | .ok () => match tbReborrowVal s none .default_ false (.ref .shared ty) v tv { isFreeze := true } none [] [] with
      | .error k => .error k
      | .ok (st,t') => .ok (v,t',ls,ts,st)) = _
  rw [same, h.valid, step]
  rfl

end Anneal.MirWp.ReadState
