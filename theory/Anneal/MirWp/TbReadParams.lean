-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadPointer
public import Anneal.MirWp.TbReadRelease

@[expose] public section

namespace Anneal.MirWp.ReadState
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp.ReadTree

/-! Parameter retagging for any number of shared and scalar arguments. -/

inductive Params (s : StateTb) : List MirTy → List Val → List TbTagVal → Prop where
  | nil : Params s [] [] []
  | shared {ty v t tys vs ts} (h : Shared s ty v t) (rest : Params s tys vs ts) :
      Params s (.ref .shared ty :: tys) (v :: vs) (t :: ts)
  | plain {ty v tys vs ts} (h : tyHasRefV2 ty = false) (rest : Params s tys vs ts) :
      Params s (ty :: tys) (v :: vs) (.none :: ts)

variable {s u : StateTb} {tys : List MirTy} {vs : List Val} {ts : List TbTagVal}
  {id : Nat} {tail : List MiriFrameProtectors}

theorem Params.keep (h : Params s tys vs ts) (pres : Preserve s u) : Params u tys vs ts := by
  induction h with
  | nil => exact .nil
  | shared x _ ih => exact .shared (x.keep pres) ih
  | plain x _ ih => exact .plain x ih

private theorem retag_cons {v : StateTb} {ty : MirTy} {x : Val} {t t' : TbTagVal}
    {i : Nat} {ts' : List TbTagVal}
    (head : tbReborrowVal s (some id) .fnEntry true ty x t { isFreeze := true } none [] [] = .ok (u,t'))
    (rest : tbRetagParamsLoop { localFacts := [] } u (some id) (i + 1) tys vs ts [] = .ok (v,ts')) :
    tbRetagParamsLoop { localFacts := [] } s (some id) i (ty :: tys) (x :: vs) (t :: ts) [] =
      .ok (v, t' :: ts') := by
  rw [tbRetagParamsLoop]
  change (match tbReborrowVal s (some id) .fnEntry true ty x t { isFreeze := true } none [] [] with
    | .error k => Except.error k
    | .ok (st, tag) =>
      match tbRetagParamsLoop { localFacts := [] } st (some id) (i + 1) tys vs ts [] with
      | .error k => .error k
      | .ok (st', tags) => .ok (st', tag :: tags)) = _
  rw [head]
  dsimp only
  rw [rest]

theorem Params.retag (top : Top s id tail)
    (h : Params s tys vs ts) (i : Nat) :
    ∃ u ts', tbRetagParamsLoop { localFacts := [] } s (some id) i tys vs ts [] = .ok (u,ts') ∧
      Preserve s u ∧ Top u id tail ∧ Params u tys vs ts' := by
  induction tys generalizing s i vs ts with
  | nil =>
    cases h
    exact ⟨s, [], rfl, .refl _, top, .nil⟩
  | cons ty tys ih =>
    cases h with
    | @plain _ x _ _ _ plain rest =>
      let ⟨v, ts', go, keep, final, ready⟩ := ih top rest (i + 1)
      have step : tbReborrowVal s (some id) .fnEntry true ty x .none { isFreeze := true } none [] [] = .ok (s, .none) := by
        unfold tbReborrowVal
        rw [plain]
        rfl
      exact ⟨v, .none :: ts', retag_cons step go, keep, final, .plain plain ready⟩
    | shared ref rest =>
      let ⟨u, t, step, pres, tracked, next⟩ := ref.enter top
      let ⟨v, ts', go, keep, final, ready⟩ := ih next (rest.keep pres) (i + 1)
      exact ⟨v, t :: ts', retag_cons step go, pres.trans keep, final,
        .shared (tracked.keep keep) ready⟩

theorem Params.push (below : Below s.nextFrameId s.tbState.frames)
    (h : Params s tys vs ts) :
    ∃ u ts', tbRetagParamsLoop { localFacts := [] } (ReadState.push s) (some s.nextFrameId) 1 tys vs ts [] =
      .ok (u,ts') ∧ Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧ Params u tys vs ts' := by
  let ⟨_, beginPres, top⟩ := begin_frame below
  let ⟨u, ts', go, keep, final, ready⟩ := Params.retag top (h.keep beginPres) 1
  exact ⟨u, ts', go, beginPres.trans keep, final, ready⟩

end Anneal.MirWp.ReadState
