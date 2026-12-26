-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadRef

@[expose] public section

namespace Anneal.MirWp.ReadState
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

variable {s u : StateTb} {ty : MirTy} {v : Val} {tv : TbTagVal}

theorem transient (h : Shared s ty v tv) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u t, tbBeginTransientSliceCall { localFacts := [] } { isFreeze := true } s (.ref .shared ty) v tv = .ok (s.nextFrameId,u,t) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧ Shared u ty v t := by
  let ⟨beginOk, pres, top⟩ := begin_frame below
  let ⟨u, t, step, keep, live, ready⟩ := (h.keep pres).enter top
  refine ⟨u, t, ?_, pres.trans keep, ready, live⟩
  dsimp only [tbBeginTransientSliceCall]
  rw [beginOk]
  dsimp only
  rw [step]

theorem endTransient (h : Preserve s u) (top : Top u s.nextFrameId s.tbState.frames)
    (v : Val) (tag : TbTagVal) :
    ∃ z : StateTb, tbEndTransientSliceCall s.nextFrameId (.ok v u.mem,tag,u) =
        (.ok v z.mem,tag,z) ∧ Stable s z ∧ Preserve u z := by
  let ⟨w, done, pres, frames, fresh⟩ := exit top
  let z := {u with tbState := w.tbState}
  have keep : Preserve u z :=
    ⟨fun tag => tags_same pres.mem.symm rfl (Nat.le_of_eq fresh) (pres.tags tag),
      Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, pres.untouched, pres.origins⟩
  refine ⟨z, ?_, ⟨h.trans keep, frames⟩, keep⟩
  dsimp only [tbEndTransientSliceCall]
  rw [done]

theorem compare {other : MirTy} {w result : Val} {tw : TbTagVal}
    (l : Shared s ty v tv) (r : Shared s other w tw)
    (below : Below s.nextFrameId s.tbState.frames)
    {f : Nat → StateTb → TbTagVal → TbTagVal → CoreCallOutcome × TbTagVal × StateTb}
    (run : ∀ u lt rt, Preserve s u → Top u s.nextFrameId s.tbState.frames →
      Shared u ty v lt → Shared u other w rt →
      ∃ z : StateTb, f s.nextFrameId u lt rt = (.ok result z.mem, .none, z) ∧ Stable u z) :
    ∃ z : StateTb,
      tbWithProtectedArgs { localFacts := [] } s (.ref .shared ty,v) (.ref .shared other,w) tv tw f =
        (.ok result z.mem, .none, z) ∧ Stable s z := by
  let ⟨u, lt, one, pres, top, left⟩ := transient l below
  let ⟨z, rt, two, keep, right, ready⟩ := (r.keep pres).enter top
  let ⟨k, body, after⟩ := run z lt rt (pres.trans keep) ready (left.keep keep) right
  let ⟨out, done, final, _⟩ := endTransient ((pres.trans keep).trans after.toPreserve)
    (after.top ready) result .none
  refine ⟨out, ?_, final⟩
  dsimp only [tbWithProtectedArgs]
  rw [one]
  dsimp only
  rw [two]
  dsimp only
  rw [body]
  exact done

end Anneal.MirWp.ReadState
