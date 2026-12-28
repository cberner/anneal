-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Frame

public section

/-!
# Suspended and finished frames (`Anneal.AutoV2.Transfer`)

A callee may only change memory that its caller may write, never the caller's
locals, so the caller is described as before when the callee returns
(`FrameOk.transfer`). Freeing the locals of a finished frame succeeds and does
not touch the snapshot (`FrameOk.free`).
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

theorem list_ext {α : Type} : ∀ {xs ys : List α}, xs.length = ys.length →
    (∀ i, Trusted.MirSemantics.getElem? xs i =
      Trusted.MirSemantics.getElem? ys i) → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by injection h
  | _ :: _, [], h, _ => by injection h
  | x :: xs, y :: ys, h, hi => by
    have h0 := hi 0
    injection h0 with h0
    rw [h0, list_ext (Nat.succ.inj h) (fun i => hi (i + 1))]

/-- An allocation that may not be written keeps its bytes. -/
theorem AllocEvolves.eq_bytes {w : Nat → Prop} {a b : Allocation}
    (h : AllocEvolves w a b) (hw : ∀ i, ¬ w i) : b.bytes = a.bytes :=
  list_ext h.len fun i => by
    induction h.bytes i with
    | inl he => exact he
    | inr hn => exact absurd hn.1 (hw i)

/-- An allocation that may not be written stays the same. -/
theorem AllocEvolves.eq {w : Nat → Prop} {a b : Allocation}
    (h : AllocEvolves w a b) (hw : ∀ i, ¬ w i) : b = a := by
  have h1 := h.eq_bytes hw
  have h2 := h.id
  have h3 := h.align
  have h4 := h.mutab
  have h5 := h.live
  cases a
  cases b
  dsimp only at h1 h2 h3 h4 h5
  subst h1
  subst h2
  subst h3
  subst h4
  subst h5
  rfl

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- A suspended frame keeps its description while other frames run. -/
theorem FrameOk.transfer (h : FrameOk W B tys st ls m) {m' : MemoryState}
    (hExt : MemExt W m m') (hWf : MemWf m') : FrameOk W B tys st ls m' := by
  refine ⟨h.ext.trans hExt, hWf, h.wdom, fun k ty hty => ?_, h.len, h.fresh,
    h.apart⟩
  exact match h.slots k ty hty with
  | ⟨s, sl, hs, hl, hOk⟩ => by
    refine ⟨s, sl, hs, hl, hOk.keep fun aid al hsl hal => ?_⟩
    exact match hExt.keep aid al hal with
    | ⟨al', hal', hEv⟩ => by
      have hNo : ∀ i, ¬ W aid i := fun i hw => by
        subst hsl
        exact match h.wdom aid i hw with
        | ⟨b, hb⟩ => by
          rw [h.fresh k aid 0 hl] at hb
          injection hb
      rw [hal', hEv.eq hNo]

/-- What freeing a list of slots relies on. -/
structure Freeable (B m : MemoryState) (ls : List LocalSlot) : Prop where
  cells : ∀ k mp, Trusted.MirSemantics.getElem? ls k = some (.indirect mp) →
    ∃ aid al, mp = ⟨aid, 0⟩ ∧ look m aid = some al ∧ al.live = true ∧
      al.mutability = .mut ∧ look B aid = none
  apart : ∀ j k aid o o', Trusted.MirSemantics.getElem? ls j =
      some (.indirect ⟨aid, o⟩) →
    Trusted.MirSemantics.getElem? ls k = some (.indirect ⟨aid, o'⟩) → j = k

/-- Freeing a list of slots succeeds and leaves the snapshot alone. -/
theorem Freeable.free : ∀ {ls : List LocalSlot} {m : MemoryState},
    Freeable B m ls → MemWf m → MemExt W B m →
    ∃ m', deallocateFrameLocalsV2 m ls = .ok m' ∧ MemWf m' ∧ MemExt W B m'
  | [], m, _, hWf, hExt => ⟨m, rfl, hWf, hExt⟩
  | sl :: ls, m, h, hWf, hExt => by
    have hTail : ∀ {m1 : MemoryState},
        (∀ k mp, Trusted.MirSemantics.getElem? ls k = some (.indirect mp) →
          look m1 mp.allocId = look m mp.allocId) →
        MemWf m1 → MemExt W B m1 → deallocateLocal m sl = .ok m1 →
        ∃ m', deallocateFrameLocalsV2 m (sl :: ls) = .ok m' ∧ MemWf m' ∧
          MemExt W B m' := by
      intro m1 hSame hWf1 hExt1 hD
      have hF : Freeable B m1 ls := by
        refine ⟨fun k mp hk => ?_, fun j k aid o o' hj hk =>
          Nat.succ.inj (h.apart (j + 1) (k + 1) aid o o' hj hk)⟩
        exact match h.cells (k + 1) mp hk with
        | ⟨aid, al, hmp, hal, h1, h2, h3⟩ => by
          refine ⟨aid, al, hmp, ?_, h1, h2, h3⟩
          have := hSame k mp hk
          rw [hmp] at this
          exact this.trans hal
      exact match hF.free hWf1 hExt1 with
      | ⟨m', hD', hR⟩ => by
        refine ⟨m', ?_, hR⟩
        unfold deallocateFrameLocalsV2
        rw [hD]
        exact hD'
    cases sl with
    | indirect mp =>
      exact match h.cells 0 mp rfl with
      | ⟨aid, al, hmp, hal, hLive, hMut, hB⟩ => by
        subst hmp
        exact match deallocateStack_ok hWf hal hLive hMut with
        | ⟨m1, hD, hu⟩ => by
          refine hTail (fun k mp hk => hu.other _ (fun he => ?_))
            (hWf.upd hu (hWf aid al hal).2) (hExt.upd hu hB) hD
          exact match h.cells (k + 1) mp hk with
          | ⟨aid', _, hmp, _⟩ => by
            subst hmp
            dsimp only at he
            subst he
            have := h.apart (k + 1) 0 aid' 0 0 hk rfl
            injection this
    | _ => exact hTail (fun _ _ _ => rfl) hWf hExt rfl

theorem FrameOk.freeable (h : FrameOk W B tys st ls m) : Freeable B m ls := by
  refine ⟨fun k mp hk => ?_, h.apart⟩
  have hLt : k < tys.length := by
    rw [← h.len]
    exact lt_of_getElem? hk
  exact match getElem?_of_lt hLt with
  | ⟨ty, hty⟩ => by
    exact match h.slots k ty hty with
    | ⟨s, sl, _, hl, hOk⟩ => by
      rw [hk] at hl
      injection hl with hl
      subst hl
      cases s with
      | dead => cases hOk
      | raw => exact match hOk with | ⟨_, h1⟩ => nomatch h1
      | junk => exact absurd rfl (hOk mp)
      | part _ _ => exact match hOk with | ⟨_, _, _, _, _, h2, _⟩ => nomatch h2
      | val a =>
        exact match hOk with
        | ⟨_, hv, _⟩ => by injection hv
      | cell a =>
        exact match hOk with
        | ⟨_, aid, al, _, _, hsl, hal, h1, h2, _⟩ => by
          injection hsl with hsl
          subst hsl
          exact ⟨aid, al, rfl, hal, h1, h2, h.fresh k aid 0 hk⟩
      | either a =>
        exact match hOk with
        | ⟨_, .inl ⟨_, hv, _⟩⟩ => by injection hv
        | ⟨_, .inr ⟨aid, al, _, _, hsl, hal, h1, h2, _⟩⟩ => by
          injection hsl with hsl
          subst hsl
          exact ⟨aid, al, rfl, hal, h1, h2, h.fresh k aid 0 hk⟩

/-- Freeing the locals of a frame succeeds and leaves the snapshot alone. -/
theorem FrameOk.free (h : FrameOk W B tys st ls m) :
    ∃ m', deallocateFrameLocalsV2 m ls = .ok m' ∧ MemWf m' ∧ MemExt W B m' :=
  h.freeable.free h.wf h.ext

end

end Anneal.AutoV2
