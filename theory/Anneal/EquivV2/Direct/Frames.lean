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
public import Anneal.EquivV2.Direct.Steps

public section

/-!
# Calls and returns with and without references to locals
(`Anneal.EquivV2.Direct.Frames`)
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

section
variable {p : Program} {T : List Part} {i : Nat} {q : Part} {b : Body}
  {bb : BasicBlock} {f f' : FrameState} {cs cs' : List FrameState}
  {cm : CallerMemory} {m m' : MemoryState}

/-- The memory of a frame and of its callers is private and exists. -/
theorem Rel.rest {Rest : AllocId → Prop} {cls : List Cls}
    {tys tys' : List MirTy} {ls ls' : List LocalSlot}
    (hR : Rel Rest cls tys tys' ls ls' m m') {a : AllocId}
    (h : InMem ls a ∨ Rest a) : m'.nextAllocId ≤ a ∧ look m a ≠ none := by
  induction h with
  | inr h => exact hR.known h
  | inl h =>
    exact match h with
    | ⟨k, pl, hk, hE⟩ => by
      subst hE
      exact match hR.slots.slot (hR.slots.own_of hk) with
      | ⟨_, _, _, _, _, _, j3, _, j5⟩ => by
        have hE := getElem_inj j3 hk
        subst hE
        exact match j5.2 with
        | .inl ⟨_, j6, _⟩ => absurd rfl (j6 pl)
        | .inr ⟨a, _, j6, j7, _, _, j8⟩ => by
          injection j6 with j6
          subst j6
          exact match j8 with
          | ⟨al, _, i1, _⟩ => ⟨j7, fun hc => by rw [i1] at hc; injection hc⟩

/-- The call in the other body. -/
theorem genCall_eq {n : Nat} {g : DefId} {ops : List Operand} {dst : Place}
    {t : BasicBlockId} {uw : UnwindAction} {j : Nat}
    (ht : bb.terminator = .call g ops dst (some t) uw)
    (hF : findPart q.cs g ops T 0 = some j) :
    (genBlock T q.cs b.basicBlocks.length n bb).terminator =
      .call j (ops.map (genArg q.cs)) dst (some t) uw := by
  change genTerm T q.cs _ _ bb.terminator = _
  rw [ht]
  unfold genTerm
  dsimp only [siteOf]
  rw [hF]

/-- Both sides call the bodies of the same part. -/
theorem call_sim (hP : okProg p T = true)
    (hT : Twins p T i q b bb [] f f' cs cs' cm m m')
    (hN : NoFault p ⟨f :: cs, cm, m⟩)
    (hN' : NoFault (genProg p T) ⟨f' :: cs', cm, m'⟩) {g : DefId}
    {ops : List Operand} {dst : Place} {t : BasicBlockId} {uw : UnwindAction}
    (ht : bb.terminator = .call g ops dst (some t) uw) :
    Goes p (genProg p T) (Paired p T) ⟨f :: cs, cm, m⟩
      ⟨f' :: cs', cm, m'⟩ := by
  have hO := hT.here.term
  rw [ht] at hO
  exact match okCall_inv hO with
  | ⟨j, q', cb, hF, hq, hcb, hId, hA, hDyn, hD, _, _⟩ => by
    exact match okDst_inv hD with
    | ⟨k, hk, hc⟩ => by
      subst hk
      have hG := genCall_eq (b := b) (n := f.blockIdx) ht hF
      exact match call_inv hT.here.left.term ht hN,
          call_inv hT.here.right.term hG hN', part_body hP hq with
      | ⟨cb₁, args, ls₁, m₁, d, h⟩, ⟨cb₂, args', ls₁', m₁', d', h'⟩,
          ⟨b', hb, hOk, hb'⟩ => by
        have hE := h.code
        rw [hcb] at hE
        injection hE with hE
        subst hE
        have hE := hb
        rw [hId, hcb] at hE
        injection hE with hE
        subst hE
        have hE := h'.code
        rw [hb'] at hE
        injection hE with hE
        subst hE
        have hS := args_sim hT.here.classed.ok hA hT.rel h.passed h'.passed
        have hE := hS.1
        subst hE
        have hE := hS.2.1
        subst hE
        have hR := hS.2.2.1
        have hC := okBody_inv hOk
        have hNew := enter_sim (Rest := RestOf ({ f with locals := ls₁ } :: cs))
          (T := T) (i := j) hC.1 hS.2.2.2 h.typed h.check (h.valid hDyn)
          (fun hA hL hM hB => hR.mems.owned hB hA hL hM)
        have hH : Here p T i q b bb [] { f with locals := ls₁ }
            { f' with locals := ls₁' } :=
          ⟨hT.here.ok, hT.here.live, ⟨hT.here.left.code, hT.here.left.block,
            hT.here.left.rest, hT.here.left.le⟩, ⟨hT.here.right.code,
            hT.here.right.block, hT.here.right.rest, hT.here.right.le⟩,
            hT.here.dst, hT.here.target⟩
        exact match here_start (f := calleeFrame g cb (argValues args)
              ⟨k, []⟩ t)
            (f' := calleeFrame j (genBody T j q'.cs cb) (argValues args')
              ⟨k, []⟩ t) hOk h.code h'.code hC.2.2.1 rfl rfl rfl rfl rfl
              rfl with
        | ⟨bb', hN⟩ => .on h.step (one_step h'.step)
            ⟨j, q', cb, bb', _, _, _, _, _, cm, m₁, m₁', rfl, rfl, hN,
              ⟨hNew, hR.mems.mono fun _ _ _ ha => .inr ha, hR.rest⟩,
              ⟨⟨i, q, b, bb, g, ops, k, t, uw, hH, ht, rfl, rfl, hR.slots⟩,
                hT.waits⟩, hT.low⟩

/-- The first local is the same on both sides. -/
theorem Classed.zero {cls : List Cls} (h : Classed cls b) {t : MirTy}
    (ht : Trusted.MirSemantics.getElem? b.locals 0 = some t) :
    Trusted.MirSemantics.getElem? cls 0 = some .same := by
  have hLt := lt_of_getElem? ht
  rw [← h.len] at hLt
  exact match getElem?_of_lt hLt with
  | ⟨c, hc⟩ => by
    have hO := h.get hc ht
    cases c with
    | same => exact hc
    | own => injection hO
    | ref k => injection hO
    | val => injection hO
    | con u => injection hO

/-- Both sides return. -/
theorem return_sim (hT : Twins p T i q b bb [] f f' cs cs' cm m m')
    (hN : NoFault p ⟨f :: cs, cm, m⟩)
    (hN' : NoFault (genProg p T) ⟨f' :: cs', cm, m'⟩)
    (ht : bb.terminator = .return_) :
    Goes p (genProg p T) (Paired p T) ⟨f :: cs, cm, m⟩
      ⟨f' :: cs', cm, m'⟩ := by
  have hG : (genBlock T q.cs b.basicBlocks.length f.blockIdx bb).terminator =
      .return_ := by
    change genTerm T q.cs _ _ bb.terminator = _
    rw [ht]
    rfl
  have hW := hT.waits
  cases cs with
  | nil =>
    cases cs' with
    | cons c cs => exact hW.elim
    | nil =>
      exact match return_top_inv hT.here.left.term ht hN,
          return_top_inv hT.here.right.term hG hN' with
      | ⟨ty, v, h1, h2, h3⟩, ⟨ty', v', _, h2', h3'⟩ => by
        have hE := hT.rel.result (hT.here.classed.zero h1) h2 h2'
        subst hE
        rw [Rel.extract hT.rel hT.low] at h3'
        exact .both h3 h3'
  | cons c cs =>
    cases cs' with
    | nil => exact hW.elim
    | cons c' cs' =>
      exact match hW.1 with
      | ⟨i₁, q₁, b₁, bb₁, g, ops, k, t, uw, hC⟩ => by
        have hO := hC.here.term
        rw [hC.call] at hO
        exact match okCall_inv hO with
        | ⟨j, q', cb, hF, _, _, _, _, _, hD, _, hL⟩ => by
          have hc : Trusted.MirSemantics.getElem? q₁.cs k = some .same ∨
              Trusted.MirSemantics.getElem? q₁.cs k = some .own := by
            exact match okDst_inv hD with
            | ⟨k', hk, hc⟩ => by
              injection hk with hk
              subst hk
              exact hc
          exact match hC.slots.dst_ty hc with
          | ⟨d, hd, hd'⟩ => by
            exact match return_caller_inv hT.here.left.term ht hN
                  hC.here.left.code hC.here.left.block hC.call hC.dst hC.target
                  hd,
                return_caller_inv hT.here.right.term hG hN' hC.here.right.code
                  hC.here.right.block (genCall_eq hC.call hF)
                  (hT.here.dst.trans hC.dst) (hT.here.target.trans hC.target)
                  hd' with
            | ⟨ty, v, m₁, ls₂, m₂, h1, h2, h3, h4, h5⟩,
                ⟨ty', v', m₁', ls₂', m₂', _, h2', h3', h4', h5'⟩ => by
              have hE := hT.rel.result (hT.here.classed.zero h1) h2 h2'
              subst hE
              have hF := hT.rel.leave h3 h3'
              have hE := hF.1
              subst hE
              have hKept := fun {a : AllocId} {al : Allocation}
                (hA : look m a = some al) (hL : m₁'.nextAllocId ≤ a)
                (hO : RestOf (c :: cs) a ∨ al.live = false ∨
                  al.mutability = .shared) => hT.rel.kept hF.2.2 hA hL hO
              have hT' : Twins p T i₁ q₁ b₁ bb₁ [] c c' cs cs' cm m₁ m₁' := by
                refine ⟨hC.here, ⟨?_, hF.2.1, fun {a} ha => ?_⟩, ?_, hT.low⟩
                · exact hC.slots.keep rfl fun hA hL hO => hKept hA hL
                    (match hO with
                    | .inl hO => .inl (.inl hO)
                    | .inr (.inl hO) => .inl (.inr hO)
                    | .inr (.inr hO) => .inr hO)
                · have hK := hT.rel.known (a := a) (.inr ha)
                  refine ⟨hK.1, fun hc => ?_⟩
                  cases hA : look m a with
                  | none => exact hK.2 hA
                  | some al =>
                    rw [hKept hA hK.1 (.inl (.inr ha))] at hc
                    injection hc
                · exact hW.2.keep rfl fun hA hL hO => hKept hA hL
                    (match hO with
                    | .inl hO => .inl (.inr hO)
                    | .inr hO => .inr hO)
              have hR := write_sim hC.here.classed.ok hT'.rel hc hd h4 h4'
              have hE := hR.2.2
              subst hE
              exact .on h5 (one_step h5') (hT'.jump hL hR.1 hR.2.1 rfl)

end

end Anneal.EquivV2.Direct
