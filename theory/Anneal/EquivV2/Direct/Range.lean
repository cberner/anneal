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
public import Anneal.EquivV2.Direct.Core
public import Anneal.EquivV2.Direct.RangeRun

public section

/-!
# `next` for a range that is a local (`Anneal.EquivV2.Direct.Range`)

The original calls `next` with a reference to a local. The other body runs the
blocks of `rangeBlocks` instead (`range_sim`).
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

section
variable {p : Program} {T : List Part} {i : Nat} {q : Part} {b : Body}
  {bb : BasicBlock} {f f' : FrameState} {cs cs' : List FrameState}
  {cm : CallerMemory} {m m' m₁ : MemoryState} {cls : List Cls}
  {Rest : AllocId → Prop} {tys tys' : List MirTy}
  {ls ls' ls₁ ls₁' : List LocalSlot} {j : LocalId} {dst : Place}
  {t : BasicBlockId}

theorem next_inv {term : TerminatorKind}
    (h : siteOf cls term = some (.next j dst t)) :
    ∃ a uw, term = .coreCall .rangeNext [a] dst (some t) uw ∧
      lentOf cls a = some j := by
  induction term with
  | coreCall op ops d t' uw =>
    induction op with
    | rangeNext =>
      exact match ops, t', h with
      | [a], some t', h => by
        unfold siteOf at h
        dsimp only at h
        induction hL : lentOf cls a with
        | none => rw [hL] at h; injection h
        | some j' =>
          rw [hL] at h
          injection h with h
          injection h with h1 h2 h3
          subst h1
          subst h2
          subst h3
          exact ⟨a, uw, rfl, hL⟩
      | [_], none, h => by injection h
      | [], _, h => by injection h
      | _ :: _ :: _, _, h => by injection h
    | sliceGetUncheckedIndex =>
      exact match ops, t', h with
      | [a, _], some t', h => by
        unfold siteOf at h
        dsimp only at h
        induction hL : conArray cls a with
        | none => rw [hL] at h; injection h
        | some x =>
          rw [hL] at h
          injection h with h
          injection h
      | [_, _], none, h => by injection h
      | [], _, h => by injection h
      | [_], _, h => by injection h
      | _ :: _ :: _ :: _, _, h => by injection h
    | _ => injection h
  | _ => injection h

/-- What `okTerm` says about `next`. -/
theorem okRange_inv {term : TerminatorKind}
    (hO : okTerm p T cls b term = true)
    (hS : siteOf cls term = some (.next j dst t)) :
    Trusted.MirSemantics.getElem? cls j = some .own ∧
      Trusted.MirSemantics.getElem? b.locals j = some rangeTy ∧
      okDst cls dst = true ∧ isLive b t = true := by
  unfold okTerm at hO
  rw [hS] at hO
  have hO : ((match nth cls j, nth b.locals j with
      | some .own, some u => MirTy.beq u rangeTy
      | some .own, none | some .same, _ | some (.ref _), _ | some .val, _
      | some (.con _), _ | none, _ => false) &&
        (okDst cls dst && isLive b t)) = true := hO
  have h1 := bool_and_left hO
  have h2 := bool_and_right hO
  rw [nth_eq, nth_eq] at h1
  refine ⟨?_, ?_, bool_and_left h2, bool_and_right h2⟩
  · induction hc : Trusted.MirSemantics.getElem? cls j with
    | none => rw [hc] at h1; injection h1
    | some c =>
      rw [hc] at h1
      induction c with
      | own => rfl
      | _ => injection h1
  · induction hc : Trusted.MirSemantics.getElem? cls j with
    | none => rw [hc] at h1; injection h1
    | some c =>
      induction hu : Trusted.MirSemantics.getElem? b.locals j with
      | none => rw [hc, hu] at h1; induction c <;> injection h1
      | some u =>
        rw [hc, hu] at h1
        induction c with
        | own => rw [mirTy_beq_sound _ _ h1]
        | _ => injection h1

/-- `next` does not accept a reference to freed memory. -/
theorem next_live {vt : List VTableDesc} {a : AllocId} {d : MirTy}
    (hF : ∀ k, coreRun vt m .rangeNext [(.ref .mut rangeTy, refTo a)] d ≠
      .fault k) : ¬ Freed m a := by
  have hE := rangeNext_run vt m ⟨some a, 0, .isize⟩ d
  induction hB : MirTy.beq d (.option (.int .isize false)) with
  | false => rw [hB] at hE; exact absurd hE (hF _)
  | true =>
    rw [hB] at hE
    have hE : coreRun vt m .rangeNext [(.ref .mut rangeTy, refTo a)] d =
        .ofExcept (execIteratorNext m rangeTy ⟨some a, 0, .isize⟩
          rangeIteratorNextValue (storeRangeProgress m rangeTy)) := hE
    unfold execIteratorNext at hE
    induction h1 : refValidInMem m .mut rangeTy (.ptr ⟨some a, 0, .isize⟩) with
    | error k => rw [h1] at hE; exact absurd hE (hF k)
    | ok u => exact refValid_live (t := rangeTy) rfl h1

/-- Locals that the original does not have do not matter. -/
theorem Rel.scratch {z : LocalId}
    (hR : Rel Rest cls tys tys' ls ls' m m') (hz : cls.length = z)
    (hS : SameBelow z ls' ls₁') (hI : AllOpen ls₁') :
    Rel Rest cls tys tys' ls ls₁' m m' :=
  ⟨⟨fun hc => match hR.slots.slot hc with
      | ⟨t, t', s, s', h1, h2, h3, h4, h5⟩ => ⟨t, t', s, s', h1, h2, h3,
          (hS (hz ▸ lt_of_getElem? hc)).trans h4, h5⟩,
    hR.slots.cls, hI, hR.slots.inj, hR.slots.apart⟩, hR.mems, hR.known⟩

/-- The original writes the next range to the memory of local `j`, and the other
side writes it to the local. -/
theorem Rel.progress {a : AllocId} {lo hi lo' : UInt64}
    (hR : Rel Rest cls tys tys' ls ls' m m')
    (hc : Trusted.MirSemantics.getElem? cls j = some .own)
    (ht : Trusted.MirSemantics.getElem? tys j = some rangeTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (.indirect ⟨a, 0⟩))
    (hs' : Trusted.MirSemantics.getElem? ls' j =
      some (.immediate (some (.range lo hi))))
    (hl : SetAt ls' j (.immediate (some (.range lo' hi))) ls₁')
    (hS : storeRangeProgress m rangeTy ⟨a, 0⟩ (.range lo' hi) = .ok m₁) :
    Rel Rest cls tys tys' ls ls₁' m₁ m' ∧ Stays ls m m' m₁ := by
  exact match hR.slots.slot hc with
  | ⟨u, u', s, s', h1, h2, h3, h4, h5, h6⟩ => by
    have e := getElem_inj h1 ht
    subst e
    have e := getElem_inj h3 hs
    subst e
    have e := getElem_inj h4 hs'
    subst e
    subst h5
    exact match h6 with
    | .inl ⟨_, k, _⟩ => absurd rfl (k _)
    | .inr ⟨a', o, k1, k2, k3, _, k5⟩ => by
      injection k1 with k1
      injection k1 with k1 _
      subst k1
      injection k3 with k3
      subst k3
      exact match k5.step hR.mems k2 hS with
      | ⟨g1, _, g3, g4⟩ => hR.update hc (SetAt.same hs) hl g1 rfl
          (fun hA _ hj => (g3 (hj _ hs)).trans hA)
          (fun hp => .inl (getElem_inj hs hp))
          (fun v v' => by
            have e := getElem_inj h1 v
            have e' := getElem_inj h2 v'
            subst e
            refine ⟨e'.symm, .inr ⟨a, _, rfl, k2, rfl, fun w hw => ?_, g4⟩⟩
            injection hw with hw
            subst hw
            rfl)
          (fun hE => .inl (hE ▸ hs)) (fun _ hE => by injection hE)

theorem Stays.trans {m₂ : MemoryState} (h : Stays ls m m' m₁)
    (h' : Stays ls m₁ m' m₂) : Stays ls m m' m₂ :=
  fun hA hL hI => h' (h hA hL hI) hL hI

/-- The types of the new locals. -/
theorem genLocals_new {r : Nat} (hC : Classed cls b)
    (hH : hasSite cls b = true) :
    Trusted.MirSemantics.getElem? (genLocals cls b) (b.locals.length + r) =
      Trusted.MirSemantics.getElem? [usizeTy, usizeTy, .bool, usizeTy] r := by
  unfold genLocals
  rw [hH]
  have hA := getElem?_append_add (genTys cls b.locals)
    [usizeTy, usizeTy, .bool, usizeTy] r
  rw [genTys_length hC.len] at hA
  exact hA

/-- The other program reads the start of the range, so the range has a value. -/
theorem range_value {frame : FrameState} {callers : List FrameState}
    {body : Body} {rest : List StatementKind} {k : LocalId}
    (hA : At p frame body bb (.assign ⟨k, []⟩
      (.use (.copy ⟨j, [.field 0 usizeTy]⟩)) :: rest))
    (hV : body.vtables = []) (hS : SafeFrom p ⟨frame :: callers, cm, m⟩)
    (ht : Trusted.MirSemantics.getElem? body.locals j = some rangeTy) :
    Trusted.MirSemantics.getElem? frame.locals j ≠ some (.immediate none) := by
  intro hs
  exact match stmt_inv hA rfl (fun k hk => hS.here k hk) with
  | ⟨s, he, _⟩ => by
    exact match assign_inv hV he with
    | ⟨_, _, _, _, _, _, _, _, _, h3, _⟩ => by
      exact match use_inv (.inl h3) with
      | ⟨_, h3⟩ => range_none ht hs h3

/-- Both sides take the next number from a range that the original has in
allocation `a`. -/
theorem range_go {d : MirTy} {k : LocalId} {a : AllocId} {uw : UnwindAction}
    (hT : Twins p T i q b bb [] f f' cs cs' cm m m')
    (hN : NoFault p ⟨f :: cs, cm, m⟩)
    (hN' : SafeFrom (genProg p T) ⟨f' :: cs', cm, m'⟩)
    (hS : siteOf q.cs bb.terminator = some (.next j ⟨k, []⟩ t))
    (hLive : isLive b t = true)
    (hc : Trusted.MirSemantics.getElem? q.cs j = some .own)
    (hu : Trusted.MirSemantics.getElem? b.locals j = some rangeTy)
    (hck : Trusted.MirSemantics.getElem? q.cs k = some .same ∨
      Trusted.MirSemantics.getElem? q.cs k = some .own)
    (hd : Trusted.MirSemantics.getElem? b.locals k = some d)
    (hd' : Trusted.MirSemantics.getElem? (genLocals q.cs b) k = some d)
    (hR : Rel (RestOf cs) q.cs b.locals (genLocals q.cs b) ls f'.locals m m')
    (hj : Trusted.MirSemantics.getElem? ls j = some (.indirect ⟨a, 0⟩))
    (hE : evalStepV2 p ⟨f :: cs, cm, m⟩ = (coreOut b ls m ⟨k, []⟩ d t uw
      (coreRun [] m .rangeNext [(.ref .mut rangeTy, refTo a)] d)).step p b f
        cs cm)
    (hF : ∀ e, coreRun [] m .rangeNext [(.ref .mut rangeTy, refTo a)] d ≠
      .fault e) :
    Goes p (genProg p T) (Paired p T) ⟨f :: cs, cm, m⟩
      ⟨f' :: cs', cm, m'⟩ := by
  have hC := hT.here.classed
  have hV' : (genBody T i q.cs b).vtables = [] := (okBody_inv hT.here.ok).2.1
  have hG : (genBlock T q.cs b.basicBlocks.length f.blockIdx bb).terminator =
      .goto (b.basicBlocks.length + 3 * f.blockIdx) := by
    change genTerm T q.cs _ _ bb.terminator = _
    unfold genTerm
    rw [hS]
  have hBlocks : newBlocks q.cs b.basicBlocks.length b.locals.length f.blockIdx
      bb = rangeBlocks (b.basicBlocks.length + 3 * f.blockIdx) b.locals.length
        j ⟨k, []⟩ t := by
    unfold newBlocks
    rw [hS]
  have hNew := fun {r : Nat} (hr : r < 3) =>
    genBody_new (T := T) (i := i) hT.here.left.block hS hr
  rw [hBlocks] at hNew
  have hH := (hNew (r := 0) (by decide)).1
  have st0 := step_goto (callers := cs') (cm := cm) (m := m')
    hT.here.right.term hG
  have s0 := hN'.next st0
  have hI : AllOpen f'.locals := fun k pl => hR.slots.noMem k pl
  have hz : Trusted.MirSemantics.getElem? (genBody T i q.cs b).locals
      b.locals.length = some usizeTy := genLocals_new (r := 0) hC hH
  have hu' : Trusted.MirSemantics.getElem? (genBody T i q.cs b).locals j =
      some rangeTy := genLocals_get hC hc hu
  have hjz : j < b.locals.length := lt_of_getElem? hu
  -- The start of one of the new blocks.
  have hAt := fun {l : List LocalSlot} {r : Nat} {bb' : BasicBlock}
      (hr : r < 3) (hB : Trusted.MirSemantics.getElem? (rangeBlocks
        (b.basicBlocks.length + 3 * f.blockIdx) b.locals.length j ⟨k, []⟩ t)
          r = some bb') =>
    (⟨hT.here.right.code, (hNew hr).2.trans hB, rfl, Nat.zero_le _⟩ :
      At (genProg p T) { f' with
        locals := l
        blockIdx := b.basicBlocks.length + 3 * f.blockIdx + r
        stmtIdx := 0 } (genBody T i q.cs b) bb' bb'.statements)
  have a0 := hAt (l := f'.locals) (r := 0) (by decide) rfl
  exact match hR.slots.slot hc with
  | ⟨u, u', s, s', h1, h2, h3, h4, h5, h6⟩ => by
    have e := getElem_inj h1 hu
    subst e
    have e := getElem_inj h3 hj
    subst e
    exact match h6 with
    | .inl ⟨_, k, _⟩ => absurd rfl (k _)
    | .inr ⟨a', o, k1, k2, k3, k4, k5⟩ => by
      injection k1 with k1
      injection k1 with k1 _
      subst k1
      subst k3
      induction o with
      | none =>
        have hNone := range_value (callers := cs') (cm := cm) (m := m') a0 hV'
          s0 hu'
        exact absurd h4 hNone
      | some w =>
        exact match range_val_inv (k4 w rfl) with
        | ⟨lo, hi, hw⟩ => by
          subst hw
          exact match head_run (n := b.basicBlocks.length + 3 * f.blockIdx)
              (z := b.locals.length) (j := j) (dst := ⟨k, []⟩) (tgt := t) rfl
              a0 hV' hI s0 hz hu' hjz h4 with
          | ⟨l₁, st1, b1, i1, z1, z2⟩ => by
            have s1 := safe_steps s0 st1
            exact match range_step k5 hF with
            | ⟨_, .inl ⟨hLt, hRun⟩⟩ => by
              rw [hLt] at st1 s1
              rw [hRun] at hE
              unfold coreOut at hE
              dsimp only at hE
              induction hW : writePlaceV2 b.locals ls m ⟨k, []⟩ d
                  (.optionVal none) with
              | error e => rw [hW] at hE; exact absurd hE (hN e)
              | ok w =>
                exact match w, hW with
                | (l₂, m₂), hW => by
                  rw [hW] at hE
                  exact match none_run (callers := cs') (cm := cm) (m := m')
                      (hAt (l := l₁) (r := 2) (by decide) rfl) hV' i1 s1 with
                  | ⟨d', l₂', g1, g2, st2⟩ => by
                    have e := getElem_inj g1 hd'
                    subst e
                    have hU := write_sim hC.ok
                      (hR.scratch hC.len b1 i1) hck hd hW g2
                    exact .on hE ⟨_, st0, steps_append st1 st2⟩
                      (hT.jump hLive hU.1 (Stays.other hT.rel hR hU.2.1) rfl)
            | ⟨_, .inr ⟨hLt, m₁, hRun, hStore⟩⟩ => by
              rw [hLt] at st1 s1
              rw [hRun] at hE
              unfold coreOut at hE
              dsimp only at hE
              induction hW : writePlaceV2 b.locals ls m₁ ⟨k, []⟩ d
                  (.optionVal (some (iteratorUsize lo.toNat))) with
              | error e => rw [hW] at hE; exact absurd hE (hN e)
              | ok w =>
                exact match w, hW with
                | (l₂, m₂), hW => by
                  rw [hW] at hE
                  exact match some_run (n := b.basicBlocks.length +
                      3 * f.blockIdx) (z := b.locals.length) (j := j)
                      (k := k) (tgt := t) (callers := cs') (cm := cm)
                      (m := m') rfl (hAt (l := l₁) (r := 1) (by decide) rfl)
                      hV' i1 s1 hz hjz hLt z1 z2 with
                  | ⟨d', l₃, l₄, l₅, b2, i2, hl, g1, g2, st2⟩ => by
                    have e := getElem_inj g1 hd'
                    subst e
                    have hR₃ := hR.scratch hC.len (SameBelow.trans b1 b2) i2
                    have hP := hR₃.progress hc hu hj
                      ((b2 hjz).trans ((b1 hjz).trans h4)) hl hStore
                    have hU := write_sim hC.ok hP.1 hck hd hW g2
                    exact .on hE ⟨_, st0, steps_append st1 st2⟩
                      (hT.jump hLive hU.1 (Stays.other hT.rel hR
                        (Stays.trans hP.2 hU.2.1)) rfl)

/-- Both sides take the next number from a range. -/
theorem range_sim (hT : Twins p T i q b bb [] f f' cs cs' cm m m')
    (hN : NoFault p ⟨f :: cs, cm, m⟩)
    (hN' : SafeFrom (genProg p T) ⟨f' :: cs', cm, m'⟩)
    (hS : siteOf q.cs bb.terminator = some (.next j dst t)) :
    Goes p (genProg p T) (Paired p T) ⟨f :: cs, cm, m⟩
      ⟨f' :: cs', cm, m'⟩ := by
  have hC := hT.here.classed
  have hV := (okBody_inv hT.here.ok).2.1
  exact match next_inv hS, okRange_inv hT.here.term hS with
  | ⟨op, uw, ht, hL⟩, ⟨hc, hu, hD, hLive⟩ => by
    exact match okDst_inv hD with
    | ⟨k, hk, hck⟩ => by
      subst hk
      exact match hT.rel.slots.dst_ty hck, lentOf_inv hL with
      | ⟨d, hd, hd'⟩, ⟨x, hOp, hx⟩ => by
        exact match core_inv hT.here.left.term ht rfl hd hN with
        | ⟨args, l₁, m₁, h1, h2⟩ => by
          exact match args_cons h1 with
          | ⟨τ, v, l, mm, rs, g1, g2, g3⟩ => by
            injection g2 with g2
            injection g2 with e1 g2
            injection g2 with e2 e3
            subst e1
            subst e2
            subst e3
            subst g3
            have hcx : Trusted.MirSemantics.getElem? q.cs x =
                some (.ref j) := by
              induction hx with
              | inl hx => exact hx
              | inr hx =>
                have hE := hx.1
                subst hE
                have hE := getElem_inj hc hx.2
                injection hE
            exact match hC.ok.ref hcx, hT.rel.slots.slot hcx with
            | ⟨mu, u, w1, w2, _⟩, ⟨_, _, s, _, _, _, j3, _, j5⟩ => by
              have hE := getElem_inj w2 hu
              subst hE
              exact match ref_use hOp w1 j3 j5.1 g1 with
              | ⟨e1, e2, e3, e4⟩ => by
                subst e1
                subst e3
                exact match j5.2 _ e2 with
                | ⟨a, hv, hle, hPt⟩ => by
                  subst hv
                  have hR₁ : Rel (RestOf cs) q.cs b.locals (genLocals q.cs b)
                      l f'.locals mm m' := by
                    induction e4 with
                    | inl e4 => subst e4; exact hT.rel
                    | inr e4 => exact hT.rel.take (.inl ⟨j, hcx⟩) e4
                  rw [coreExec_run rfl, hV] at h2
                  induction mu with
                  | shared => exact absurd h2 (hN .unsupported)
                  | «mut» =>
                    have hF : ∀ e, coreRun [] mm .rangeNext
                        [(.ref .mut rangeTy, refTo a)] d ≠ .fault e :=
                      fun e he => hN e (by rw [h2, he]; rfl)
                    have hj : Trusted.MirSemantics.getElem? f.locals j =
                        some (.indirect ⟨a, 0⟩) := by
                      induction hPt with
                      | inl h => exact h
                      | inr h => exact absurd h (next_live hF)
                    have hj₁ : Trusted.MirSemantics.getElem? l j =
                        some (.indirect ⟨a, 0⟩) := by
                      induction e4 with
                      | inl e4 => subst e4; exact hj
                      | inr e4 =>
                        rw [e4.other (fun hE => by
                          subst hE
                          have hE := getElem_inj hc hcx
                          injection hE)]
                        exact hj
                    exact range_go hT hN hN' hS hLive hc hu hck hd hd' hR₁ hj₁
                      h2 hF

end

end Anneal.EquivV2.Direct
