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
public import Anneal.EquivV2.Core
public import Anneal.EquivV2.Run
public import Anneal.EquivV2.Solo
public import Anneal.EquivV2.Direct.Twins

public section

/-!
# Steps with and without references to locals (`Anneal.EquivV2.Direct.Steps`)

If two states are paired, then both programs return the same, or neither of them
returns, or both go on to paired states.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- What two programs do from two states. In the last case, the first program
takes one step and the second one takes at least one. -/
inductive Goes (p p' : Program) (R : State → State → Prop) (s s' : State) :
    Prop where
  | both {out : Out} (h : evalStepV2 p s = .done (.returned out))
      (h' : evalStepV2 p' s' = .done (.returned out))
  | lost (h : Lost (evalStepV2 p s)) (h' : Lost (evalStepV2 p' s'))
  | on {t t' : State} {n : Nat} (h : evalStepV2 p s = .step t)
      (h' : StepsTo p' (n + 1) s' t') (hR : R t t')

theorem one_step {p : Program} {s t : State} (h : evalStepV2 p s = .step t) :
    StepsTo p (0 + 1) s t :=
  ⟨t, h, rfl⟩

/-! ## Branches on any value -/

/-- The target of a branch on `v`. -/
@[expose] noncomputable def targetOf (ts : SwitchTargets) (v : Val) :
    Except FaultKind BasicBlockId :=
  match v with
  | .scalar sv =>
    evalSwitchBranches sv.width sv.bits ts.otherwise ts.branches
  | .bool b => evalBoolSwitchBranches b ts.otherwise ts.branches
  | .char c => evalCharSwitchBranches c ts.otherwise ts.branches
  | _ =>
    match ts.branches with
    | [] => .ok ts.otherwise
    | _ :: _ => .error .unsupported

/-- What a branch that does not fault did. -/
theorem switch_run {p : Program} {frame : FrameState}
    {callers : List FrameState} {body : Body} {bb : BasicBlock}
    {m : MemoryState} {cm : CallerMemory} {discr : Operand}
    {ts : SwitchTargets} (h : AtTerm p frame body bb)
    (ht : bb.terminator = .switchInt discr ts)
    (hN : NoFault p ⟨frame :: callers, cm, m⟩) :
    ∃ v ls1 m1 t, evalPrimitiveOperandV2 body.locals frame.locals m discr =
        .ok (v, ls1, m1) ∧ targetOf ts v = .ok t ∧
      evalStepV2 p ⟨frame :: callers, cm, m⟩ =
        .step (jumpState frame callers ls1 m1 cm t) := by
  induction hv : evalPrimitiveOperandV2 body.locals frame.locals m discr with
  | error k => exact absurd (switch_error h ht hv) (hN k)
  | ok q =>
    exact match q, hv with
    | (v, ls1, m1), hv => by
      have hE : evalStepV2 p ⟨frame :: callers, cm, m⟩ =
          attachCallers callers (match targetOf ts v with
            | .error k => .fault k
            | .ok t => jumpToBlock { frame with locals := ls1 } m1 cm t) := by
        unfold evalStepV2
        dsimp only
        rw [h.code]
        dsimp only
        rw [h.block]
        dsimp only
        rw [h.done, h.idx, ht]
        change attachCallers callers
          (evalTerminatorV2 body bb frame m cm _ _ _) = _
        unfold evalTerminatorV2
        rw [ht]
        dsimp only
        rw [hv]
        rfl
      induction hT : targetOf ts v with
      | error k =>
        rw [hT] at hE
        exact absurd (hE.trans (attach_fault k)) (hN k)
      | ok t =>
        rw [hT] at hE
        exact ⟨v, ls1, m1, t, rfl, hT, hE.trans (attach_jump ls1 t)⟩

section
variable {b : Body} {d t : BasicBlockId}

/-- A branch goes to one of its targets. -/
theorem switch_live (hD : isLive b d = true) :
    ∀ {xs : List (BitVec 128 × BasicBlockId)},
      xs.all (fun x => isLive b x.2) = true →
      (∀ {w : IntWidth} {n : BitVec 128},
        evalSwitchBranches w n d xs = .ok t → isLive b t = true) ∧
      (∀ {v : Bool}, evalBoolSwitchBranches v d xs = .ok t →
        isLive b t = true) ∧
      ∀ {c : Char}, evalCharSwitchBranches c d xs = .ok t → isLive b t = true
  | [], _ => by
    have hEnd : (Except.ok d : Except FaultKind BasicBlockId) = .ok t →
        isLive b t = true := by
      intro h
      injection h with h
      exact h ▸ hD
    exact ⟨hEnd, hEnd, hEnd⟩
  | (n', t') :: xs, hA => by
    have h0 : isLive b t' = true := bool_and_left hA
    have ih := switch_live hD (xs := xs) (bool_and_right hA)
    have hHere : (Except.ok t' : Except FaultKind BasicBlockId) = .ok t →
        isLive b t = true := by
      intro h
      injection h with h
      exact h ▸ h0
    have hIf : ∀ {c : Bool} {x : Except FaultKind BasicBlockId},
        (x = .ok t → isLive b t = true) →
        (if c = true then .ok t' else x) = .ok t → isLive b t = true := by
      intro c x hx h
      induction c with
      | true => exact hHere h
      | false => exact hx h
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · unfold evalSwitchBranches at h
      exact hIf ih.1 (ok_check h).2
    · unfold evalBoolSwitchBranches at h
      induction hL : evalConstLit .bool (.scalar n') with
      | error k => rw [hL] at h; injection h
      | ok v =>
        rw [hL] at h
        cases v with
        | bool c =>
          induction c with
          | true => exact hIf ih.2.1 h
          | false => exact hIf ih.2.1 h
        | _ => injection h
    · unfold evalCharSwitchBranches at h
      induction hL : evalConstLit .char (.scalar n') with
      | error k => rw [hL] at h; injection h
      | ok v =>
        rw [hL] at h
        cases v with
        | char c => exact hIf ih.2.2 h
        | _ => injection h

theorem target_live {ts : SwitchTargets} {v : Val}
    (hO : (isLive b ts.otherwise &&
      ts.branches.all (fun x => isLive b x.2)) = true)
    (h : targetOf ts v = .ok t) : isLive b t = true := by
  have hD := bool_and_left hO
  have hS := switch_live (t := t) hD (bool_and_right hO)
  unfold targetOf at h
  cases v with
  | scalar sv => exact hS.1 h
  | bool c => exact hS.2.1 h
  | char c => exact hS.2.2 h
  | _ =>
    dsimp only at h
    cases hB : ts.branches with
    | nil => rw [hB] at h; injection h with h; exact h ▸ hD
    | cons x xs => rw [hB] at h; injection h

end

/-! ## Terminators -/

section
variable {p : Program} {T : List Part} {i : Nat} {q : Part} {b : Body}
  {bb : BasicBlock} {f f' : FrameState} {cs cs' : List FrameState}
  {cm : CallerMemory} {m m' : MemoryState}

theorem Stays.refl {ls : List LocalSlot} : Stays ls m m' m :=
  fun hA _ _ => hA

/-- `goto`. -/
theorem goto_sim (hT : Twins p T i q b bb [] f f' cs cs' cm m m')
    {t : BasicBlockId} (ht : bb.terminator = .goto t) :
    Goes p (genProg p T) (Paired p T) ⟨f :: cs, cm, m⟩
      ⟨f' :: cs', cm, m'⟩ := by
  have hO := hT.here.term
  rw [ht] at hO
  have hG : (genBlock T q.cs b.basicBlocks.length f.blockIdx bb).terminator =
      .goto t := by
    change genTerm T q.cs _ _ bb.terminator = _
    rw [ht]
    rfl
  exact .on (step_goto hT.here.left.term ht)
    (one_step (step_goto hT.here.right.term hG))
    (hT.jump hO hT.rel Stays.refl rfl)

/-- `switchInt`. -/
theorem switch_sim (hT : Twins p T i q b bb [] f f' cs cs' cm m m')
    (hN : NoFault p ⟨f :: cs, cm, m⟩)
    (hN' : NoFault (genProg p T) ⟨f' :: cs', cm, m'⟩) {op : Operand}
    {ts : SwitchTargets} (ht : bb.terminator = .switchInt op ts) :
    Goes p (genProg p T) (Paired p T) ⟨f :: cs, cm, m⟩
      ⟨f' :: cs', cm, m'⟩ := by
  have hO := hT.here.term
  rw [ht] at hO
  have hO : (okOp q.cs b.locals op && (isLive b ts.otherwise &&
    ts.branches.all (fun x => isLive b x.2))) = true := hO
  have hG : (genBlock T q.cs b.basicBlocks.length f.blockIdx bb).terminator =
      .switchInt (genOp q.cs op) ts := by
    change genTerm T q.cs _ _ bb.terminator = _
    rw [ht]
    rfl
  exact match switch_run hT.here.left.term ht hN,
      switch_run hT.here.right.term hG hN' with
  | ⟨v, ls₁, m₁, t, h1, h2, h3⟩, ⟨v', ls₁', m₁', t', h1', h2', h3'⟩ => by
    exact match prim_inv h1, prim_inv h1' with
    | ⟨τ, g⟩, ⟨τ', g'⟩ => by
      have hS := op_sim hT.here.classed.ok hT.rel (bool_and_left hO) g g'
      have hE := hS.2.1 _ rfl
      injection hE with hE
      subst hE
      have hE := hS.2.2.1
      subst hE
      have hE := hS.2.2.2.1
      subst hE
      rw [h2] at h2'
      injection h2' with h2'
      subst h2'
      exact .on h3 (one_step h3')
        (hT.jump (target_live (bool_and_right hO) h2) hS.2.2.2.2 Stays.refl
          rfl)

/-- `assert`. -/
theorem assert_sim (hT : Twins p T i q b bb [] f f' cs cs' cm m m')
    (hN : NoFault p ⟨f :: cs, cm, m⟩)
    (hN' : NoFault (genProg p T) ⟨f' :: cs', cm, m'⟩) {c : Operand} {e : Bool}
    {msg : AssertKind} {t : BasicBlockId} {uw : UnwindAction}
    (ht : bb.terminator = .assert c e msg t uw) :
    Goes p (genProg p T) (Paired p T) ⟨f :: cs, cm, m⟩
      ⟨f' :: cs', cm, m'⟩ := by
  have hO := hT.here.term
  rw [ht] at hO
  have hO : (okOp q.cs b.locals c && (unwindOk p.panicStrategy uw &&
    isLive b t)) = true := hO
  have hG : (genBlock T q.cs b.basicBlocks.length f.blockIdx bb).terminator =
      .assert (genOp q.cs c) e msg t uw := by
    change genTerm T q.cs _ _ bb.terminator = _
    rw [ht]
    rfl
  have hU := bool_and_left (bool_and_right hO)
  exact match assert_inv hT.here.left.term ht hN,
      assert_inv hT.here.right.term hG hN' with
  | ⟨v, ls₁, m₁, h1, h2⟩, ⟨v', ls₁', m₁', h1', h2'⟩ => by
    exact match prim_inv h1, prim_inv h1' with
    | ⟨τ, g⟩, ⟨τ', g'⟩ => by
      have hS := op_sim hT.here.classed.ok hT.rel (bool_and_left hO) g g'
      have hE := hS.2.1 _ rfl
      injection hE with hE
      injection hE with hE
      subst hE
      have hE := hS.2.2.1
      subst hE
      have hE := hS.2.2.2.1
      subst hE
      have hBad : v = e → v = !e → False := by
        intro h h'
        subst h
        induction v <;> injection h'
      exact match h2, h2' with
      | .inl ⟨_, h3⟩, .inl ⟨_, h3'⟩ => .on h3 (one_step h3')
          (hT.jump (bool_and_right (bool_and_right hO)) hS.2.2.2.2 Stays.refl
            rfl)
      | .inr ⟨_, h3⟩, .inr ⟨_, h3'⟩ => by
        refine .lost ?_ ?_
        · rw [h3]
          exact panic_lost hU _ _ hT.waits.leaves.1 _ _
        · rw [h3']
          exact panic_lost (p := genProg p T) hU _ _ hT.waits.leaves.2 _ _
      | .inl ⟨j, _⟩, .inr ⟨j', _⟩ => (hBad j j').elim
      | .inr ⟨j, _⟩, .inl ⟨j', _⟩ => (hBad j' j).elim

/-- A block that is never reached. -/
theorem unreachable_sim (hT : Twins p T i q b bb [] f f' cs cs' cm m m')
    (hN : NoFault p ⟨f :: cs, cm, m⟩) (ht : bb.terminator = .unreachable) :
    False := by
  refine hN .undefined ?_
  rw [step_plain hT.here.left.term (.inr (.inl ht))]
  unfold evalTerminatorV2
  rw [ht]
  exact attach_fault _

/-- Operands of a core operation have the same values on both sides. -/
theorem ops_sim {Rest : AllocId → Prop} {cls : List Cls}
    {tys tys' : List MirTy} {ls₁ ls₁' : List LocalSlot} {m₁ m₁' : MemoryState}
    (hC : ClsOk cls tys) : ∀ {ops : List Operand} {ls ls' : List LocalSlot}
    {m m' : MemoryState} {args args' : List (MirTy × Val)},
    ops.all (okOp cls tys) = true →
    Rel Rest cls tys tys' ls ls' m m' →
    evalArgOperandsV2 tys ls m ops = .ok (args, ls₁, m₁) →
    evalArgOperandsV2 tys' ls' m' (ops.map (genOp cls)) =
      .ok (args', ls₁', m₁') →
    m₁ = m ∧ m₁' = m' ∧ Rel Rest cls tys tys' ls₁ ls₁' m m' ∧ args' = args
  | [], ls, ls', m, m', args, args', _, hR, h, h' => by
    injection h with h
    injection h with h1 h
    injection h with h2 h3
    injection h' with h'
    injection h' with h1' h'
    injection h' with h2' h3'
    subst h1
    subst h2
    subst h1'
    subst h2'
    exact ⟨h3.symm, h3'.symm, hR, rfl⟩
  | op :: ops, ls, ls', m, m', args, args', hO, hR, h, h' => by
    exact match args_cons h, args_cons (ops := ops.map (genOp cls)) h' with
    | ⟨t, v, l, mm, rest, g1, g2, g3⟩, ⟨t', v', l', mm', rest', g1', g2',
        g3'⟩ => by
      have hS := op_sim hC hR (bool_and_left hO) g1 g1'
      have hE := hS.2.1 _ rfl
      injection hE with hE
      subst hE
      have hE := hS.1
      subst hE
      have hE := hS.2.2.1
      subst hE
      have hE := hS.2.2.2.1
      subst hE
      have ih := ops_sim hC (bool_and_right hO) hS.2.2.2.2 g2 g2'
      exact ⟨ih.1, ih.2.1, ih.2.2.1, by rw [g3, g3', ih.2.2.2]⟩

theorem okCore_free {op : CoreCallOp} (h : okCore op = true) :
    bodyFree op = true := by
  induction op <;> first | rfl | injection h

/-- Whether `okDst` accepts a place. -/
theorem okDst_inv {cls : List Cls} {dst : Place} (h : okDst cls dst = true) :
    ∃ k, dst = ⟨k, []⟩ ∧ (Trusted.MirSemantics.getElem? cls k = some .same ∨
      Trusted.MirSemantics.getElem? cls k = some .own) := by
  exact match dst, h with
  | ⟨k, []⟩, h => by
    unfold okDst at h
    dsimp only at h
    rw [nth_eq] at h
    induction hc : Trusted.MirSemantics.getElem? cls k with
    | none => rw [hc] at h; injection h
    | some c =>
      rw [hc] at h
      induction c with
      | same => exact ⟨k, rfl, .inl hc⟩
      | own => exact ⟨k, rfl, .inr hc⟩
      | _ => injection h
  | ⟨_, _ :: _⟩, h => by injection h

/-- A local that both sides write has the same type on both sides. -/
theorem Slots.dst_ty {Rest : AllocId → Prop} {cls : List Cls}
    {tys tys' : List MirTy} {ls ls' : List LocalSlot} {k : LocalId}
    (h : Slots Rest m m' cls tys tys' ls ls')
    (hc : Trusted.MirSemantics.getElem? cls k = some .same ∨
      Trusted.MirSemantics.getElem? cls k = some .own) :
    ∃ d, Trusted.MirSemantics.getElem? tys k = some d ∧
      Trusted.MirSemantics.getElem? tys' k = some d := by
  induction hc with
  | inl hc =>
    exact match h.slot hc with
    | ⟨t, t', _, _, h1, h2, _, _, h5⟩ => by
      have hE := h5.1
      subst hE
      exact ⟨t', h1, h2⟩
  | inr hc =>
    exact match h.slot hc with
    | ⟨t, t', _, _, h1, h2, _, _, h5⟩ => by
      have hE := h5.1
      subst hE
      exact ⟨t', h1, h2⟩

/-- The same core operation on both sides. -/
theorem core_sim (hT : Twins p T i q b bb [] f f' cs cs' cm m m')
    (hN : NoFault p ⟨f :: cs, cm, m⟩)
    (hN' : NoFault (genProg p T) ⟨f' :: cs', cm, m'⟩) {op : CoreCallOp}
    {ops : List Operand} {dst : Place} {t : BasicBlockId} {uw : UnwindAction}
    (hS : siteOf q.cs bb.terminator = none)
    (ht : bb.terminator = .coreCall op ops dst (some t) uw) :
    Goes p (genProg p T) (Paired p T) ⟨f :: cs, cm, m⟩
      ⟨f' :: cs', cm, m'⟩ := by
  have hO := hT.here.term
  have hG : (genBlock T q.cs b.basicBlocks.length f.blockIdx bb).terminator =
      .coreCall op (ops.map (genOp q.cs)) dst (some t) uw := by
    change genTerm T q.cs _ _ bb.terminator = _
    unfold genTerm
    rw [hS, ht]
  unfold okTerm at hO
  rw [hS, ht] at hO
  have hO : ((okCore op && ops.all (okOp q.cs b.locals)) && (okDst q.cs dst &&
    (unwindOk p.panicStrategy uw && isLive b t))) = true := hO
  have hO₂ := bool_and_right (bool_and_right hO)
  exact match okDst_inv (bool_and_left (bool_and_right hO)) with
  | ⟨k, hk, hc⟩ => by
    subst hk
    exact match hT.rel.slots.dst_ty hc with
    | ⟨d, hd, hd'⟩ => by
      exact match core_inv hT.here.left.term ht rfl hd hN,
          core_inv hT.here.right.term hG rfl hd' hN' with
      | ⟨args, ls₁, m₁, h1, h2⟩, ⟨args', ls₁', m₁', h1', h2'⟩ => by
        have hS := ops_sim hT.here.classed.ok
          (bool_and_right (bool_and_left hO)) hT.rel h1 h1'
        have hE := hS.1
        subst hE
        have hE := hS.2.1
        subst hE
        have hE := hS.2.2.2
        subst hE
        have hFree := okCore_free (bool_and_left (bool_and_left hO))
        have hV := (okBody_inv hT.here.ok).2.1
        rw [coreExec_run hFree, hV] at h2
        rw [coreExec_run hFree] at h2'
        have hV' : (genBody T i q.cs b).vtables = [] := hV
        rw [hV'] at h2'
        have hAbove : Above m₁ m₁' := fun h => hT.rel.mems.look_old h
        exact match core_agree (vt := []) (args := args') (d := d) hAbove
            (bool_and_left (bool_and_left hO))
            (fun e he => hN e (by rw [h2, he]; rfl))
            (fun e he => hN' e (by rw [h2', he]; rfl)) with
        | .inr ⟨g, g'⟩ => by
          rw [g] at h2
          rw [g'] at h2'
          refine .lost ?_ ?_
          · rw [h2]
            exact panic_lost (bool_and_left hO₂) _ _ hT.waits.leaves.1 _ _
          · rw [h2']
            exact panic_lost (p := genProg p T) (bool_and_left hO₂) _ _
              hT.waits.leaves.2 _ _
        | .inl ⟨v, g, g'⟩ => by
          rw [g] at h2
          rw [g'] at h2'
          unfold coreOut at h2 h2'
          dsimp only at h2 h2'
          induction hW : writePlaceV2 b.locals ls₁ m₁ ⟨k, []⟩ d v with
          | error e =>
            rw [hW] at h2
            exact absurd h2 (hN e)
          | ok w =>
            induction hW' : writePlaceV2 (genBody T i q.cs b).locals ls₁' m₁'
                ⟨k, []⟩ d v with
            | error e =>
              rw [hW'] at h2'
              exact absurd h2' (hN' e)
            | ok w' =>
              exact match w, w', hW, hW' with
              | (ls₂, m₂), (ls₂', m₂'), hW, hW' => by
                rw [hW] at h2
                rw [hW'] at h2'
                have hR := write_sim hT.here.classed.ok hS.2.2.1 hc hd hW hW'
                have hE := hR.2.2
                subst hE
                exact .on h2 (one_step h2') (hT.jump (bool_and_right hO₂) hR.1
                  (Stays.other hT.rel hS.2.2.1 hR.2.1) rfl)

end

end Anneal.EquivV2.Direct
