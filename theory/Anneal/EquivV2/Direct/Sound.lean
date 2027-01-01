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
public import Anneal.AutoV2.Program
public import Anneal.EquivV2.Replace
public import Anneal.EquivV2.Direct.Frames
public import Anneal.EquivV2.Direct.Lookup

public section

/-!
# `ReplacesV2` without references to locals (`Anneal.EquivV2.Direct.Sound`)

`replaces_direct` compares the programs that `genProg` makes from two programs,
instead of the programs themselves. This helps if the two bodies take references
to their locals in different places, and so allocate memory in a different
order. `genProg` itself needs no trust: the kernel checks with `okDirect` that
its result returns what the original returns.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
  Anneal.AutoV2

/-! ## Runs -/

section
variable {p p' : Program} {R : State → State → Prop} {out : Out}

/-- The end of a run is also the end of the run from each state in it. -/
theorem ends_after : ∀ {n k : Nat} {s t : State} {o : TerminalOut},
    StepsTo p n s t → Ends p k s o → ∃ k', k = k' + n ∧ Ends p k' t o
  | 0, k, _, _, _, h, hE => by
    have h : _ = _ := h
    subst h
    exact ⟨k, rfl, hE⟩
  | _ + 1, _, _, _, _, ⟨_, hu, hr⟩, hE => by
    exact match hE.next hu with
    | ⟨k₁, hk, hE₁⟩ => by
      exact match ends_after hr hE₁ with
      | ⟨k', hk', hE'⟩ => ⟨k', by rw [hk, hk']; rfl, hE'⟩

/-- A run that ends later also ends from the states before. -/
theorem ends_before : ∀ {n k : Nat} {s t : State} {o : TerminalOut},
    StepsTo p n s t → Ends p k t o → ∃ k', Ends p k' s o
  | 0, k, _, _, _, h, hE => by
    have h : _ = _ := h
    subst h
    exact ⟨k, hE⟩
  | _ + 1, _, _, _, _, ⟨u, hu, hr⟩, hE => by
    exact match ends_before hr hE with
    | ⟨k', hE'⟩ => ⟨k' + 1, u, hu, hE'⟩

/-- What two programs do in one step each. -/
@[expose] def Together (p p' : Program) (R : State → State → Prop) : Prop :=
  ∀ {s s' : State}, R s s' → SafeFrom p s → SafeFrom p' s' →
    Goes p p' R s s'

theorem lost_ends {s : State} {n : Nat} (h : Lost (evalStepV2 p s))
    (hE : Ends p n s (.returned out)) : False := by
  cases n with
  | zero => exact h.returned out hE
  | succ n => exact match hE with | ⟨t, ht, _⟩ => h.step t ht

/-- The second program returns what the first one returns. -/
theorem ends_right (hG : Together p p' R) : ∀ {n : Nat} {s s' : State},
    R s s' → SafeFrom p s → SafeFrom p' s' → Ends p n s (.returned out) →
      ∃ n', Ends p' n' s' (.returned out) := by
  have hBoth : ∀ {n : Nat} {s s' : State} {o : Out},
      evalStepV2 p s = .done (.returned o) →
      evalStepV2 p' s' = .done (.returned o) → Ends p n s (.returned out) →
        ∃ n', Ends p' n' s' (.returned out) := by
    intro n s s' o h h' hE
    have hU := Ends.unique (n := 0) (show Ends p 0 s _ from h) hE
    injection hU with hU
    subst hU
    exact ⟨0, h'⟩
  intro n
  induction n with
  | zero =>
    intro s s' hR hS hS' hE
    cases hG hR hS hS' with
    | both h h' => exact hBoth h h' hE
    | lost h _ => exact (lost_ends h hE).elim
    | on h _ _ =>
      exact match hE.next h with
      | ⟨_, hn, _⟩ => by injection hn
  | succ n ih =>
    intro s s' hR hS hS' hE
    cases hG hR hS hS' with
    | both h h' => exact hBoth h h' hE
    | lost h _ => exact (lost_ends h hE).elim
    | on h h' hR' =>
      exact match hE.next h with
      | ⟨n₁, hn, hE₁⟩ => by
        have hn := Nat.succ.inj hn
        subst hn
        exact match ih hR' (hS.next h) (safe_steps hS' h') hE₁ with
        | ⟨n₂, hE₂⟩ => ends_before h' hE₂

/-- The first program returns what the second one returns. -/
theorem ends_left (hG : Together p p' R) : ∀ {N n : Nat} {s s' : State},
    n ≤ N → R s s' → SafeFrom p s → SafeFrom p' s' →
      Ends p' n s' (.returned out) → ∃ k, Ends p k s (.returned out) := by
  intro N
  induction N with
  | zero =>
    intro n s s' hL hR hS hS' hE
    cases hG hR hS hS' with
    | both h h' =>
      have hU := Ends.unique (n := 0) (show Ends p' 0 s' _ from h') hE
      injection hU with hU
      subst hU
      exact ⟨0, h⟩
    | lost _ h' => exact (lost_ends h' hE).elim
    | on _ h' _ =>
      exact match ends_after h' hE with
      | ⟨k', hk, _⟩ => by
        subst hk
        exact absurd hL (Nat.not_succ_le_zero _)
  | succ N ih =>
    intro n s s' hL hR hS hS' hE
    cases hG hR hS hS' with
    | both h h' =>
      have hU := Ends.unique (n := 0) (show Ends p' 0 s' _ from h') hE
      injection hU with hU
      subst hU
      exact ⟨0, h⟩
    | lost _ h' => exact (lost_ends h' hE).elim
    | on h h' hR' =>
      exact match ends_after h' hE with
      | ⟨k', hk, hE'⟩ => by
        subst hk
        exact match ih (Nat.le_trans (Nat.le_add_right k' _)
            (Nat.le_of_succ_le_succ hL)) hR' (hS.next h) (safe_steps hS' h')
            hE' with
        | ⟨k₂, hE₂⟩ => ⟨k₂ + 1, _, h, hE₂⟩

end

/-! ## One step -/

section
variable {p : Program} {T : List Part}

/-- Paired states stay paired. -/
theorem paired_goes (hP : okProg p T = true) :
    Together p (genProg p T) (Paired p T) := by
  intro s s' hR hS hS'
  exact match hR with
  | ⟨i, q, b, bb, rest, f, f', cs, cs', cm, m, m', e, e', hT⟩ => by
    subst e
    subst e'
    have hN : NoFault p ⟨f :: cs, cm, m⟩ := fun k hk => hS.here k hk
    have hN' : NoFault (genProg p T) ⟨f' :: cs', cm, m'⟩ :=
      fun k hk => hS'.here k hk
    cases rest with
    | cons stmt rest =>
      have hO := hT.here.stmt
      have hPl : isPlain stmt = true := by
        cases stmt <;> first | rfl | injection hO
      have hPl' : isPlain (genStmt q.cs stmt) = true := by
        cases stmt with
        | assign dst rv =>
          unfold genStmt
          dsimp only
          cases dst.projection with
          | cons x xs => rfl
          | nil =>
            dsimp only
            cases nth q.cs dst.localId with
            | none => rfl
            | some c => cases c <;> rfl
        | _ => first | rfl | injection hO
      have hB := okBody_inv hT.here.ok
      exact match stmt_inv hT.here.left hPl hN,
          stmt_inv hT.here.right hPl' hN' with
      | ⟨s, h1, h2⟩, ⟨s', h1', h2'⟩ => by
        exact match stmt_sim (body' := genBody T i q.cs b) hB.1.ok hB.2.1
            hB.2.1 hT.rel hO h1 h1' with
        | ⟨ls₁, ls₁', m₁, m₁', e, e', hR, hK, hA⟩ => by
          subst e
          subst e'
          exact .on h2 (one_step h2') (hT.next hR hK hA)
    | nil =>
      cases hSite : siteOf q.cs bb.terminator with
      | some x =>
        cases x with
        | next j dst t => exact range_sim hT hN hS' hSite
        | entry k len op dst t uw => exact lookup_sim hT hN hS' hSite
      | none =>
        have hO := hT.here.term
        unfold okTerm at hO
        rw [hSite] at hO
        cases ht : bb.terminator with
        | goto t => exact goto_sim hT ht
        | switchInt op ts => exact switch_sim hT hN hN' ht
        | assert c e msg t uw => exact assert_sim hT hN hN' ht
        | call g ops dst t uw =>
          cases t with
          | some t => exact call_sim hP hT hN hN' ht
          | none => rw [ht] at hO; injection hO
        | coreCall op ops dst t uw =>
          cases t with
          | some t => exact core_sim hT hN hN' hSite ht
          | none => rw [ht] at hO; injection hO
        | return_ => exact return_sim hT hN hN' ht
        | unreachable => exact (unreachable_sim hT hN ht).elim
        | _ => rw [ht] at hO; injection hO

/-! ## The first states -/

/-- Whether a parameter gets the same argument in both programs. -/
@[expose] def isGiven : Cls → Bool
  | .same | .own => true
  | .ref _ | .val | .con _ => false

/-- Whether `genProg p T` returns what body `i` of `p` returns. -/
@[expose] noncomputable def okDirect (p : Program) (i : DefId)
    (T : List Part) : Bool :=
  okProg p T &&
    match nth T 0, nth p.bodies i with
    | some q, some b =>
      (Nat.beq q.id i && (((q.cs.drop 1).take b.argumentCount).all isGiven &&
        Nat.beq ((q.cs.drop 1).take b.argumentCount).length
          (paramTys b).length)) &&
        (!tyListHasRawPtrV2 (paramTys b) &&
          sameInterface b (genBody T 0 q.cs b))
    | some _, none | none, _ => false

/-- What `okDirect` says about the entry body. -/
theorem okDirect_inv {i : DefId} (h : okDirect p i T = true) :
    okProg p T = true ∧ ∃ q b, Trusted.MirSemantics.getElem? T 0 = some q ∧
      Trusted.MirSemantics.getElem? p.bodies i = some b ∧ q.id = i ∧
      ((q.cs.drop 1).take b.argumentCount).all isGiven = true ∧
      ((q.cs.drop 1).take b.argumentCount).length = (paramTys b).length ∧
      tyListHasRawPtrV2 (paramTys b) = false ∧
      SameInterfaceV2 b (genBody T 0 q.cs b) := by
  have h2 := bool_and_right h
  refine ⟨bool_and_left h, ?_⟩
  rw [nth_eq, nth_eq] at h2
  cases hq : Trusted.MirSemantics.getElem? T 0 with
  | none => rw [hq] at h2; injection h2
  | some q =>
    cases hb : Trusted.MirSemantics.getElem? p.bodies i with
    | none => rw [hq, hb] at h2; injection h2
    | some b =>
      rw [hq, hb] at h2
      have h3 := bool_and_left h2
      have h4 := bool_and_right h2
      have h5 := bool_and_right h3
      exact ⟨q, b, rfl, rfl, nat_eq_of_beq (bool_and_left h3),
        bool_and_left h5, nat_eq_of_beq (bool_and_right h5),
        bool_not_true_eq_false (bool_and_left h4),
        sameInterface_ok (bool_and_right h4)⟩

/-- Values with their types. -/
@[expose] def withTys : List MirTy → List Val → List (MirTy × Val)
  | t :: ts, v :: vs => (t, v) :: withTys ts vs
  | [], _ | _ :: _, [] => []

theorem withTys_ok : ∀ {tys : List MirTy} {vals : List Val},
    checkArgsMatchV2 vals tys = true → argValues (withTys tys vals) = vals ∧
      typedArgsMatchV2 (withTys tys vals) tys = true
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, h => by injection h
  | _ :: _, [], h => by injection h
  | t :: ts, v :: vs, h => by
    have h : (checkValV2 v t && checkArgsMatchV2 vs ts) = true := h
    have ih := withTys_ok (tys := ts) (vals := vs) (bool_and_right h)
    refine ⟨congrArg (List.cons v) ih.1, ?_⟩
    change (MirTy.beq t t && typedArgsMatchV2 (withTys ts vs) ts) = true
    rw [AutoV2.mirTy_beq_refl, ih.2]
    rfl

theorem argsRel_given {m m' : MemoryState} : ∀ {pcs : List Cls}
    {tys : List MirTy} {args : List (MirTy × Val)},
    pcs.length = tys.length → pcs.all isGiven = true →
      typedArgsMatchV2 args tys = true → ArgsRel m m' pcs args args
  | [], [], [], _, _, _ => trivial
  | [], [], _ :: _, _, _, h => by injection h
  | [], _ :: _, _, h, _, _ => by injection h
  | _ :: _, [], _, h, _, _ => by injection h
  | _ :: _, _ :: _, [], _, _, h => by injection h
  | c :: pcs, t :: ts, x :: xs, hL, hA, hT => by
    refine ⟨?_, argsRel_given (Nat.succ.inj hL) (bool_and_right hA)
      (bool_and_right (a := MirTy.beq x.1 t) hT)⟩
    have hC : isGiven c = true := bool_and_left hA
    cases c with
    | same => exact rfl
    | own => exact rfl
    | _ => injection hC

/-- Both programs start in paired states. -/
theorem paired_start {i : DefId} (hD : okDirect p i T = true) {b : Body}
    (hb : Trusted.MirSemantics.getElem? p.bodies i = some b)
    (hi : p.entryDefId = i) {q : Query} (hQ : ValidEntryArgsV2 b q)
    {s s' : State} (hs : initStateV2 p q = .ok s)
    (hs' : initStateV2 (genProg p T) q = .ok s') : Paired p T s s' := by
  subst hi
  exact match okDirect_inv hD, initState_inv hs, initState_inv hs' with
  | ⟨hP, q₀, b', hq, hb₁, hId, hG, hL, hRaw, hI⟩, ⟨b₁, h1, _, h3⟩,
      ⟨b₂, h1', _, h3'⟩ => by
    rw [hb] at h1 hb₁
    injection h1 with h1
    injection hb₁ with hb₁
    subst h1
    subst hb₁
    exact match part_body hP hq with
    | ⟨b'', g1, g2, g3⟩ => by
      rw [hId, hb] at g1
      injection g1 with g1
      subst g1
      have h1' : Trusted.MirSemantics.getElem? (genProg p T).bodies 0 = _ :=
        h1'
      rw [g3] at h1'
      injection h1' with h1'
      subst h1'
      rw [← sameParams hI.2.1] at h3'
      have hE : entryMemoryForArgsV2 q.callerMem (paramTys b) q.args =
        entryMemoryWithCaller q.callerMem := entryMemory_eq hRaw
      rw [hE] at h3 h3'
      subst h3
      subst h3'
      have hWf := entryMemory_wf hQ.1
      have hArgs := withTys_ok hQ.2.1
      have hC := okBody_inv g2
      have hSl := enter_sim (Rest := RestOf []) (T := T) (i := 0)
        (m := entryMemoryWithCaller q.callerMem)
        (m' := entryMemoryWithCaller q.callerMem) hC.1
        (argsRel_given hL hG hArgs.2) hArgs.2 (by rw [hArgs.1]; exact hQ.2.1)
        (by rw [hArgs.1]; exact hQ.2.2.1)
        (fun hA _ _ hB => absurd (hWf _ _ hA).1 (Nat.not_lt_of_ge hB))
      rw [hArgs.1] at hSl
      exact match here_start (f := ⟨p.entryDefId, 0, 0,
            initLocalsLoop b q.args 0 b.locals, none, none, none⟩)
          (f' := ⟨0, 0, 0, initLocalsLoop (genBody T 0 q₀.cs b) q.args 0
            (genBody T 0 q₀.cs b).locals, none, none, none⟩) g2 hb g3 hC.2.2.1
          rfl rfl rfl rfl rfl rfl with
      | ⟨bb, hH⟩ => ⟨0, q₀, b, bb, _, _, _, [], [], _, _, _, rfl, rfl, hH,
          ⟨hSl, ⟨fun hA => (hWf _ _ hA).1, [], [], (List.append_nil _).symm,
            Nat.le_refl _, fun _ ha => (by cases ha), fun _ ha => by cases ha⟩,
              fun ha => ha.elim⟩,
          trivial, fun a ha => match find_of_mem ha with
            | ⟨a', hA⟩ => (hWf _ _ hA).1⟩

end

/-! ## Replacement -/

/-- Whether `g` in `new` may replace `f` in `old`, if the programs made from
`T₁` and `T₂` return the same. -/
@[expose] noncomputable def directReplaces (old : Program) (f : String)
    (T₁ : List Part) (new : Program) (g : String) (T₂ : List Part) : Bool :=
  (!usesX86Detection old && !usesX86Detection new) &&
    match findBody f old.bodies 0, findBody g new.bodies 0 with
    | some (i, a), some (j, b) =>
      (sameCalls a b && (programHasNoFmtWriteStr old &&
        (programHasNoFmtWriteStr new &&
          (comparable old && comparable new)))) &&
        ((okDirect old i T₁ && programHasNoFmtWriteStr (genProg old T₁)) &&
          (okDirect new j T₂ && programHasNoFmtWriteStr (genProg new T₂)))
    | some _, none | none, _ => false

/-- `g` in `new` can replace `f` in `old`, if the programs made from `T₁` and
`T₂` have no undefined behavior and return the same. -/
theorem replaces_direct {old new : Program} {f g : String} {T₁ T₂ : List Part}
    (hOld : ∀ {i : DefId} {a : Body},
      Trusted.MirSemantics.getElem? old.bodies i = some a →
      stringBeq a.identity f = true → BodyVerifiedV2 old i a (fun _ => True))
    (hNew : ∀ {j : DefId} {b : Body},
      Trusted.MirSemantics.getElem? new.bodies j = some b →
      stringBeq b.identity g = true → BodyVerifiedV2 new j b (fun _ => True))
    (hOld' : ∀ {a : Body},
      Trusted.MirSemantics.getElem? (genProg old T₁).bodies 0 = some a →
        BodyVerifiedV2 (genProg old T₁) 0 a (fun _ => True))
    (hNew' : ∀ {b : Body},
      Trusted.MirSemantics.getElem? (genProg new T₂).bodies 0 = some b →
        BodyVerifiedV2 (genProg new T₂) 0 b (fun _ => True))
    (hBuild : SameBuildV2 old new)
    (h : directReplaces old f T₁ new g T₂ = true)
    (hSame : autoSame (genProg old T₁) (genProg new T₂) 0 0 = true) :
    ReplacesV2 old f new g := by
  unfold directReplaces at h
  refine replaces_of_onMachine (bool_and_left h) ?_
  have h := bool_and_right h
  cases hf : findBody f old.bodies 0 with
  | none => rw [hf] at h; injection h
  | some r =>
  cases hg : findBody g new.bodies 0 with
  | none => rw [hf, hg] at h; injection h
  | some r' =>
  exact match r, r', hf, hg with
  | (i, a), (j, b), hf, hg => by
    rw [hf, hg] at h
    have h1 := bool_and_left h
    have h2 := bool_and_right h
    have hC := sameCalls_ok (bool_and_left h1)
    have hI := hC.1
    have h3 := bool_and_right h1
    have h4 := bool_and_right h3
    have h5 := bool_and_right h4
    have hD₁ := bool_and_left (bool_and_left h2)
    have hD₂ := bool_and_left (bool_and_right h2)
    exact match findBody_ok hf, findBody_ok hg with
    | ⟨hNf, i', hi, ha⟩, ⟨hNg, j', hj, hb⟩ => by
      rw [Nat.zero_add] at hi hj
      subst hi
      subst hj
      have hSafe₁ := hOld ha hNf
      have hSafe₂ := hNew hb hNg
      refine ⟨hBuild, bool_and_left (bool_and_left h5),
        bool_and_left (bool_and_right h5), bool_and_right (bool_and_left h5),
        bool_and_right (bool_and_right h5), i, a, j, b, hNf, hNg, hI,
        alwaysSafe_of_verified hSafe₁ hC.2.1,
        alwaysSafe_of_verified hSafe₂ hC.2.2, fun q out hq hB => ?_⟩
      have hqb := validArgs_same hI hq
      have hWf₁ : WellFormedV2 (entryProgForBody old i) q :=
        hSafe₁.2.2 q hq (fun _ => trivial)
      have hWf₂ : WellFormedV2 (entryProgForBody new j) q :=
        hSafe₂.2.2 q hqb (fun _ => trivial)
      have hF₁ : programHasNoFmtWriteStr (entryProgForBody old i) = true :=
        bool_and_left h3
      have hF₂ : programHasNoFmtWriteStr (entryProgForBody new j) = true :=
        bool_and_left h4
      have hF₁' := bool_and_right (bool_and_left h2)
      have hF₂' := bool_and_right (bool_and_right h2)
      exact match okDirect_inv hD₁, okDirect_inv hD₂ with
      | ⟨hP₁, q₁, a', hq₁, ha', hId₁, _, _, _, hI₁⟩,
          ⟨hP₂, q₂, b', hq₂, hb', hId₂, _, _, _, hI₂⟩ => by
        rw [ha] at ha'
        rw [hb] at hb'
        injection ha' with ha'
        injection hb' with hb'
        subst ha'
        subst hb'
        exact match part_body hP₁ hq₁, part_body hP₂ hq₂ with
        | ⟨a₁, u1, _, u3⟩, ⟨b₁, v1, _, v3⟩ => by
          rw [hId₁, ha] at u1
          rw [hId₂, hb] at v1
          injection u1 with u1
          injection v1 with v1
          subst u1
          subst v1
          have hqa' := validArgs_same hI₁ hq
          have hqb' := validArgs_same hI₂ hqb
          have hWf₁' : WellFormedV2 (genProg old T₁) q :=
            (hOld' u3).2.2 q hqa' (fun _ => trivial)
          have hWf₂' : WellFormedV2 (genProg new T₂) q :=
            (hNew' v3).2.2 q hqb' (fun _ => trivial)
          have hPar := (sameParams hI₁.2.1).symm.trans
            ((sameParams hI.2.1).trans (sameParams hI₂.2.1))
          exact match autoSame_valid hSame, hWf₁.1, hWf₂.1, hWf₁'.1,
              hWf₂'.1 with
          | ⟨C, hHas, hValid⟩, ⟨s₁, hs₁, _⟩, ⟨s₂, hs₂, _⟩, ⟨s₁', hs₁', _⟩,
              ⟨s₂', hs₂', _⟩ => by
            have hS₁ := safeFrom_of_wellFormed hF₁ hs₁ hWf₁
            have hS₂ := safeFrom_of_wellFormed hF₂ hs₂ hWf₂
            have hS₁' := safeFrom_of_wellFormed hF₁' hs₁' hWf₁'
            have hS₂' := safeFrom_of_wellFormed hF₂' hs₂' hWf₂'
            exact match ends_of_behavior hF₁ hs₁ hB with
            | ⟨n, hEnd⟩ => by
              exact match ends_right
                  (paired_goes (p := entryProgForBody old i) hP₁)
                  (paired_start (p := entryProgForBody old i) hD₁ ha rfl hq hs₁
                    hs₁') hS₁ hS₁' hEnd with
              | ⟨n₁, hEnd₁⟩ => by
                exact match ends_same (p₁ := genProg old T₁)
                    (p₂ := genProg new T₂) u3 v3 hPar hHas hValid hqa' hs₁' hs₂'
                    hS₂' hEnd₁ with
                | ⟨n₂, hEnd₂⟩ => by
                  exact match ends_left
                      (paired_goes (p := entryProgForBody new j) hP₂)
                      (Nat.le_refl n₂)
                      (paired_start (p := entryProgForBody new j) hD₂ hb rfl hqb
                        hs₂ hs₂') hS₂ hS₂' hEnd₂ with
                  | ⟨n₃, hEnd₃⟩ => alwaysReturns_of_ends hF₂ hs₂ hWf₂ hEnd₃

end Anneal.EquivV2.Direct
