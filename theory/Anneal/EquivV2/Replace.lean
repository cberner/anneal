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
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Program
public import Anneal.EquivV2.Infer
public import Anneal.EquivV2.Run
public import Anneal.EquivV2.Given
public import Anneal.EquivV2.Sound
public import Anneal.EquivV2.Traced

public section

/-!
# `ReplacesV2` from a check (`Anneal.EquivV2.Replace`)

`replaces_auto` proves that one function can replace another one. The kernel
evaluates `autoReplaces`, which finds and checks a certificate.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

/-- The first state of an execution. -/
theorem initState_inv {p : Program} {q : Query} {s : State}
    (h : initStateV2 p q = .ok s) :
    ∃ body, Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body ∧
      checkArgsMatchV2 q.args (AutoV2.paramTys body) = true ∧
      s = ⟨[⟨p.entryDefId, 0, 0, initLocalsLoop body q.args 0 body.locals,
        none, none, none⟩], q.callerMem,
        entryMemoryForArgsV2 q.callerMem (AutoV2.paramTys body) q.args⟩ := by
  unfold initStateV2 at h
  cases h1 : !Nat.beq p.pointerWidthBits 64 ||
      !Nat.beq p.mirProfileVersion 2 with
  | true => rw [h1] at h; injection h
  | false =>
  rw [h1] at h
  cases h2 : !validCallerMemory q.callerMem with
  | true => rw [h2] at h; injection h
  | false =>
  rw [h2] at h
  cases h3 : Trusted.MirSemantics.getElem? p.bodies p.entryDefId with
  | none => rw [h3] at h; injection h
  | some body =>
  rw [h3] at h
  dsimp only at h
  have hIf : ∀ {b : Bool} {x : Except FaultKind State},
      (if false = true then .error .unsupported
        else if false = true then .error .unsupported
        else if b = true then .error .unsupported else x) = .ok s →
        x = .ok s := by
    intro b x h
    cases b with
    | true => injection h
    | false => exact h
  have hNext : ∀ {b : Bool} {k : FaultKind} {x : Except FaultKind State},
      (if b = true then .error k else x) = .ok s → b = false ∧ x = .ok s := by
    intro b k x h
    cases b with
    | true => injection h
    | false => exact ⟨rfl, h⟩
  have h4 := hIf h
  have h5 := (hNext h4).2
  have h6 := (hNext h5).2
  have h7 := (hNext h6).2
  have h8 := (hNext h7).2
  have h9 := (hNext h8).2
  have h10 := (hNext h9).2
  have h11 := (hNext h10).2
  have h12 := hNext h11
  have h13 := (hNext h12.2).2
  injection h13 with h13
  exact ⟨body, rfl, bool_not_false_eq_true h12.1, h13.symm⟩

/-- A body of a program and its position, by name. -/
@[expose] noncomputable def findBody (f : String) :
    List Body → DefId → Option (DefId × Body)
  | [], _ => none
  | b :: bs, i =>
    match stringBeq b.identity f with
    | true => some (i, b)
    | false => findBody f bs (i + 1)

theorem findBody_ok {f : String} : ∀ {bs : List Body} {k i : DefId}
    {b : Body}, findBody f bs k = some (i, b) →
      stringBeq b.identity f = true ∧
        ∃ j, i = k + j ∧ Trusted.MirSemantics.getElem? bs j = some b
  | [], _, _, _, h => by injection h
  | b' :: bs, k, i, b, h => by
    unfold findBody at h
    cases hs : stringBeq b'.identity f with
    | true =>
      rw [hs] at h
      injection h with h
      injection h with h1 h2
      subst h1
      subst h2
      exact ⟨hs, 0, rfl, rfl⟩
    | false =>
      rw [hs] at h
      exact match findBody_ok h with
      | ⟨h1, j, h2, h3⟩ =>
        ⟨h1, j + 1, h2.trans (Nat.add_right_comm k 1 j), h3⟩

/-- Whether callers of `a` can call `b` (`SameInterfaceV2`). -/
@[expose] noncomputable def sameInterface (a b : Body) : Bool :=
  Nat.beq a.argumentCount b.argumentCount &&
    (listEq MirTy.beq (a.locals.take (a.argumentCount + 1))
        (b.locals.take (b.argumentCount + 1)) &&
      (!tyListHasDynV2 (a.locals.take (a.argumentCount + 1)) &&
        (!tyListHasIncomparableV2 (a.locals.take (a.argumentCount + 1)) &&
          ((match a.abi, b.abi with
            | .rust, .rust => true
            | .c u, .c u' => boolEq u u'
            | .system u, .system u' => boolEq u u'
            | _, _ => false) &&
            coversX86 a.targetFeature b.targetFeature))))

theorem sameInterface_ok {a b : Body} (h : sameInterface a b = true) :
    SameInterfaceV2 a b := by
  have h2 := bool_and_right h
  have h3 := bool_and_right h2
  have hF := bool_and_right h3
  have h4 := bool_and_right hF
  refine ⟨nat_eq_of_beq (bool_and_left h),
    listEq_sound (fun h => AutoV2.mirTy_beq_sound _ _ h) (bool_and_left h2),
    bool_not_true_eq_false (bool_and_left h3),
    bool_not_true_eq_false (bool_and_left hF), ?_, bool_and_right h4⟩
  have h5 := bool_and_left h4
  cases ha : a.abi with
  | rust =>
    cases hb : b.abi with
    | rust => rfl
    | _ => rw [ha, hb] at h5; injection h5
  | c u =>
    cases hb : b.abi with
    | c u' => rw [ha, hb] at h5; rw [boolEq_sound h5]
    | _ => rw [ha, hb] at h5; injection h5
  | system u =>
    cases hb : b.abi with
    | system u' => rw [ha, hb] at h5; rw [boolEq_sound h5]
    | _ => rw [ha, hb] at h5; injection h5

/-- Whether callers of `a` can call `b` (`SameInterfaceV2`), and neither can
store a reference in the memory of its caller. -/
@[expose] noncomputable def sameCalls (a b : Body) : Bool :=
  sameInterface a b && !bodyStoresRefsV2 a

theorem sameCalls_ok {a b : Body} (h : sameCalls a b = true) :
    SameInterfaceV2 a b ∧
      bodyStoresRefsV2 a = false ∧ bodyStoresRefsV2 b = false := by
  have hI := sameInterface_ok (bool_and_left h)
  have hA : tyListStoresRefsV2 (AutoV2.paramTys a) = false :=
    bool_not_true_eq_false (bool_and_right h)
  refine ⟨hI, hA, ?_⟩
  change tyListStoresRefsV2 (AutoV2.paramTys b) = false
  rw [← sameParams hI.2.1]
  exact hA

/-- `AlwaysSafeV2` asks no more than `BodyVerifiedV2` of a function that cannot
store a reference in the memory of its caller. -/
theorem alwaysSafe_of_verified {p : Program} {i : DefId} {body : Body}
    (h : BodyVerifiedV2 p i body (fun _ => True))
    (hStore : bodyStoresRefsV2 body = false) : AlwaysSafeV2 p i body :=
  ⟨h, fun hs => Bool.noConfusion (hStore.symm.trans hs)⟩

theorem validArgs_same {a b : Body} (h : SameInterfaceV2 a b) {q : Query}
    (hq : ValidEntryArgsV2 a q) : ValidEntryArgsV2 b q := by
  have hP := sameParams h.2.1
  have hDyn : tyListHasDynV2 (AutoV2.paramTys a) = false := by
    have hT : ∀ (xs : List MirTy) (n : Nat),
        tyListHasDynV2 (xs.take (n + 1)) = false →
          tyListHasDynV2 ((xs.drop 1).take n) = false := by
      intro xs n hx
      cases xs with
      | nil => cases n <;> rfl
      | cons x xs => exact (bool_or_eq_false hx).2
    exact hT _ _ h.2.2.1
  unfold ValidEntryArgsV2 at hq
  unfold ValidEntryArgsV2
  change _ ∧ checkArgsMatchV2 q.args (AutoV2.paramTys a) = true ∧
    refsValidInMemList _ (AutoV2.paramTys a) _ = true ∧
    spansPairwiseDisjoint (valueAccessSpansList _ (AutoV2.paramTys a) _) =
      true ∧ iteratorSlicesOkV2 _ (AutoV2.paramTys a) _
        (if !tyListHasDynV2 (AutoV2.paramTys a) then
          ownedTreeOkV2 _ (AutoV2.paramTys a) _ = true else _) at hq
  change _ ∧ checkArgsMatchV2 q.args (AutoV2.paramTys b) = true ∧
    refsValidInMemList _ (AutoV2.paramTys b) _ = true ∧
    spansPairwiseDisjoint (valueAccessSpansList _ (AutoV2.paramTys b) _) =
      true ∧ iteratorSlicesOkV2 _ (AutoV2.paramTys b) _
        (if !tyListHasDynV2 (AutoV2.paramTys b) then
          ownedTreeOkV2 _ (AutoV2.paramTys b) _ = true else _)
  rw [hDyn] at hq
  rw [← hP, hDyn]
  exact hq

/-- If `F` changes no entry of a list without `d`, then neither does
`List.map F`. -/
theorem map_eq_of_any {α : Type} {d : α → Bool} {F : α → α}
    (hF : ∀ x, d x = false → F x = x) :
    ∀ {xs : List α}, xs.any d = false → xs.map F = xs := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    have hx := bool_or_eq_false (show (d x || xs.any d) = false from h)
    change F x :: xs.map F = x :: xs
    rw [hF x hx.1, ih hx.2]

/-- A program that does not ask for the CPU features of the machine is the same
on every machine. -/
theorem onX86Machine_eq {p : Program} (h : usesX86Detection p = false)
    (has : X86Feature → Bool) : onX86Machine p has = p := by
  unfold usesX86Detection at h
  refine congrArg (fun bs => { p with bodies := bs })
    (map_eq_of_any (fun b hb => ?_) h)
  refine congrArg (fun bbs => { b with basicBlocks := bbs })
    (map_eq_of_any (fun bb hbb => ?_) hb)
  revert hbb
  cases hT : bb.terminator with
  | coreCall op args dst target unwind =>
    cases op with
    | x86Detect f yes => intro h; injection h
    | _ => intro _; rfl
  | _ => intro _; rfl

/-- `ReplacesV2` for programs that do not ask for the CPU features of the
machine. -/
theorem replaces_of_onMachine {old new : Program} {f g : String}
    (h : (!usesX86Detection old && !usesX86Detection new) = true)
    (hOn : ReplacesOnMachineV2 old f new g) : ReplacesV2 old f new g := by
  have hNot : ∀ {b : Bool}, (!b) = true → b = false := by
    intro b h
    cases b with
    | false => rfl
    | true => injection h
  intro has
  rw [onX86Machine_eq (hNot (bool_and_left h)),
    onX86Machine_eq (hNot (bool_and_right h))]
  exact hOn

/-- Whether `g` in `new` is found to replace `f` in `old`. This does not include
that both are safe, or that the programs come from the same build. -/
@[expose] noncomputable def autoReplaces (old : Program) (f : String)
    (new : Program) (g : String) : Bool :=
  (!usesX86Detection old && !usesX86Detection new) &&
    match findBody f old.bodies 0, findBody g new.bodies 0 with
    | some (i, a), some (j, b) =>
      sameCalls a b && (programHasNoFmtWriteStr old &&
        (programHasNoFmtWriteStr new &&
          (bodiesHaveUniqueIdentities old.bodies &&
            (bodiesHaveUniqueIdentities new.bodies && autoSame old new i j))))
    | _, _ => false

/-- If a certificate relates the entry bodies of two programs, then the second
program returns what the first one returns. -/
theorem ends_same {p₁ p₂ : Program} {a b : Body} {C : List PairCert}
    (ha : Trusted.MirSemantics.getElem? p₁.bodies p₁.entryDefId = some a)
    (hb : Trusted.MirSemantics.getElem? p₂.bodies p₂.entryDefId = some b)
    (hP : AutoV2.paramTys a = AutoV2.paramTys b)
    (hHas : hasPair true p₁.entryDefId p₂.entryDefId C = true)
    (hValid : Valid ⟨p₁, p₂, C⟩) {q : Query}
    (hq : ValidEntryArgsV2 a q) {s₁ s₂ : State}
    (hs₁ : initStateV2 p₁ q = .ok s₁) (hs₂ : initStateV2 p₂ q = .ok s₂)
    (hSafe : SafeFrom p₂ s₂) {n : Nat} {out : Out}
    (hEnd : Ends p₁ n s₁ (.returned out)) :
    ∃ n', Ends p₂ n' s₂ (.returned out) := by
  exact match initState_inv hs₁, initState_inv hs₂, hValid hHas with
  | ⟨a', ha', hCheck, he₁⟩, ⟨b', hb', _, he₂⟩,
      ⟨c, a2, b2, _, hl, hr, hPair⟩ => by
    rw [ha] at ha'
    rw [hb] at hb'
    injection ha' with ha'
    injection hb' with hb'
    subst ha'
    subst hb'
    have hl' : Trusted.MirSemantics.getElem? p₁.bodies c.left = some a2 :=
      hPair.left
    have hr' : Trusted.MirSemantics.getElem? p₂.bodies c.right = some b2 :=
      hPair.right
    rw [hl, ha] at hl'
    rw [hr, hb] at hr'
    injection hl' with hl'
    injection hr' with hr'
    subst hl'
    subst hr'
    rw [← hP] at he₂
    subst he₁
    subst he₂
    exact match hPair.entry with
    | ⟨es, σ₁, σ₂, hSync, hExp⟩ => by
      exact match entrySync_ok (vt := [])
          (m := entryMemoryForArgsV2 q.callerMem (AutoV2.paramTys a) q.args)
            hSync hCheck (fun _ => entry_known hq.1 hq.2.2.1) with
      | ⟨ρ, hT, hTr₁, hTr₂⟩ =>
        (good_all hValid n true).explored hExp (ρ := ρ)
          (f₁ := ⟨p₁.entryDefId, 0, 0, initLocalsLoop a q.args 0 a.locals,
            none, none, none⟩)
          (f₂ := ⟨p₂.entryDefId, 0, 0, initLocalsLoop b q.args 0 b.locals,
            none, none, none⟩) (cs₁ := []) (cs₂ := [])
          (Linked.start hPair hT ⟨ha, rfl, rfl, hTr₁⟩ ⟨hb, rfl, rfl, hTr₂⟩
            trivial) hEnd hSafe

/-- `g` in `new` can replace `f` in `old`, if both have no undefined behavior
for any valid argument. Prove `h` with `by decide +kernel`. -/
theorem replaces_of_safe {old new : Program} {f g : String}
    (hOld : ∀ {i : DefId} {a : Body},
      Trusted.MirSemantics.getElem? old.bodies i = some a →
      stringBeq a.identity f = true → BodyVerifiedV2 old i a (fun _ => True))
    (hNew : ∀ {j : DefId} {b : Body},
      Trusted.MirSemantics.getElem? new.bodies j = some b →
      stringBeq b.identity g = true → BodyVerifiedV2 new j b (fun _ => True))
    (hBuild : SameBuildV2 old new) (h : autoReplaces old f new g = true) :
    ReplacesV2 old f new g := by
  unfold autoReplaces at h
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
    dsimp only at h
    have hC := sameCalls_ok (bool_and_left h)
    have hI := hC.1
    have h2 := bool_and_right h
    have h3 := bool_and_right h2
    have h4 := bool_and_right h3
    have h5 := bool_and_right h4
    have hSame := bool_and_right h5
    exact match findBody_ok hf, findBody_ok hg with
    | ⟨hNf, i', hi, ha⟩, ⟨hNg, j', hj, hb⟩ => by
      rw [Nat.zero_add] at hi hj
      subst hi
      subst hj
      have hSafe₁ := hOld ha hNf
      have hSafe₂ := hNew hb hNg
      refine ⟨hBuild, bool_and_left h4, bool_and_left h5, i, a, j, b, hNf, hNg,
        hI, alwaysSafe_of_verified hSafe₁ hC.2.1,
        alwaysSafe_of_verified hSafe₂ hC.2.2, fun q out hq hB => ?_⟩
      have hWf₁ : WellFormedV2 (entryProgForBody old i) q :=
        hSafe₁.2.2 q hq (fun _ => trivial)
      have hWf₂ : WellFormedV2 (entryProgForBody new j) q :=
        hSafe₂.2.2 q (validArgs_same hI hq) (fun _ => trivial)
      have hF₁ : programHasNoFmtWriteStr (entryProgForBody old i) = true :=
        bool_and_left h2
      have hF₂ : programHasNoFmtWriteStr (entryProgForBody new j) = true :=
        bool_and_left h3
      exact match autoSame_valid hSame, hWf₁.1, hWf₂.1 with
      | ⟨C, hHas, hValid⟩, ⟨s₁, hs₁, _⟩, ⟨s₂, hs₂, _⟩ => by
        exact match ends_of_behavior hF₁ hs₁ hB with
        | ⟨n, hEnd⟩ => by
          exact match ends_same (p₁ := entryProgForBody old i)
              (p₂ := entryProgForBody new j) ha hb (sameParams hI.2.1) hHas
              (hValid.entry i j) hq hs₁ hs₂
              (safeFrom_of_wellFormed hF₂ hs₂ hWf₂) hEnd with
          | ⟨n', hEnd'⟩ => alwaysReturns_of_ends hF₂ hs₂ hWf₂ hEnd'

/-- `g` in `new` can replace `f` in `old`. Prove the hypotheses `hOld`, `hNew`
and `h` with `by decide +kernel`, and `hBuild` with `⟨rfl, rfl, rfl, rfl⟩`. -/
theorem replaces_auto {old new : Program} {f g : String}
    (hOld : AutoV2.autoProgram old = true)
    (hNew : AutoV2.autoProgram new = true) (hBuild : SameBuildV2 old new)
    (h : autoReplaces old f new g = true) : ReplacesV2 old f new g :=
  replaces_of_safe (fun ha _ => AutoV2.bodies_auto hOld ha _)
    (fun hb _ => AutoV2.bodies_auto hNew hb _) hBuild h

end Anneal.EquivV2
