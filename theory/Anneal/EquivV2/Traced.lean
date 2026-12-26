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
public import Anneal.AutoV2.Lists
public import Anneal.EquivV2.Infer
public import Anneal.EquivV2.Stack

public section

/-!
# The reports are true (`Anneal.EquivV2.Traced`)

If `autoSame` holds, then it found a valid certificate (`autoSame_valid`). The
proof does not need that `certifyPair` finds the best descriptions, only that
the ends in its report come from `explore`.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The ends of all paths from this description are right, if it has them. -/
@[expose] def Found.Ok (B : Both) (f : Found) : Prop :=
  ∀ as, f.ends = some as → ∃ fuel, endsFrom B fuel f.sync = some as

/-- What a report says about the bodies `a` and `b` is true. -/
structure Traced (p₁ p₂ : Program) (R : Report) (a b : Body) : Prop where
  left : Trusted.MirSemantics.getElem? p₁.bodies R.cert.left = some a
  right : Trusted.MirSemantics.getElem? p₂.bodies R.cert.right = some b
  noVt₁ : a.vtables = []
  noVt₂ : b.vtables = []
  entry : ∃ fuel es σ₁ σ₂, entrySync R.cert.top a b = some (es, σ₁, σ₂) ∧
    explore (bothOf ⟨p₁, p₂, []⟩ R.cert a b) fuel true false es
      ⟨[], .enter 0 σ₁⟩ ⟨[], .enter 0 σ₂⟩ = some R.start
  syncs : R.cert.syncs = R.found.map (fun f => f.sync)
  found : ∀ f, f ∈ R.found → f.Ok (bothOf ⟨p₁, p₂, []⟩ R.cert a b)

section
variable {B : Both}

theorem addSync_ok {s : Sync} : ∀ {fs : List Found},
    (∀ f, f ∈ fs → f.Ok B) → ∀ f, f ∈ addSync s fs → f.Ok B
  | [], _, f, hf => by
    cases hf with
    | head => exact fun _ h => by injection h
    | tail _ hf => cases hf
  | g :: fs, h, f, hf => by
    have hTail := fun f hf => h f (.tail _ hf)
    unfold addSync at hf
    cases hb : (Nat.beq g.sync.left s.left && Nat.beq g.sync.right s.right) &&
        (sameShape g.sync.es s.es g.sync.σ₁ s.σ₁ &&
          sameShape g.sync.es s.es g.sync.σ₂ s.σ₂) with
    | true =>
      rw [hb] at hf
      dsimp only at hf
      cases hc : covers g.sync s.es s.σ₁ s.σ₂ with
      | true => rw [hc] at hf; exact h f hf
      | false =>
        rw [hc] at hf
        cases hf with
        | head => exact fun _ h => by injection h
        | tail _ hf => exact hTail f hf
    | false =>
      rw [hb] at hf
      cases hf with
      | head => exact h g (.head _)
      | tail _ hf => exact addSync_ok hTail f hf

theorem addAll_ok : ∀ {as : List Arrival} {fs : List Found}
    {cs : List (DefId × DefId)}, (∀ f, f ∈ fs → f.Ok B) →
      ∀ f, f ∈ (addAll as fs cs).1 → f.Ok B
  | [], _, _, h => h
  | .sync _ :: as, _, _, h => addAll_ok (as := as) (addSync_ok h)
  | .callee _ _ :: as, _, _, h => addAll_ok (as := as) h

theorem setEnds_ok {s : Sync} {as : List Arrival} {fuel : Nat}
    (hE : endsFrom B fuel s = some as) : ∀ {fs : List Found},
    nextSync fs = some s → (∀ f, f ∈ fs → f.Ok B) →
      ∀ f, f ∈ setEnds as fs → f.Ok B
  | [], hN, _, _, _ => by injection hN
  | g :: fs, hN, h, f, hf => by
    have hTail := fun f hf => h f (.tail _ hf)
    unfold setEnds at hf
    unfold nextSync at hN
    cases hg : g.ends with
    | none =>
      rw [hg] at hf hN
      injection hN with hN
      cases hf with
      | head =>
        intro as' h'
        injection h' with h'
        subst h'
        exact ⟨fuel, hN ▸ hE⟩
      | tail _ hf => exact hTail f hf
    | some as' =>
      rw [hg] at hf hN
      cases hf with
      | head => exact h g (.head _)
      | tail _ hf => exact setEnds_ok hE hN hTail f hf

theorem settle_ok {depth : Nat} : ∀ {fuel : Nat} {fs fs' : List Found}
    {cs cs' : List (DefId × DefId)}, (∀ f, f ∈ fs → f.Ok B) →
      settle B depth fuel fs cs = some (fs', cs') → ∀ f, f ∈ fs' → f.Ok B
  | 0, _, _, _, _, _, h => by injection h
  | fuel + 1, fs, fs', cs, cs', hF, h => by
    unfold settle at h
    cases hN : nextSync fs with
    | none =>
      rw [hN] at h
      injection h with h
      injection h with h _
      subst h
      exact hF
    | some s =>
      rw [hN] at h
      dsimp only at h
      cases hE : endsFrom B depth s with
      | none => rw [hE] at h; injection h
      | some as =>
        rw [hE] at h
        exact settle_ok (addAll_ok (setEnds_ok hE hN hF)) h

end

section
variable {p₁ p₂ : Program}

theorem certifyPair_ok {top alone : Bool} {depth : Nat} {l r : DefId}
    {R : Report} {cs : List (DefId × DefId)}
    (h : certifyPair top p₁ p₂ alone depth l r = some (R, cs)) :
    ∃ a b, Traced p₁ p₂ R a b := by
  have hNil : ∀ {α : Type} {xs : List α}, xs.isEmpty = true → xs = [] := by
    intro α xs h
    cases xs with
    | nil => rfl
    | cons x xs => injection h
  unfold certifyPair at h
  cases ha : Trusted.MirSemantics.getElem? p₁.bodies l with
  | none => rw [ha] at h; injection h
  | some a =>
    cases hb : Trusted.MirSemantics.getElem? p₂.bodies r with
    | none => rw [ha, hb] at h; injection h
    | some b =>
      rw [ha, hb] at h
      dsimp only at h
      cases hV : a.vtables.isEmpty && b.vtables.isEmpty with
      | false => rw [hV] at h; injection h
      | true =>
        cases hS : entrySync top a b with
        | none => rw [hV, hS] at h; injection h
        | some q =>
          exact match q, hS with
          | (es, σ₁, σ₂), hS => by
            rw [hV, hS] at h
            dsimp only at h
            cases hE : explore ⟨p₁.panicStrategy, p₂.panicStrategy, p₁.bodies,
                p₂.bodies, a, b, joins a, joins b, loopHeads a, loopHeads b,
                alone⟩ depth true false es ⟨[], .enter 0 σ₁⟩
                  ⟨[], .enter 0 σ₂⟩ with
            | none => rw [hE] at h; injection h
            | some as =>
              rw [hE] at h
              dsimp only at h
              cases hT : settle ⟨p₁.panicStrategy, p₂.panicStrategy, p₁.bodies,
                  p₂.bodies, a, b, joins a, joins b, loopHeads a, loopHeads b,
                  alone⟩ depth 200 (addAll as [] []).1
                    (addAll as [] []).2 with
              | none => rw [hT] at h; injection h
              | some q =>
                exact match q, hT with
                | (fs, cs'), hT => by
                  rw [hT] at h
                  injection h with h
                  injection h with h _
                  subst h
                  exact ⟨a, b, ha, hb, hNil (bool_and_left hV),
                    hNil (bool_and_right hV), ⟨depth, es, σ₁, σ₂, hS, hE⟩, rfl,
                    settle_ok (addAll_ok fun _ hf => by cases hf) hT⟩

theorem certifyAll_ok {alone : Bool} {depth : Nat} : ∀ {fuel : Nat}
    {todo : List (DefId × DefId)} {Rs Rs' : List Report},
    (∀ R, R ∈ Rs → ∃ a b, Traced p₁ p₂ R a b) →
      certifyAll p₁ p₂ alone depth fuel todo Rs = some Rs' →
        ∀ R, R ∈ Rs' → ∃ a b, Traced p₁ p₂ R a b
  | 0, _, _, _, _, h => by injection h
  | _ + 1, [], _, _, hR, h => by
    injection h with h
    subst h
    exact hR
  | fuel + 1, (l, r) :: todo, Rs, Rs', hR, h => by
    unfold certifyAll at h
    cases hP : hasPair false l r (certs Rs) with
    | true => rw [hP] at h; exact certifyAll_ok hR h
    | false =>
      rw [hP] at h
      dsimp only at h
      cases hC : certifyPair false p₁ p₂ alone depth l r with
      | none => rw [hC] at h; injection h
      | some q =>
        exact match q, hC with
        | (R, cs), hC => by
          rw [hC] at h
          refine certifyAll_ok (fun R' hR' => ?_) h
          cases hR' with
          | head => exact certifyPair_ok hC
          | tail _ hR' => exact hR R' hR'

/-- Reports whose paths end where the certificates allow it make up a valid
certificate. -/
theorem reports_valid {Rs : List Report}
    (hR : ∀ R, R ∈ Rs → ∃ a b, Traced p₁ p₂ R a b)
    (h : Rs.all (reportOk (certs Rs)) = true) : Valid ⟨p₁, p₂, certs Rs⟩ := by
  have hMem : ∀ {Rs' : List Report} {top : Bool} {l r : DefId},
      hasPair top l r (certs Rs') = true → ∃ R, R ∈ Rs' ∧ R.cert.top = top ∧
        R.cert.left = l ∧ R.cert.right = r := by
    intro Rs' top l r
    induction Rs' with
    | nil => intro h; injection h
    | cons R Rs' ih =>
      intro h
      change hasPair top l r (R.cert :: certs Rs') = true at h
      unfold hasPair at h
      cases hb : boolEq R.cert.top top &&
          (Nat.beq R.cert.left l && Nat.beq R.cert.right r) with
      | true =>
        have hb' := bool_and_right hb
        exact ⟨R, .head _, boolEq_sound (bool_and_left hb),
          nat_eq_of_beq (bool_and_left hb'), nat_eq_of_beq (bool_and_right hb')⟩
      | false =>
        rw [hb] at h
        exact match ih h with
        | ⟨R', h1, h2⟩ => ⟨R', .tail _ h1, h2⟩
  have hMap : ∀ {fs : List Found} {s : Sync},
      s ∈ fs.map (fun f => f.sync) → ∃ f, f ∈ fs ∧ f.sync = s := by
    intro fs s
    induction fs with
    | nil => intro h; cases h
    | cons f fs ih =>
      intro h
      cases h with
      | head => exact ⟨f, .head _, rfl⟩
      | tail _ h =>
        exact match ih h with
        | ⟨f', h1, h2⟩ => ⟨f', .tail _ h1, h2⟩
  intro top l r hP
  exact match hMem hP with
  | ⟨R, hIn, h0, h1, h2⟩ => by
    have hOk : (R.start.all (arrivalOk (certs Rs) R.cert) &&
      R.found.all (fun f =>
        match f.ends with
        | some as => as.all (arrivalOk (certs Rs) R.cert)
        | none => false)) = true := AutoV2.all_mem h R hIn
    exact match hR R hIn with
    | ⟨a, b, hT⟩ => by
      exact match hT.entry with
      | ⟨fuel, es, σ₁, σ₂, h3, h4⟩ => by
        refine ⟨R.cert, a, b, h0, h1, h2, hT.left, hT.right, hT.noVt₁,
          hT.noVt₂, ⟨es, σ₁, σ₂, h3, fuel, _, h4, bool_and_left hOk⟩,
          fun s hs => ?_⟩
        rw [hT.syncs] at hs
        exact match hMap hs with
        | ⟨f, hf, hE⟩ => by
          subst hE
          have hA := AutoV2.all_mem (bool_and_right hOk) f hf
          cases hEnds : f.ends with
          | none => rw [hEnds] at hA; injection hA
          | some as =>
            rw [hEnds] at hA
            exact match hT.found f hf as hEnds with
            | ⟨fuel, hE⟩ => ⟨fuel, as, hE, hA⟩

/-- A certificate does not depend on the entry functions. -/
theorem Valid.entry {C : List PairCert} (h : Valid ⟨p₁, p₂, C⟩)
    (i j : DefId) :
    Valid ⟨entryProgForBody p₁ i, entryProgForBody p₂ j, C⟩ :=
  fun hP => match h hP with
  | ⟨c, a, b, h0, h1, h2, hI⟩ => ⟨c, a, b, h0, h1, h2, hI.left, hI.right,
      hI.noVt₁, hI.noVt₂, hI.entry, hI.sync⟩

/-- If `autoSame` holds, then there is a valid certificate. -/
theorem autoSame_valid {l r : DefId} (h : autoSame p₁ p₂ l r = true) :
    ∃ C, hasPair true l r C = true ∧ Valid ⟨p₁, p₂, C⟩ := by
  have hIn : ∀ {alone : Bool}, sameIn p₁ p₂ l r alone = true →
      ∃ C, hasPair true l r C = true ∧ Valid ⟨p₁, p₂, C⟩ := by
    intro alone h
    unfold sameIn at h
    cases hq : certifyPair true p₁ p₂ alone 2000 l r with
    | none => rw [hq] at h; injection h
    | some q =>
      exact match q, hq with
      | (R, cs), hq => by
        rw [hq] at h
        dsimp only at h
        cases hC : certifyAll p₁ p₂ alone 2000 1000 cs [R] with
        | none => rw [hC] at h; injection h
        | some Rs =>
          rw [hC] at h
          exact ⟨certs Rs, bool_and_left h, reports_valid
            (certifyAll_ok (fun R' hR' => by
              cases hR' with
              | head => exact certifyPair_ok hq
              | tail _ hR' => cases hR') hC) (bool_and_right h)⟩
  unfold autoSame at h
  cases h1 : sameIn p₁ p₂ l r false with
  | true => exact hIn h1
  | false => rw [h1] at h; exact hIn h

end

end Anneal.EquivV2
