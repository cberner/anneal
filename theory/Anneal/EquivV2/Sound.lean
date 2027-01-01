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
public import Anneal.EquivV2.Leave
public import Anneal.EquivV2.Solo
public import Anneal.EquivV2.Stack
public import Anneal.EquivV2.Together

public section

/-!
# The replacement returns too (`Anneal.EquivV2.Sound`)

`Good S n moved` says: if the original returns `out` after `n` more steps, and
the replacement has no undefined behavior, then the replacement returns `out`.
The proof is by induction on `n`. The replacement may take steps of its own, and
these are limited by the fuel of `explore`.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The replacement returns what the original returns after `n` more steps, if
`explore` succeeds with `fuel`. -/
structure GoodAt (S : Setting) (n : Nat) (moved : Bool) (fuel : Nat) :
    Prop where
  run : ∀ {idle : Bool} {as : List Arrival} {c : PairCert} {a b : Body}
    {es : List Entry} {s₁ s₂ : Side} {ρ : List LocalSlot} {m : MemoryState}
    {f₁ f₂ g₁ g₂ : FrameState} {cs₁ cs₂ ds₁ ds₂ : List FrameState}
    {cm : CallerMemory} {out : Out},
    explore (bothOf S c a b) fuel moved idle es s₁ s₂ = some as →
    as.all (arrivalOk S.certs c) = true →
    Linked S c a b es s₁ s₂ ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂ →
    Ends S.p₁ n ⟨f₁ :: cs₁, cm, m⟩ (.returned out) →
    SafeFrom S.p₂ ⟨f₂ :: cs₂, cm, m⟩ →
    ∃ n', Ends S.p₂ n' ⟨f₂ :: cs₂, cm, m⟩ (.returned out)

/-- `GoodAt` for any fuel. -/
@[expose] def Good (S : Setting) (n : Nat) (moved : Bool) : Prop :=
  ∀ fuel, GoodAt S n moved fuel

theorem Good.explored {S : Setting} {n : Nat} {moved : Bool}
    (h : Good S n moved) {c : PairCert} {a b : Body} {es : List Entry}
    {s₁ s₂ : Side} {ρ : List LocalSlot} {m : MemoryState}
    {f₁ f₂ g₁ g₂ : FrameState} {cs₁ cs₂ ds₁ ds₂ : List FrameState}
    {cm : CallerMemory} {out : Out} (hE : Explored S c a b moved es s₁ s₂)
    (hL : Linked S c a b es s₁ s₂ ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂)
    (hEnd : Ends S.p₁ n ⟨f₁ :: cs₁, cm, m⟩ (.returned out))
    (hSafe : SafeFrom S.p₂ ⟨f₂ :: cs₂, cm, m⟩) :
    ∃ n', Ends S.p₂ n' ⟨f₂ :: cs₂, cm, m⟩ (.returned out) :=
  match hE with
  | ⟨fuel, _, h1, h2⟩ => (h fuel).run h1 h2 hL hEnd hSafe

theorem allCases_mem {α : Type} {f : α → Option (List Arrival)}
    {ok : Arrival → Bool} : ∀ {xs : List α} {as : List Arrival},
    allCases f xs = some as → as.all ok = true → ∀ x, x ∈ xs →
      ∃ ys, f x = some ys ∧ ys.all ok = true
  | [], _, _, _, _, h => by cases h
  | x :: xs, as, h, hOk, y, hy => by
    unfold allCases at h
    induction h1 : f x with
    | none => rw [h1] at h; injection h
    | some ys =>
      induction h2 : allCases f xs with
      | none => rw [h1, h2] at h; injection h
      | some zs =>
        rw [h1, h2] at h
        injection h with h
        subst h
        have hSplit : ∀ {ys zs : List Arrival}, (ys ++ zs).all ok = true →
            ys.all ok = true ∧ zs.all ok = true := by
          intro ys zs
          induction ys with
          | nil => exact fun h => ⟨rfl, h⟩
          | cons y ys ih =>
            intro h
            have h' : (ok y && (ys ++ zs).all ok) = true := h
            have h3 := ih (bool_and_right h')
            refine ⟨?_, h3.2⟩
            change (ok y && ys.all ok) = true
            rw [bool_and_left h', h3.1]
            rfl
        have hS := hSplit hOk
        cases hy with
        | head => exact ⟨ys, h1, hS.1⟩
        | tail _ hy => exact allCases_mem h2 hS.2 y hy

theorem covered_inv {s : Sync} : ∀ {ss : List Sync}, covered s ss = true →
    ∃ s', s' ∈ ss ∧ s'.left = s.left ∧ s'.right = s.right ∧
      covers s' s.es s.σ₁ s.σ₂ = true
  | [], h => by injection h
  | s' :: ss, h => by
    unfold covered at h
    induction hb : (Nat.beq s'.left s.left && Nat.beq s'.right s.right) &&
        covers s' s.es s.σ₁ s.σ₂ with
    | true =>
      have h1 := bool_and_left hb
      exact ⟨s', .head _, nat_eq_of_beq (bool_and_left h1),
        nat_eq_of_beq (bool_and_right h1), bool_and_right hb⟩
    | false =>
      rw [hb] at h
      exact match covered_inv h with
      | ⟨s2, h1, h2⟩ => ⟨s2, .tail _ h1, h2⟩

section
variable {S : Setting} {c : PairCert} {a b : Body} {es : List Entry}
  {ρ : List LocalSlot} {m : MemoryState} {f₁ f₂ g₁ g₂ : FrameState}
  {cs₁ cs₂ ds₁ ds₂ : List FrameState} {cm : CallerMemory} {n : Nat} {out : Out}
  {calls₁ calls₂ : List Alone} {bb₁ bb₂ : BasicBlock} {σ₁ σ₂ : List Loc}

theorem prep_plain {tys : List MirTy} {σ : List Loc} {stmt : StatementKind}
    {P : Prep} (h : prepStmt tys es σ stmt = some P) :
    isPlain stmt = true := by
  induction stmt <;> first | rfl | injection h

/-- Both sides run a statement with the same effect. -/
theorem joint_stmt (hLess : ∀ k, k < n → Good S k true) {fuel : Nat}
    {as : List Arrival} {s₁ s₂ : StatementKind} {r₁ r₂ : List StatementKind}
    {es' : List Entry} {σ₁' σ₂' : List Loc}
    (hT : together (prepStmt (running a calls₁).locals es σ₁ s₁)
      (fun es => prepStmt (running b calls₂).locals es σ₂ s₂) =
        some (es', σ₁', σ₂'))
    (h : explore (bothOf S c a b) fuel true false es' ⟨calls₁, .run bb₁ r₁ σ₁'⟩
      ⟨calls₂, .run bb₂ r₂ σ₂'⟩ = some as)
    (hAll : as.all (arrivalOk S.certs c) = true)
    (hL : Linked S c a b es ⟨calls₁, .run bb₁ (s₁ :: r₁) σ₁⟩
      ⟨calls₂, .run bb₂ (s₂ :: r₂) σ₂⟩ ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂)
    (hEnd : Ends S.p₁ n ⟨f₁ :: cs₁, cm, m⟩ (.returned out))
    (hSafe : SafeFrom S.p₂ ⟨f₂ :: cs₂, cm, m⟩) :
    ∃ n', Ends S.p₂ n' ⟨f₂ :: cs₂, cm, m⟩ (.returned out) := by
  exact match together_inv hT with
  | ⟨Q₁, Q₂, es₄, hQ₁, hQ₂, hE, hp₁, hp₂⟩ => by
    exact match stmt_inv hL.left.cur.1 (prep_plain hQ₁) hEnd.noFault,
        stmt_inv (cm := cm) hL.right.cur.1 (prep_plain hQ₂)
          (fun k hk => hSafe.here k hk) with
    | ⟨t₁, he₁, hStep₁⟩, ⟨t₂, he₂, hStep₂⟩ => by
      exact match prepStmt_ok cm hL.left.noVt hL.table hL.left.cur.2 hQ₁
          he₁ with
      | ⟨m₁, ls₁, ht₁, hOk₁⟩ => by
        exact match merge_ok
            (R := fun m₂ ls₂ => t₂ = stepped f₂ cm ls₂ m₂) hOk₁
            (fun {ρ₁} h1 h2 h3 _ => prepStmt_ok cm hL.right.noVt h1
              (hL.right.cur.2.grow h2 h3) hQ₂ he₂) hE hp₁ hp₂ with
        | ⟨ls₂, ρ', ht₂, hTab, hTr₁, hTr₂, hτ, hρ⟩ => by
          subst ht₁
          subst ht₂
          exact match hEnd.next hStep₁ with
          | ⟨n₁, hn, hEnd'⟩ => by
            subst hn
            exact match (hLess n₁ (Nat.lt_succ_self n₁) _).run h hAll
                (ρ := ρ') (m := m₁) (cm := cm)
                (f₁ := { f₁ with stmtIdx := f₁.stmtIdx + 1, locals := ls₁ })
                (f₂ := { f₂ with stmtIdx := f₂.stmtIdx + 1, locals := ls₂ })
                ⟨hL.pair, hTab,
                  hL.left.goes (c := .run bb₁ r₁ σ₁')
                    ⟨hL.left.cur.1.next ls₁, hTr₁⟩ ⟨rfl, rfl⟩ hτ hρ,
                  hL.right.goes (c := .run bb₂ r₂ σ₂')
                    ⟨hL.right.cur.1.next ls₂, hTr₂⟩ ⟨rfl, rfl⟩ hτ hρ,
                  hL.stack⟩ hEnd' (hSafe.next hStep₂) with
            | ⟨n₂, h2⟩ => ⟨n₂ + 1, _, hStep₂, h2⟩

/-- Both sides call the same core operation. -/
theorem joint_core (hLess : ∀ k, k < n → Good S k true) {fuel : Nat}
    {as : List Arrival} {op₁ op₂ : CoreCallOp} {ops₁ ops₂ : List Operand}
    {dst₁ dst₂ : Place} {t₁ t₂ : BasicBlockId} {uw₁ uw₂ : UnwindAction}
    (ht₁ : bb₁.terminator = .coreCall op₁ ops₁ dst₁ (some t₁) uw₁)
    (ht₂ : bb₂.terminator = .coreCall op₂ ops₂ dst₂ (some t₂) uw₂)
    (huw : AutoV2.unwindOk S.p₁.panicStrategy uw₁ = true)
    {es' : List Entry} {σ₁' σ₂' : List Loc}
    (hT : together (prepCore (running a calls₁).locals es σ₁ op₁ ops₁ dst₁)
      (fun es => prepCore (running b calls₂).locals es σ₂ op₂ ops₂ dst₂) =
        some (es', σ₁', σ₂'))
    (h : explore (bothOf S c a b) fuel true false es' ⟨calls₁, .enter t₁ σ₁'⟩
      ⟨calls₂, .enter t₂ σ₂'⟩ = some as)
    (hAll : as.all (arrivalOk S.certs c) = true)
    (hL : Linked S c a b es ⟨calls₁, .run bb₁ [] σ₁⟩ ⟨calls₂, .run bb₂ [] σ₂⟩ ρ
      m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂)
    (hEnd : Ends S.p₁ n ⟨f₁ :: cs₁, cm, m⟩ (.returned out))
    (hSafe : SafeFrom S.p₂ ⟨f₂ :: cs₂, cm, m⟩) :
    ∃ n', Ends S.p₂ n' ⟨f₂ :: cs₂, cm, m⟩ (.returned out) := by
  have hA₁ := hL.left.cur.1.term
  have hA₂ := hL.right.cur.1.term
  exact match together_inv hT with
  | ⟨Q₁, Q₂, es₄, hQ₁, hQ₂, hE, hp₁, hp₂⟩ => by
    exact match prepCore_ok (callers := cs₁) (cm := cm) hL.left.noVt hA₁ ht₁
        hL.table hL.left.cur.2 hQ₁ hEnd.noFault with
    | .inr ⟨⟨f', hP⟩, _⟩ => by
      refine (hEnd.notLost ?_).elim
      rw [hP]
      exact panic_lost huw _ _ hL.leaves _ _
    | .inl ⟨m₁, ls₁, hStep₁, hOk₁⟩ => by
      exact match merge_ok (tys₂ := (running b calls₂).locals)
          (R := fun m₂ ls₂ => evalStepV2 S.p₂ ⟨f₂ :: cs₂, cm, m⟩ =
            .step (AutoV2.jumpState f₂ cs₂ ls₂ m₂ cm t₂)) hOk₁
          (fun {ρ₁} h1 h2 h3 hRun => by
            have hTr₂ := hL.right.cur.2.grow h2 h3
            exact match prepCore_ok (callers := cs₂) (cm := cm) hL.right.noVt
                hA₂ ht₂ h1 hTr₂ hQ₂ (fun k hk => hSafe.here k hk) with
            | .inl h => h
            | .inr ⟨_, hNone⟩ => by
              have hes : Q₂.es = Q₁.es := by
                exact match prepCore_inv hQ₂ with
                | ⟨_, _, _, _, _, _, _, _, _, _, hP⟩ => by rw [hP]
              refine (hRun (tysOf Q₁.es) ρ₁ (Grows.refl _) (Grows.refl _)
                ?_).elim
              rw [hE]
              refine hNone _ _ ?_ (Grows.refl _)
              rw [hes]
              exact Grows.refl _) hE hp₁ hp₂ with
      | ⟨ls₂, ρ', hStep₂, hTab, hTr₁, hTr₂, hτ, hρ⟩ => by
        exact match hEnd.next hStep₁ with
        | ⟨n₁, hn, hEnd'⟩ => by
          subst hn
          exact match (hLess n₁ (Nat.lt_succ_self n₁) _).run h hAll (ρ := ρ')
              (m := m₁) (cm := cm)
              (f₁ := { f₁ with locals := ls₁, blockIdx := t₁, stmtIdx := 0 })
              (f₂ := { f₂ with locals := ls₂, blockIdx := t₂, stmtIdx := 0 })
              ⟨hL.pair, hTab,
                hL.left.goes (c := .enter t₁ σ₁') ⟨hA₁.code, rfl, rfl, hTr₁⟩
                  ⟨rfl, rfl⟩ hτ hρ,
                hL.right.goes (c := .enter t₂ σ₂') ⟨hA₂.code, rfl, rfl, hTr₂⟩
                  ⟨rfl, rfl⟩ hτ hρ,
                hL.stack⟩ hEnd' (hSafe.next hStep₂) with
          | ⟨n₂, h2⟩ => ⟨n₂ + 1, _, hStep₂, h2⟩

/-- Both sides call two bodies that the certificate relates. -/
theorem joint_call (hValid : Valid S) (hLess : ∀ k, k < n → Good S k true)
    {fuel : Nat} {as : List Arrival} {i₁ i₂ : DefId}
    {ops₁ ops₂ : List Operand} {dst₁ dst₂ : Place} {t₁ t₂ : BasicBlockId}
    {uw₁ uw₂ : UnwindAction}
    (ht₁ : bb₁.terminator = .call i₁ ops₁ dst₁ (some t₁) uw₁)
    (ht₂ : bb₂.terminator = .call i₂ ops₂ dst₂ (some t₂) uw₂)
    (huw : AutoV2.unwindOk S.p₁.panicStrategy uw₁ = true)
    {as₁ as₂ : List Operand} {d₁ d₂ : MirTy} {σ₁' σ₂' : List Loc}
    (hP₁ : prepCall a.locals es σ₁ ops₁ dst₁ = some (as₁, d₁, σ₁'))
    (hP₂ : prepCall b.locals es σ₂ ops₂ dst₂ = some (as₂, d₂, σ₂'))
    (hSame : (listEq operandEq as₁ as₂ && MirTy.beq d₁ d₂) = true)
    (h : explore (bothOf S c a b) fuel true false
      (forget es ++ [⟨d₁, false, none, .none, none⟩])
      ⟨[], .enter t₁ (putAt dst₁.localId (.at es.length) σ₁')⟩
      ⟨[], .enter t₂ (putAt dst₂.localId (.at es.length) σ₂')⟩ = some as)
    (hAll : (Arrival.callee i₁ i₂ :: as).all (arrivalOk S.certs c) = true)
    (hL : Linked S c a b es ⟨[], .run bb₁ [] σ₁⟩ ⟨[], .run bb₂ [] σ₂⟩ ρ m f₁
      cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂)
    (hEnd : Ends S.p₁ n ⟨f₁ :: cs₁, cm, m⟩ (.returned out))
    (hSafe : SafeFrom S.p₂ ⟨f₂ :: cs₂, cm, m⟩) :
    ∃ n', Ends S.p₂ n' ⟨f₂ :: cs₂, cm, m⟩ (.returned out) := by
  have hA₁ : AutoV2.AtTerm S.p₁ f₁ a bb₁ := hL.left.cur.1.term
  have hA₂ : AutoV2.AtTerm S.p₂ f₂ b bb₂ := hL.right.cur.1.term
  have hTk₁ : Tracks a.locals f₁.locals σ₁ (tysOf es) ρ := hL.left.cur.2
  have hTk₂ : Tracks b.locals f₂.locals σ₂ (tysOf es) ρ := hL.right.cur.2
  have hd₁ := (prepCall_inv hP₁).1
  have hd₂ := (prepCall_inv hP₂).1
  rw [hd₁] at ht₁ hP₁
  rw [hd₂] at ht₂ hP₂
  have hAs := listEq_sound operandEq_sound (bool_and_left hSame)
  have hD := AutoV2.mirTy_beq_sound _ _ (bool_and_right hSame)
  subst hAs
  subst hD
  have hAll' : (hasPair false i₁ i₂ S.certs &&
    as.all (arrivalOk S.certs c)) = true := hAll
  exact match call_inv hA₁ ht₁ hEnd.noFault,
      call_inv (cm := cm) hA₂ ht₂ (fun k hk => hSafe.here k hk),
      hValid (bool_and_left hAll') with
  | ⟨cb₁, args₁, ls₁, m₁, e₁, hC₁⟩, ⟨cb₂, args₂, ls₂, m₂, e₂, hC₂⟩,
      ⟨c', a', b', hTop, hl, hr, hPair⟩ => by
    subst hl
    subst hr
    have hcb₁ := hC₁.code
    have hcb₂ := hC₂.code
    rw [hPair.left] at hcb₁
    rw [hPair.right] at hcb₂
    injection hcb₁ with hcb₁
    injection hcb₂ with hcb₂
    subst hcb₁
    subst hcb₂
    exact match prepCall_ok hL.table hTk₁ hP₁ hC₁.passed,
        prepCall_ok hL.table hTk₂ hP₂ hC₂.passed with
    | ⟨hm₁, hTy₁, hEv₁, hTr₁, hO₁⟩, ⟨hm₂, hTy₂, hEv₂, hTr₂, hO₂⟩ => by
      subst hm₁
      subst hm₂
      rw [hEv₁] at hEv₂
      injection hEv₂ with hEv₂
      injection hEv₂ with hEv₂ _
      subst hEv₂
      exact match hPair.entry with
      | ⟨es₀, τ₁, τ₂, hSync, hExp⟩ => by
        exact match entrySync_ok (vt := []) (m := m₂) hSync hC₁.check
            (fun hc => by rw [hTop] at hc; injection hc) with
        | ⟨ρ₀, hTab, hE₁, hE₂⟩ => by
          have hWaits : Stacks S
              (AutoV2.calleeFrame c'.left a' (argValues args₁)
                ⟨dst₁.localId, []⟩ t₁) ({ f₁ with locals := ls₁ } :: cs₁)
              (AutoV2.calleeFrame c'.right b' (argValues args₁)
                ⟨dst₂.localId, []⟩ t₂) ({ f₂ with locals := ls₂ } :: cs₂) := by
            refine ⟨⟨c, a, b, dst₁.localId, dst₂.localId, t₁, t₂, d₁, es, σ₁',
              σ₂', ρ, hL.pair,
              ⟨hA₁.code, ⟨bb₁, _, _, _, hA₁.block, ht₁⟩, rfl, rfl, hTy₁, hO₁,
                hTr₁⟩,
              ⟨hA₂.code, ⟨bb₂, _, _, _, hA₂.block, ht₂⟩, rfl, rfl, hTy₂, hO₂,
                hTr₂⟩,
              ⟨a, bb₁, _, _, _, _, _, hA₁.code, hA₁.block, ht₁, huw⟩,
              fun _ => forget_ok hL.table,
              ⟨fuel, as, h, bool_and_right hAll'⟩⟩, ?_⟩
            exact Stacks.same (f₁ := f₁) (f₂ := f₂) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
              hL.stacks
          exact match hEnd.next hC₁.step with
          | ⟨n₁, hn, hEnd'⟩ => by
            subst hn
            exact match (hLess n₁ (Nat.lt_succ_self n₁)).explored hExp
                (ρ := ρ₀)
                (f₁ := AutoV2.calleeFrame c'.left a' (argValues args₁)
                  ⟨dst₁.localId, []⟩ t₁)
                (f₂ := AutoV2.calleeFrame c'.right b' (argValues args₁)
                  ⟨dst₂.localId, []⟩ t₂)
                (Linked.start hPair hTab ⟨hPair.left, rfl, rfl, hE₁⟩
                  ⟨hPair.right, rfl, rfl, hE₂⟩ hWaits) hEnd'
                (hSafe.next hC₂.step) with
            | ⟨n₂, h2⟩ => ⟨n₂ + 1, _, hC₂.step, h2⟩

/-- Both sides return. -/
theorem joint_return (hLess : ∀ k, k < n → Good S k true)
    (ht₁ : bb₁.terminator = .return_) (ht₂ : bb₂.terminator = .return_)
    (hSame : sameReturn es σ₁ σ₂ = true)
    (hL : Linked S c a b es ⟨[], .run bb₁ [] σ₁⟩ ⟨[], .run bb₂ [] σ₂⟩ ρ m f₁
      cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂)
    (hEnd : Ends S.p₁ n ⟨f₁ :: cs₁, cm, m⟩ (.returned out))
    (hSafe : SafeFrom S.p₂ ⟨f₂ :: cs₂, cm, m⟩) :
    ∃ n', Ends S.p₂ n' ⟨f₂ :: cs₂, cm, m⟩ (.returned out) := by
  have hA₁ : AutoV2.AtTerm S.p₁ f₁ a bb₁ := hL.left.cur.1.term
  have hA₂ : AutoV2.AtTerm S.p₂ f₂ b bb₂ := hL.right.cur.1.term
  have hLv := sameReturn_ok (tys₁ := a.locals) (tys₂ := b.locals) hL.table
    hL.left.cur.2 hL.right.cur.2 hSame
  have hStack := hL.stacks
  cases cs₁ with
  | nil =>
    cases cs₂ with
    | cons d ds => exact absurd hStack id
    | nil =>
      exact match return_top_inv hA₁ ht₁ hEnd.noFault,
          return_top_inv (cm := cm) hA₂ ht₂ (fun k hk => hSafe.here k hk) with
      | ⟨ty₁, v₁, h1, h2, h3⟩, ⟨ty₂, v₂, h4, h5, h6⟩ => by
        rw [hLv.ty, h4] at h1
        injection h1 with h1
        subst h1
        rw [hLv.value, h5] at h2
        injection h2 with h2
        subst h2
        rw [hLv.extract] at h3
        have hOut := Ends.unique (n := 0) (show Ends S.p₁ 0 _ _ from h3) hEnd
        rw [hOut] at h6
        exact ⟨0, h6⟩
  | cons d₁ ds₁ =>
    cases cs₂ with
    | nil => exact absurd hStack id
    | cons d₂ ds₂ =>
      exact match hStack.1 with
      | ⟨c', a', b', k₁, k₂, t₁, t₂, d, es', τ₁, τ₂, ρ', hW⟩ => by
        exact match hW.left.term, hW.right.term, hW.left.slot,
            hW.right.slot with
        | ⟨bb₁', g₁, as₁, uw₁, hb₁, hbt₁⟩, ⟨bb₂', g₂, as₂, uw₂, hb₂, hbt₂⟩,
            ⟨o₁, ho₁⟩, ⟨o₂, ho₂⟩ => by
          exact match return_caller_inv hA₁ ht₁ hEnd.noFault hW.left.code hb₁
                hbt₁ hW.left.dst hW.left.target hW.left.ty,
              return_caller_inv (cm := cm) hA₂ ht₂
                (fun k hk => hSafe.here k hk) hW.right.code hb₂ hbt₂
                hW.right.dst hW.right.target hW.right.ty with
          | ⟨ty₁, v₁, m₁, ls₁, m₁', h1, h2, h3, h4, h5⟩,
              ⟨ty₂, v₂, m₂, ls₂, m₂', h6, h7, h8, h9, h10⟩ => by
            rw [hLv.ty, h6] at h1
            injection h1 with h1
            subst h1
            rw [hLv.value, h7] at h2
            injection h2 with h2
            subst h2
            rw [hLv.free, h8] at h3
            injection h3 with h3
            subst h3
            have hw₁ := write_open ho₁ h4
            have hw₂ := write_open ho₂ h9
            have hm₁ := hw₁.1
            have hm₂ := hw₂.1
            subst hm₁
            subst hm₂
            have hNew : (Entry.mk d false none .none none).Ok [] m₂'
                (tysOf (forget es')) ρ' (.immediate (some v₂)) :=
              ⟨v₂, rfl, hw₁.2.1, trivial, fun hk => (by injection hk),
                fun hk => by injection hk⟩
            have hAdd := (hW.table m₂').add hNew (fun hc => by injection hc)
            rw [length_forget] at hAdd
            have hτ : Grows (tysOf es')
                (tysOf (forget es' ++ [⟨d, false, none, .none, none⟩])) := by
              have h11 : Grows (tysOf (forget es'))
                (tysOf (forget es' ++ [⟨d, false, none, .none, none⟩])) :=
                hAdd.tys
              rw [tysOf_forget] at h11
              exact fun {_ _} hx => h11 hx
            exact match hEnd.next h5 with
            | ⟨n₁, hn, hEnd'⟩ => by
              subst hn
              exact match (hLess n₁ (Nat.lt_succ_self n₁)).explored
                  hW.next (ρ := ρ' ++ [LocalSlot.immediate (some v₂)])
                  (f₁ := AutoV2.resumed d₁ ls₁ t₁)
                  (f₂ := AutoV2.resumed d₂ ls₂ t₂)
                  (Linked.start hW.pair hAdd.ok
                    ⟨hW.left.code, rfl, rfl,
                      (hW.left.tracks.grow hτ hAdd.slots).put (l := .at es'.length)
                        hw₁.2.2
                        ⟨d, _, hW.left.ty, hAdd.ty,
                          (AutoV2.setElem?_some hw₁.2.2).1, hAdd.slot⟩⟩
                    ⟨hW.right.code, rfl, rfl,
                      (hW.right.tracks.grow hτ hAdd.slots).put
                        (l := .at es'.length) hw₂.2.2
                        ⟨d, _, hW.right.ty, hAdd.ty,
                          (AutoV2.setElem?_some hw₂.2.2).1, hAdd.slot⟩⟩
                    (Stacks.same (f₁ := d₁) (f₂ := d₂) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
                      hStack.2)) hEnd' (hSafe.next h10) with
              | ⟨n₂, h11⟩ => ⟨n₂ + 1, _, h10, h11⟩

/-- Every step of both sides together keeps them together. -/
theorem joint_ok (hValid : Valid S) (hLess : ∀ k, k < n → Good S k true)
    {fuel : Nat} {as : List Arrival} {r₁ r₂ : List StatementKind}
    (h : joint (bothOf S c a b) (explore (bothOf S c a b) fuel true false) es
      calls₁ bb₁ r₁ σ₁ calls₂ bb₂ r₂ σ₂ = some as)
    (hAll : as.all (arrivalOk S.certs c) = true)
    (hL : Linked S c a b es ⟨calls₁, .run bb₁ r₁ σ₁⟩ ⟨calls₂, .run bb₂ r₂ σ₂⟩ ρ
      m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂)
    (hEnd : Ends S.p₁ n ⟨f₁ :: cs₁, cm, m⟩ (.returned out))
    (hSafe : SafeFrom S.p₂ ⟨f₂ :: cs₂, cm, m⟩) :
    ∃ n', Ends S.p₂ n' ⟨f₂ :: cs₂, cm, m⟩ (.returned out) := by
  cases r₁ with
  | cons s₁ r₁ =>
    cases r₂ with
    | nil => injection h
    | cons s₂ r₂ =>
      unfold joint at h
      dsimp only at h
      induction hT : together
          (prepStmt (running (bothOf S c a b).a calls₁).locals es σ₁ s₁)
          (fun es =>
            prepStmt (running (bothOf S c a b).b calls₂).locals es σ₂ s₂) with
      | none => rw [hT] at h; injection h
      | some q =>
        exact match q, hT with
        | (es', σ₁', σ₂'), hT => by
          rw [hT] at h
          exact joint_stmt hLess hT h hAll hL hEnd hSafe
  | nil =>
    cases r₂ with
    | cons s₂ r₂ => injection h
    | nil =>
      unfold joint at h
      dsimp only at h
      induction ht₁ : bb₁.terminator with
      | coreCall op₁ ops₁ dst₁ to₁ uw₁ =>
        induction to₁ with
        | none => rw [ht₁] at h; injection h
        | some t₁ =>
          induction ht₂ : bb₂.terminator with
          | coreCall op₂ ops₂ dst₂ to₂ uw₂ =>
            induction to₂ with
            | none => rw [ht₁, ht₂] at h; injection h
            | some t₂ =>
              rw [ht₁, ht₂] at h
              dsimp only at h
              induction huw : AutoV2.unwindOk (bothOf S c a b).ps₁ uw₁ with
              | false => rw [huw] at h; injection h
              | true =>
                induction hT : together
                    (prepCore (running (bothOf S c a b).a calls₁).locals es σ₁
                      op₁ ops₁ dst₁)
                    (fun es => prepCore (running (bothOf S c a b).b
                      calls₂).locals es σ₂ op₂ ops₂ dst₂) with
                | none => rw [huw, hT] at h; injection h
                | some q =>
                  exact match q, hT with
                  | (es', σ₁', σ₂'), hT => by
                    rw [huw, hT] at h
                    exact joint_core hLess ht₁ ht₂ huw hT h hAll hL hEnd hSafe
          | _ => rw [ht₁, ht₂] at h; injection h
      | call i₁ ops₁ dst₁ to₁ uw₁ =>
        induction to₁ with
        | none => rw [ht₁] at h; injection h
        | some t₁ =>
          induction ht₂ : bb₂.terminator with
          | call i₂ ops₂ dst₂ to₂ uw₂ =>
            induction to₂ with
            | none => rw [ht₁, ht₂] at h; injection h
            | some t₂ =>
              rw [ht₁, ht₂] at h
              dsimp only at h
              cases calls₁ with
              | cons c₁ calls₁ => injection h
              | nil =>
              cases calls₂ with
              | cons c₂ calls₂ => injection h
              | nil =>
              dsimp only at h
              induction huw : AutoV2.unwindOk (bothOf S c a b).ps₁ uw₁ with
              | false => rw [huw] at h; injection h
              | true =>
                induction hP₁ : prepCall (bothOf S c a b).a.locals es σ₁ ops₁
                    dst₁ with
                | none => rw [huw, hP₁] at h; injection h
                | some q₁ =>
                  induction hP₂ : prepCall (bothOf S c a b).b.locals es σ₂ ops₂
                      dst₂ with
                  | none => rw [huw, hP₁, hP₂] at h; injection h
                  | some q₂ =>
                    exact match q₁, q₂, hP₁, hP₂ with
                    | (as₁, d₁, σ₁'), (as₂, d₂, σ₂'), hP₁, hP₂ => by
                      rw [huw, hP₁, hP₂] at h
                      dsimp only at h
                      induction hS : listEq operandEq as₁ as₂ &&
                          MirTy.beq d₁ d₂ with
                      | false => rw [hS] at h; injection h
                      | true =>
                        rw [hS] at h
                        dsimp only at h
                        induction hG : explore (bothOf S c a b) fuel true false
                            (forget es ++ [⟨d₁, false, none, .none, none⟩])
                            ⟨[], .enter t₁ (putAt dst₁.localId (.at es.length)
                              σ₁')⟩
                            ⟨[], .enter t₂ (putAt dst₂.localId (.at es.length)
                              σ₂')⟩ with
                        | none => rw [hG] at h; injection h
                        | some as' =>
                          rw [hG] at h
                          injection h with h
                          subst h
                          exact joint_call hValid hLess ht₁ ht₂ huw hP₁ hP₂ hS
                            hG hAll hL hEnd hSafe
          | _ => rw [ht₁, ht₂] at h; injection h
      | return_ =>
        induction ht₂ : bb₂.terminator with
        | return_ =>
          rw [ht₁, ht₂] at h
          dsimp only at h
          cases calls₁ with
          | cons c₁ calls₁ => injection h
          | nil =>
          cases calls₂ with
          | cons c₂ calls₂ => injection h
          | nil =>
          dsimp only at h
          induction hS : sameReturn es σ₁ σ₂ with
          | false => rw [hS] at h; injection h
          | true => exact joint_return hLess ht₁ ht₂ hS hL hEnd hSafe
        | _ => rw [ht₁, ht₂] at h; injection h
      | _ => rw [ht₁] at h; injection h

/-- Enter a block. This is not a step. -/
theorem open_ok {p : Program} {body : Body} {f : FrameState}
    {t : BasicBlockId} {σ : List Loc} {bb : BasicBlock}
    (hb : Trusted.MirSemantics.getElem? body.basicBlocks t = some bb)
    (h : (Cur.enter t σ).Ok p body es ρ f) :
    (Cur.run bb bb.statements σ).Ok p body es ρ f := by
  exact match h with
  | ⟨h1, h2, h3, h4⟩ => by
    refine ⟨⟨h1, by rw [h2]; exact hb, by rw [h3]; rfl, ?_⟩, h4⟩
    rw [h3]
    exact Nat.zero_le _

end

section
variable {S : Setting} {n : Nat} {moved : Bool} {fuel : Nat}

/-- `pause` goes on in the right way. -/
theorem pause_ok (hValid : Valid S) (hLess : ∀ k, k < n → Good S k true)
    (hSync : moved = true → Good S n false) (ih : GoodAt S n moved fuel)
    {as : List Arrival} {c : PairCert} {a b : Body} {es : List Entry}
    {s₁ s₂ : Side} {ρ : List LocalSlot} {m : MemoryState}
    {f₁ f₂ g₁ g₂ : FrameState} {cs₁ cs₂ ds₁ ds₂ : List FrameState}
    {cm : CallerMemory} {out : Out}
    (h : pause (bothOf S c a b) (explore (bothOf S c a b) fuel) moved es s₁
      s₂ = some as) (hAll : as.all (arrivalOk S.certs c) = true)
    (hL : Linked S c a b es s₁ s₂ ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂)
    (hEnd : Ends S.p₁ n ⟨f₁ :: cs₁, cm, m⟩ (.returned out))
    (hSafe : SafeFrom S.p₂ ⟨f₂ :: cs₂, cm, m⟩) :
    ∃ n', Ends S.p₂ n' ⟨f₂ :: cs₂, cm, m⟩ (.returned out) := by
  exact match s₁, s₂, h, hL with
  | ⟨calls₁, .enter t₁ σ₁⟩, ⟨calls₂, .enter t₂ σ₂⟩, h, hL => by
    unfold pause at h
    dsimp only at h
    induction moved with
    | true =>
      cases calls₁ with
      | cons c₁ calls₁ => injection h
      | nil =>
      cases calls₂ with
      | cons c₂ calls₂ => injection h
      | nil =>
      induction hP : passes (isIn t₁ (bothOf S c a b).heads₁)
          (isIn t₂ (bothOf S c a b).heads₂) with
      | none =>
        rw [hP] at h
        injection h with h
        subst h
        have hCov : covered ⟨t₁, t₂, es, σ₁, σ₂⟩ c.syncs = true :=
          bool_and_left hAll
        exact match covered_inv hCov with
        | ⟨s, hs, hl, hr, hC⟩ => by
          exact match hL.left.cur, hL.right.cur with
          | ⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩ => by
            exact match covers_ok hL.table h4 h8 hC with
            | ⟨ρ', hT, hTr₁, hTr₂⟩ =>
              (hSync rfl).explored (hL.pair.sync s hs) (ρ := ρ')
                (Linked.start hL.pair hT ⟨h1, h2.trans hl.symm, h3, hTr₁⟩
                  ⟨h5, h6.trans hr.symm, h7, hTr₂⟩ hL.stacks) hEnd hSafe
      | some first =>
        rw [hP] at h
        induction first with
        | true =>
          dsimp only at h
          induction hb₁ : Trusted.MirSemantics.getElem?
              (running (bothOf S c a b).a []).basicBlocks t₁ with
          | none => rw [nth_eq, hb₁] at h; injection h
          | some bb₁ =>
            rw [nth_eq, hb₁] at h
            exact ih.run h hAll (hL.openL (open_ok hb₁ hL.left.cur)) hEnd hSafe
        | false =>
          dsimp only at h
          induction hb₂ : Trusted.MirSemantics.getElem?
              (running (bothOf S c a b).b []).basicBlocks t₂ with
          | none => rw [nth_eq, hb₂] at h; injection h
          | some bb₂ =>
            rw [nth_eq, hb₂] at h
            exact ih.run h hAll (hL.openR (open_ok hb₂ hL.right.cur)) hEnd hSafe
    | false =>
      dsimp only at h
      induction hb₁ : Trusted.MirSemantics.getElem?
          (running (bothOf S c a b).a calls₁).basicBlocks t₁ with
      | none => rw [nth_eq, hb₁] at h; injection h
      | some bb₁ =>
        induction hb₂ : Trusted.MirSemantics.getElem?
            (running (bothOf S c a b).b calls₂).basicBlocks t₂ with
        | none => rw [nth_eq, hb₁, nth_eq, hb₂] at h; injection h
        | some bb₂ =>
          rw [nth_eq, hb₁, nth_eq, hb₂] at h
          exact ih.run h hAll ((hL.openL (open_ok hb₁ hL.left.cur)).openR
            (open_ok hb₂ hL.right.cur)) hEnd hSafe
  | ⟨calls₁, .enter t₁ σ₁⟩, ⟨calls₂, .run bb₂ r₂ σ₂⟩, h, hL => by
    unfold pause at h
    dsimp only at h
    induction hb₁ : Trusted.MirSemantics.getElem?
        (running (bothOf S c a b).a calls₁).basicBlocks t₁ with
    | none => rw [nth_eq, hb₁] at h; injection h
    | some bb₁ =>
      rw [nth_eq, hb₁] at h
      exact ih.run h hAll (hL.openL (open_ok hb₁ hL.left.cur)) hEnd hSafe
  | ⟨calls₁, .run bb₁ r₁ σ₁⟩, ⟨calls₂, .enter t₂ σ₂⟩, h, hL => by
    unfold pause at h
    dsimp only at h
    induction hb₂ : Trusted.MirSemantics.getElem?
        (running (bothOf S c a b).b calls₂).basicBlocks t₂ with
    | none => rw [nth_eq, hb₂] at h; injection h
    | some bb₂ =>
      rw [nth_eq, hb₂] at h
      exact ih.run h hAll (hL.openR (open_ok hb₂ hL.right.cur)) hEnd hSafe
  | ⟨calls₁, .run bb₁ r₁ σ₁⟩, ⟨calls₂, .run bb₂ r₂ σ₂⟩, h, hL => by
    unfold pause at h
    dsimp only at h
    induction hM : meets (bothOf S c a b) es calls₁ bb₁ r₁ σ₁ calls₂ bb₂ r₂ σ₂ with
    | true =>
      rw [hM] at h
      exact joint_ok hValid hLess h hAll hL hEnd hSafe
    | false =>
      rw [hM] at h
      dsimp only at h
      induction hq₁ : cross (bothOf S c a b).ps₁ (bothOf S c a b).code₁ true
          (bothOf S c a b).a es ⟨calls₁, .run bb₁ r₁ σ₁⟩ with
      | some q =>
        exact match q, hq₁ with
        | (es', s'), hq₁ => by
          rw [hq₁] at h
          exact match hL.crossL hq₁ hEnd.noFault with
          | ⟨ρ', f', cs', hStep, hL'⟩ => by
            exact match hEnd.next hStep with
            | ⟨n₁, hn, hEnd'⟩ => by
              subst hn
              exact (hLess n₁ (Nat.lt_succ_self n₁) _).run h hAll hL' hEnd'
                hSafe
      | none =>
        rw [hq₁] at h
        dsimp only at h
        induction hq₂ : cross (bothOf S c a b).ps₂ (bothOf S c a b).code₂ true
            (bothOf S c a b).b es ⟨calls₂, .run bb₂ r₂ σ₂⟩ with
        | some q =>
          exact match q, hq₂ with
          | (es', s'), hq₂ => by
            rw [hq₂] at h
            exact match hL.crossR (cm := cm) hq₂
                (fun k hk => hSafe.here k hk) with
            | ⟨ρ', f', cs', hStep, hL'⟩ => by
              exact match ih.run h hAll hL' hEnd (hSafe.next hStep) with
              | ⟨n₂, h2⟩ => ⟨n₂ + 1, _, hStep, h2⟩
        | none =>
          rw [hq₂] at h
          exact joint_ok hValid hLess h hAll hL hEnd hSafe

/-- The entry for what a core operation returned. -/
theorem read_ok {vt : List VTableDesc} {p : Program} {body : Body}
    {f f' : FrameState} {cs : List FrameState} {cm : CallerMemory}
    {m : MemoryState} {es : List Entry} {ρ : List LocalSlot} {op : CoreCallOp}
    {as : List Operand} {d : MirTy} {k : LocalId} {t : BasicBlockId}
    {σ : List Loc} {v : Val} (hT : TableOk vt m es ρ)
    (hCall : Calls vt m (tysOf es) ρ d op as v) (hv : checkValV2 v d = true)
    (hStep : evalStepV2 p ⟨f :: cs, cm, m⟩ = .step ⟨f' :: cs, cm, m⟩)
    (hRet : SameRet f f')
    (hCur : ∀ {n : Nat} {es' : List Entry} {ρ' : List LocalSlot},
      Grows (tysOf es) (tysOf es') → Grows ρ ρ' →
      Trusted.MirSemantics.getElem? (tysOf es') n = some d →
      Trusted.MirSemantics.getElem? ρ' n = some (.immediate (some v)) →
      (Cur.enter t (putAt k (.at n) σ)).Ok p body es' ρ' f') :
    Stepped vt p body f cs cm m es ρ
      (es ++ [⟨d, false, none, .none, some (op, as)⟩])
      (.enter t (putAt k (.at es.length) σ))
      (ρ ++ [LocalSlot.immediate (some v)]) f' := by
  have hNew : (Entry.mk d false none .none (some (op, as))).Ok vt m (tysOf es)
      ρ (.immediate (some v)) := by
    refine ⟨v, rfl, hv, trivial, fun hk => (by injection hk), fun hk => ?_⟩
    injection hk with hk
    injection hk with h1 h2
    subst h1
    subst h2
    exact hCall
  have hAdd := hT.add hNew (fun hc => by injection hc)
  exact ⟨hStep, hRet, hAdd.ok, hAdd.tys, hAdd.slots,
    hCur hAdd.tys hAdd.slots hAdd.ty hAdd.slot⟩

/-- One round of `explore`: a step of the original leaves fewer steps, and a
step of the replacement leaves less fuel. -/
theorem good_step (hValid : Valid S) (hLess : ∀ k, k < n → Good S k true)
    (hSync : moved = true → Good S n false) : Good S n moved := by
  intro fuel
  induction fuel with
  | zero => exact ⟨fun h => by injection h⟩
  | succ fuel ih =>
    refine ⟨fun {idle as c a b es s₁ s₂ ρ m f₁ f₂ g₁ g₂ cs₁ cs₂ ds₁ ds₂ cm out}
      h hAll hL hEnd hSafe => ?_⟩
    have hN₂ : NoFault S.p₂ ⟨f₂ :: cs₂, cm, m⟩ := fun k hk => hSafe.here k hk
    have hS₁ := solo_ok (callers := cs₁) (cm := cm) hL.left.noVt
      (stops := stopsIn c.stops₁ s₁.calls) hL.table hL.left.cur hEnd.noFault
    have hS₂ := solo_ok (callers := cs₂) (cm := cm) hL.right.noVt
      (stops := stopsIn c.stops₂ s₂.calls) hL.table hL.right.cur hN₂
    have hLeft : ∀ {es' : List Entry} {s' : Side} {ρ' : List LocalSlot}
        {f' : FrameState} {cs' : List FrameState} {as' : List Arrival},
        evalStepV2 S.p₁ ⟨f₁ :: cs₁, cm, m⟩ = .step ⟨f' :: cs', cm, m⟩ →
        Linked S c a b es' s' s₂ ρ' m f' cs' f₂ cs₂ g₁ ds₁ g₂ ds₂ →
        explore (bothOf S c a b) fuel true false es' s' s₂ = some as' →
        as'.all (arrivalOk S.certs c) = true →
        ∃ n', Ends S.p₂ n' ⟨f₂ :: cs₂, cm, m⟩ (.returned out) := by
      intro es' s' ρ' f' cs' as' hSt hL' hX hA
      exact match hEnd.next hSt with
      | ⟨n₁, hn, hEnd'⟩ => by
        subst hn
        exact (hLess n₁ (Nat.lt_succ_self n₁) _).run hX hA hL' hEnd' hSafe
    have hRight : ∀ {es' : List Entry} {s' : Side} {ρ' : List LocalSlot}
        {f' : FrameState} {cs' : List FrameState} {as' : List Arrival},
        evalStepV2 S.p₂ ⟨f₂ :: cs₂, cm, m⟩ = .step ⟨f' :: cs', cm, m⟩ →
        Linked S c a b es' s₁ s' ρ' m f₁ cs₁ f' cs' g₁ ds₁ g₂ ds₂ →
        explore (bothOf S c a b) fuel moved true es' s₁ s' = some as' →
        as'.all (arrivalOk S.certs c) = true →
        ∃ n', Ends S.p₂ n' ⟨f₂ :: cs₂, cm, m⟩ (.returned out) := by
      intro es' s' ρ' f' cs' as' hSt hL' hX hA
      exact match ih.run hX hA hL' hEnd (hSafe.next hSt) with
      | ⟨n₂, h2⟩ => ⟨n₂ + 1, _, hSt, h2⟩
    have hPanic : ∀ {uw : UnwindAction} {body : Body} {f' : FrameState}
        {m' : MemoryState}, AutoV2.unwindOk S.p₁.panicStrategy uw = true →
        evalStepV2 S.p₁ ⟨f₁ :: cs₁, cm, m⟩ =
          AutoV2.afterPanic S.p₁ body f' cs₁ m' cm uw → False := by
      intro uw body f' m' huw hP
      refine hEnd.notLost ?_
      rw [hP]
      exact panic_lost huw _ _ hL.leaves _ _
    induction idle with
    | false =>
      unfold explore at h
      induction hs₁ : solo (running (bothOf S c a b).a s₁.calls)
          (stopsIn (bothOf S c a b).stops₁ s₁.calls) es s₁.cur with
      | starts bb σ =>
        rw [show solo (running a s₁.calls) (stopsIn c.stops₁ s₁.calls) es
          s₁.cur = _ from hs₁] at hS₁
        rw [hs₁] at h
        exact ih.run h hAll (hL.openL hS₁) hEnd hSafe
      | next es' c' =>
        rw [show solo (running a s₁.calls) (stopsIn c.stops₁ s₁.calls) es
          s₁.cur = _ from hs₁] at hS₁
        rw [hs₁] at h
        exact match hS₁ with
        | ⟨ρ', f', hSt⟩ => hLeft hSt.step (hL.stepL hSt) h hAll
      | split cs σ =>
        rw [show solo (running a s₁.calls) (stopsIn c.stops₁ s₁.calls) es
          s₁.cur = _ from hs₁] at hS₁
        rw [hs₁] at h
        exact match hS₁ with
        | ⟨es', t, ρ', f', hMem, hSt⟩ => by
          exact match allCases_mem h hAll _ hMem with
          | ⟨ys, h1, h2⟩ => hLeft hSt.step (hL.stepL hSt) h1 h2
      | check es' k v uw t σ =>
        rw [show solo (running a s₁.calls) (stopsIn c.stops₁ s₁.calls) es
          s₁.cur = _ from hs₁] at hS₁
        rw [hs₁] at h
        dsimp only at h
        induction huw : AutoV2.unwindOk (bothOf S c a b).ps₁ uw with
        | false => rw [huw] at h; injection h
        | true =>
          rw [huw] at h
          exact match hS₁ with
          | ⟨ρ', v', hv, hT, .inl ⟨h1, f', hSt⟩⟩ => by
            subst h1
            have hSt' := hSt.learn (setFact_ok hT hv
              (f := .bool v') (show Val.bool v' = .bool v' from rfl)
              (fun hc => by injection hc))
                (tysOf_setFact _ _)
            exact hLeft hSt'.step (hL.stepL hSt') h hAll
          | ⟨_, _, _, _, .inr ⟨_, f', hP⟩⟩ => (hPanic huw hP).elim
      | reads calm op as' d k uw t σ =>
        rw [show solo (running a s₁.calls) (stopsIn c.stops₁ s₁.calls) es
          s₁.cur = _ from hs₁] at hS₁
        rw [hs₁] at h
        dsimp only at h
        induction huw : AutoV2.unwindOk (bothOf S c a b).ps₁ uw with
        | false => rw [huw] at h; injection h
        | true =>
          rw [huw] at h
          exact match hS₁ with
          | .inl ⟨v, f', hCall, hv, hStep, hRet, hCur⟩ => by
            have hSt := read_ok hL.table hCall hv hStep hRet hCur
            exact hLeft hSt.step (hL.stepL hSt) h hAll
          | .inr ⟨_, f', hP⟩ => (hPanic huw hP).elim
      | panics uw =>
        rw [show solo (running a s₁.calls) (stopsIn c.stops₁ s₁.calls) es
          s₁.cur = _ from hs₁] at hS₁
        rw [hs₁] at h
        dsimp only at h
        induction huw : AutoV2.unwindOk (bothOf S c a b).ps₁ uw with
        | false => rw [huw] at h; injection h
        | true =>
          exact match hS₁ with
          | ⟨f', m', hP⟩ => (hPanic huw hP).elim
      | fails =>
        rw [show solo (running a s₁.calls) (stopsIn c.stops₁ s₁.calls) es
          s₁.cur = _ from hs₁] at hS₁
        exact hS₁.elim
      | waits =>
        rw [hs₁] at h
        dsimp only at h
        induction hq : cross (bothOf S c a b).ps₁ (bothOf S c a b).code₁ false
            (bothOf S c a b).a es s₁ with
        | none => rw [hq] at h; exact ih.run h hAll hL hEnd hSafe
        | some q =>
          exact match q, hq with
          | (es', s'), hq => by
            rw [hq] at h
            exact match hL.crossL hq hEnd.noFault with
            | ⟨ρ', f', cs', hStep, hL'⟩ => hLeft hStep hL' h hAll
    | true =>
      unfold explore at h
      induction hs₂ : solo (running (bothOf S c a b).b s₂.calls)
          (stopsIn (bothOf S c a b).stops₂ s₂.calls) es s₂.cur with
      | starts bb σ =>
        rw [show solo (running b s₂.calls) (stopsIn c.stops₂ s₂.calls) es
          s₂.cur = _ from hs₂] at hS₂
        rw [hs₂] at h
        exact ih.run h hAll (hL.openR hS₂) hEnd hSafe
      | next es' c' =>
        rw [show solo (running b s₂.calls) (stopsIn c.stops₂ s₂.calls) es
          s₂.cur = _ from hs₂] at hS₂
        rw [hs₂] at h
        exact match hS₂ with
        | ⟨ρ', f', hSt⟩ => hRight hSt.step (hL.stepR hSt) h hAll
      | split cs σ =>
        rw [show solo (running b s₂.calls) (stopsIn c.stops₂ s₂.calls) es
          s₂.cur = _ from hs₂] at hS₂
        rw [hs₂] at h
        exact match hS₂ with
        | ⟨es', t, ρ', f', hMem, hSt⟩ => by
          exact match allCases_mem h hAll _ hMem with
          | ⟨ys, h1, h2⟩ => hRight hSt.step (hL.stepR hSt) h1 h2
      | check es' k v uw t σ =>
        rw [show solo (running b s₂.calls) (stopsIn c.stops₂ s₂.calls) es
          s₂.cur = _ from hs₂] at hS₂
        rw [hs₂] at h
        dsimp only at h
        induction hb : isBool es' k v with
        | false =>
          rw [hb] at h
          exact pause_ok hValid hLess hSync ih h hAll hL.known hEnd hSafe
        | true =>
          rw [hb] at h
          exact match hS₂ with
          | ⟨ρ', v', hv, hT, hOr⟩ => by
            have hEq := isBool_ok hT hv hb
            exact match hOr with
            | .inl ⟨_, f', hSt⟩ => hRight hSt.step (hL.stepR hSt) h hAll
            | .inr ⟨h1, _⟩ => by
              rw [hEq] at h1
              induction v <;> injection h1
      | reads calm op as' d k uw t σ =>
        rw [show solo (running b s₂.calls) (stopsIn c.stops₂ s₂.calls) es
          s₂.cur = _ from hs₂] at hS₂
        rw [hs₂] at h
        dsimp only at h
        induction calm with
        | false =>
          exact pause_ok hValid hLess hSync ih h hAll hL.known hEnd hSafe
        | true =>
          exact match hS₂ with
          | .inl ⟨v, f', hCall, hv, hStep, hRet, hCur⟩ => by
            have hSt := read_ok hL.table hCall hv hStep hRet hCur
            exact hRight hSt.step (hL.stepR hSt) h hAll
          | .inr ⟨hNo, _⟩ => nomatch hNo
      | panics uw => rw [hs₂] at h; injection h
      | fails =>
        rw [show solo (running b s₂.calls) (stopsIn c.stops₂ s₂.calls) es
          s₂.cur = _ from hs₂] at hS₂
        exact hS₂.elim
      | waits =>
        rw [hs₂] at h
        dsimp only at h
        induction hq : cross (bothOf S c a b).ps₂ (bothOf S c a b).code₂ false
            (bothOf S c a b).b es s₂ with
        | none =>
          rw [hq] at h
          exact pause_ok hValid hLess hSync ih h hAll hL.known hEnd hSafe
        | some q =>
          exact match q, hq with
          | (es', s'), hq => by
            rw [hq] at h
            exact match hL.crossR hq hN₂ with
            | ⟨ρ', f', cs', hStep, hL'⟩ => hRight hStep hL' h hAll

end

/-- The replacement returns whenever the original does. -/
theorem good_all {S : Setting} (hValid : Valid S) (n : Nat) (moved : Bool) :
    Good S n moved := by
  have hUpTo : ∀ n k, k ≤ n → Good S k true ∧ Good S k false := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hLess : ∀ j, j < k → Good S j true := fun j hj =>
        absurd (Nat.lt_of_lt_of_le hj hk) (Nat.not_lt_zero j)
      have hF : Good S k false := good_step hValid hLess
        (fun h => by injection h)
      exact ⟨good_step hValid hLess fun _ => hF, hF⟩
    | succ n ih =>
      intro k hk
      have hLess : ∀ j, j < k → Good S j true := fun j hj =>
        (ih j (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hj hk))).1
      have hF : Good S k false := good_step hValid hLess
        (fun h => by injection h)
      exact ⟨good_step hValid hLess fun _ => hF, hF⟩
  induction moved with
  | true => exact (hUpTo n n (Nat.le_refl n)).1
  | false => exact (hUpTo n n (Nat.le_refl n)).2

end Anneal.EquivV2
