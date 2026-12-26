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
public import Anneal.EquivV2.Calls
public import Anneal.EquivV2.Check
public import Anneal.EquivV2.Lost
public import Anneal.EquivV2.Run

public section

/-!
# States that a comparison relates (`Anneal.EquivV2.Stack`)

Both sides have the same memory. One table describes the frames of the two
bodies that are compared, and of the calls that each of them made alone. The
callers of the two bodies wait in pairs for the same result.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Two programs and a certificate for them. -/
structure Setting where
  p₁ : Program
  p₂ : Program
  certs : List PairCert

/-- What `explore` reads about the pair `c` of the bodies `a` and `b`. -/
@[expose] def bothOf (S : Setting) (c : PairCert) (a b : Body) : Both :=
  ⟨S.p₁.panicStrategy, S.p₂.panicStrategy, S.p₁.bodies, S.p₂.bodies, a, b,
    c.stops₁, c.stops₂, c.heads₁, c.heads₂, c.alone⟩

/-- All pairs of paths from `s₁` and `s₂` end at allowed arrivals. -/
@[expose] def Explored (S : Setting) (c : PairCert) (a b : Body) (moved : Bool)
    (es : List Entry) (s₁ s₂ : Side) : Prop :=
  ∃ fuel as, explore (bothOf S c a b) fuel moved false es s₁ s₂ = some as ∧
    as.all (arrivalOk S.certs c) = true

/-- `c` is a checked certificate of the bodies `a` and `b`. -/
structure IsPair (S : Setting) (c : PairCert) (a b : Body) : Prop where
  left : Trusted.MirSemantics.getElem? S.p₁.bodies c.left = some a
  right : Trusted.MirSemantics.getElem? S.p₂.bodies c.right = some b
  noVt₁ : a.vtables = []
  noVt₂ : b.vtables = []
  entry : ∃ es σ₁ σ₂, entrySync c.top a b = some (es, σ₁, σ₂) ∧
    Explored S c a b true es ⟨[], .enter 0 σ₁⟩ ⟨[], .enter 0 σ₂⟩
  sync : ∀ s, s ∈ c.syncs →
    Explored S c a b false s.es ⟨[], .enter s.left s.σ₁⟩
      ⟨[], .enter s.right s.σ₂⟩

/-- All pairs of the certificate are checked. -/
@[expose] def Valid (S : Setting) : Prop :=
  ∀ {top : Bool} {l r : DefId}, hasPair top l r S.certs = true →
    ∃ c a b, c.top = top ∧ c.left = l ∧ c.right = r ∧ IsPair S c a b

/-- Two callers wait for the same result, and the comparison goes on after
it. -/
structure Waits (S : Setting) (f₁ c₁ f₂ c₂ : FrameState) (c : PairCert)
    (a b : Body) (k₁ k₂ : LocalId) (t₁ t₂ : BasicBlockId) (d : MirTy)
    (es : List Entry) (σ₁ σ₂ : List Loc) (ρ : List LocalSlot) : Prop where
  pair : IsPair S c a b
  left : WaitsAt S.p₁ a f₁ c₁ k₁ t₁ d es σ₁ ρ
  right : WaitsAt S.p₂ b f₂ c₂ k₂ t₂ d es σ₂ ρ
  leaves : LeavesOnPanic S.p₁ c₁
  table : ∀ m, TableOk [] m (forget es) ρ
  next : Explored S c a b true (forget es ++ [⟨d, false, none, .none, none⟩])
    ⟨[], .enter t₁ (putAt k₁ (.at es.length) σ₁)⟩
    ⟨[], .enter t₂ (putAt k₂ (.at es.length) σ₂)⟩

/-- All callers wait in pairs. -/
@[expose] def Stacks (S : Setting) : FrameState → List FrameState →
    FrameState → List FrameState → Prop
  | _, [], _, [] => True
  | f₁, c₁ :: cs₁, f₂, c₂ :: cs₂ =>
    (∃ c a b k₁ k₂ t₁ t₂ d es σ₁ σ₂ ρ,
      Waits S f₁ c₁ f₂ c₂ c a b k₁ k₂ t₁ t₂ d es σ₁ σ₂ ρ) ∧
      Stacks S c₁ cs₁ c₂ cs₂
  | _, _, _, _ => False

/-- The comparison goes on from `s₁` and `s₂` in the state that these frames and
`m` make up. The bodies that are compared have the callers `ds₁` and `ds₂`. -/
structure Linked (S : Setting) (c : PairCert) (a b : Body) (es : List Entry)
    (s₁ s₂ : Side) (ρ : List LocalSlot) (m : MemoryState) (f₁ : FrameState)
    (cs₁ : List FrameState) (f₂ : FrameState) (cs₂ : List FrameState)
    (g₁ : FrameState) (ds₁ : List FrameState) (g₂ : FrameState)
    (ds₂ : List FrameState) : Prop where
  pair : IsPair S c a b
  table : TableOk [] m es ρ
  left : s₁.Ok S.p₁ a es ρ f₁ cs₁ g₁ ds₁
  right : s₂.Ok S.p₂ b es ρ f₂ cs₂ g₂ ds₂
  stack : Stacks S g₁ ds₁ g₂ ds₂

section
variable {S : Setting} {c : PairCert} {a b : Body} {es es' : List Entry}
  {s₁ s₂ s' : Side} {c' : Cur} {ρ ρ' : List LocalSlot} {m : MemoryState}
  {f₁ f₂ f' g₁ g₂ : FrameState} {cs₁ cs₂ ds₁ ds₂ : List FrameState}
  {cm : CallerMemory}

theorem Stacks.leaves : ∀ {cs₁ cs₂ : List FrameState} {f₁ f₂ : FrameState},
    Stacks S f₁ cs₁ f₂ cs₂ → ∀ c, c ∈ cs₁ → LeavesOnPanic S.p₁ c
  | [], _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, h, _, _ => absurd h id
  | c₁ :: cs₁, c₂ :: cs₂, _, _, h, c, hc => by
    cases hc with
    | head =>
      exact match h.1 with
      | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hW⟩ => hW.leaves
    | tail _ hc => exact Stacks.leaves h.2 c hc

theorem Stacks.same {f₁' f₂' : FrameState} (h₁ : SameRet f₁ f₁')
    (h₂ : SameRet f₂ f₂') (h : Stacks S f₁ cs₁ f₂ cs₂) :
    Stacks S f₁' cs₁ f₂' cs₂ := by
  cases cs₁ with
  | nil =>
    cases cs₂ with
    | nil => exact trivial
    | cons c cs => exact absurd h id
  | cons d₁ ds₁ =>
    cases cs₂ with
    | nil => exact absurd h id
    | cons d₂ ds₂ =>
      refine ⟨?_, h.2⟩
      exact match h.1 with
      | ⟨c, a, b, k₁, k₂, t₁, t₂, d, es, σ₁, σ₂, ρ, hW⟩ =>
        ⟨c, a, b, k₁, k₂, t₁, t₂, d, es, σ₁, σ₂, ρ, hW.pair, hW.left.same h₁,
          hW.right.same h₂, hW.leaves, hW.table, hW.next⟩

/-- A step of the original alone. -/
theorem Linked.stepL
    (h : Linked S c a b es s₁ s₂ ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂)
    (hS : Stepped [] S.p₁ (running a s₁.calls) f₁ cs₁ cm m es ρ es' c' ρ' f') :
    Linked S c a b es' (s₁.to c') s₂ ρ' m f' cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂ :=
  ⟨h.pair, hS.table, h.left.goes hS.cur hS.ret hS.tys hS.slots,
    h.right.grow hS.tys hS.slots, h.stack⟩

/-- A step of the replacement alone. -/
theorem Linked.stepR
    (h : Linked S c a b es s₁ s₂ ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂)
    (hS : Stepped [] S.p₂ (running b s₂.calls) f₂ cs₂ cm m es ρ es' c' ρ' f') :
    Linked S c a b es' s₁ (s₂.to c') ρ' m f₁ cs₁ f' cs₂ g₁ ds₁ g₂ ds₂ :=
  ⟨h.pair, hS.table, h.left.grow hS.tys hS.slots,
    h.right.goes hS.cur hS.ret hS.tys hS.slots, h.stack⟩

/-- The original enters or leaves a call alone. -/
theorem Linked.crossL
    (h : Linked S c a b es s₁ s₂ ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂)
    {branches : Bool} (hq : cross S.p₁.panicStrategy S.p₁.bodies branches a es
      s₁ = some (es', s')) (hN : NoFault S.p₁ ⟨f₁ :: cs₁, cm, m⟩) :
    ∃ ρ' f' cs', evalStepV2 S.p₁ ⟨f₁ :: cs₁, cm, m⟩ =
        .step ⟨f' :: cs', cm, m⟩ ∧
      Linked S c a b es' s' s₂ ρ' m f' cs' f₂ cs₂ g₁ ds₁ g₂ ds₂ :=
  match cross_ok hq h.table h.left hN with
  | ⟨ρ', f', cs', h1, h2, h3, h4, h5⟩ =>
    ⟨ρ', f', cs', h1, h.pair, h2, h5, h.right.grow h3 h4, h.stack⟩

/-- The replacement enters or leaves a call alone. -/
theorem Linked.crossR
    (h : Linked S c a b es s₁ s₂ ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂)
    {branches : Bool} (hq : cross S.p₂.panicStrategy S.p₂.bodies branches b es
      s₂ = some (es', s')) (hN : NoFault S.p₂ ⟨f₂ :: cs₂, cm, m⟩) :
    ∃ ρ' f' cs', evalStepV2 S.p₂ ⟨f₂ :: cs₂, cm, m⟩ =
        .step ⟨f' :: cs', cm, m⟩ ∧
      Linked S c a b es' s₁ s' ρ' m f₁ cs₁ f' cs' g₁ ds₁ g₂ ds₂ :=
  match cross_ok hq h.table h.right hN with
  | ⟨ρ', f', cs', h1, h2, h3, h4, h5⟩ =>
    ⟨ρ', f', cs', h1, h.pair, h2, h.left.grow h3 h4, h5, h.stack⟩

/-- The original enters a block. This is not a step. -/
theorem Linked.openL
    (h : Linked S c a b es s₁ s₂ ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂)
    (hc : c'.Ok S.p₁ (running a s₁.calls) es ρ f₁) :
    Linked S c a b es (s₁.to c') s₂ ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂ :=
  ⟨h.pair, h.table, ⟨hc, h.left.nest, h.left.noVt⟩, h.right, h.stack⟩

/-- The replacement enters a block. This is not a step. -/
theorem Linked.openR
    (h : Linked S c a b es s₁ s₂ ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂)
    (hc : c'.Ok S.p₂ (running b s₂.calls) es ρ f₂) :
    Linked S c a b es s₁ (s₂.to c') ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂ :=
  ⟨h.pair, h.table, h.left, ⟨hc, h.right.nest, h.right.noVt⟩, h.stack⟩

/-- `knownLoc` keeps the description of both sides true. -/
theorem Linked.known
    (h : Linked S c a b es s₁ s₂ ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂) :
    Linked S c a b es (s₁.known es) (s₂.known es) ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂
      ds₂ :=
  ⟨h.pair, h.table, h.left.known h.table, h.right.known h.table, h.stack⟩

theorem Linked.leaves
    (h : Linked S c a b es s₁ s₂ ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂) :
    ∀ c, c ∈ cs₁ → LeavesOnPanic S.p₁ c :=
  h.left.nest.leaves h.stack.leaves

/-- Neither side is in a call that it made alone. -/
theorem Linked.stacks {c₁ c₂ : Cur}
    (h : Linked S c a b es ⟨[], c₁⟩ ⟨[], c₂⟩ ρ m f₁ cs₁ f₂ cs₂ g₁ ds₁ g₂ ds₂) :
    Stacks S f₁ cs₁ f₂ cs₂ := by
  have h₁ : SameRet g₁ f₁ ∧ cs₁ = ds₁ := h.left.nest
  have h₂ : SameRet g₂ f₂ ∧ cs₂ = ds₂ := h.right.nest
  rw [h₁.2, h₂.2]
  exact h.stack.same h₁.1 h₂.1

/-- The state in which a comparison of two bodies starts. -/
theorem Linked.start {c₁ c₂ : Cur} (hP : IsPair S c a b)
    (hT : TableOk [] m es ρ) (h₁ : c₁.Ok S.p₁ a es ρ f₁)
    (h₂ : c₂.Ok S.p₂ b es ρ f₂) (h : Stacks S f₁ cs₁ f₂ cs₂) :
    Linked S c a b es ⟨[], c₁⟩ ⟨[], c₂⟩ ρ m f₁ cs₁ f₂ cs₂ f₁ cs₁ f₂ cs₂ :=
  ⟨hP, hT, ⟨h₁, ⟨SameRet.refl _, rfl⟩, hP.noVt₁⟩,
    ⟨h₂, ⟨SameRet.refl _, rfl⟩, hP.noVt₂⟩, h⟩

/-- A step after which more is known about the table. -/
theorem Stepped.learn {vt : List VTableDesc} {p : Program} {body : Body}
    {es'' : List Entry} (h : Stepped vt p body f₁ cs₁ cm m es ρ es' c' ρ' f')
    (hT : TableOk vt m es'' ρ') (hE : tysOf es'' = tysOf es') :
    Stepped vt p body f₁ cs₁ cm m es ρ es'' c' ρ' f' := by
  refine ⟨h.step, h.ret, hT, ?_, h.slots, h.cur.grow ?_ (Grows.refl _)⟩
  · rw [hE]; exact h.tys
  · rw [hE]; exact Grows.refl _

/-- An execution that returns does not fault now. -/
theorem Ends.noFault {p : Program} {n : Nat} {s : State} {o : TerminalOut}
    (h : Ends p n s o) : NoFault p s := by
  intro k hk
  cases n with
  | zero =>
    have h' : evalStepV2 p s = .done o := h
    rw [hk] at h'
    injection h'
  | succ n =>
    exact match h with
    | ⟨t, ht, _⟩ => by rw [hk] at ht; injection ht

/-- An execution that returns does not panic for good now. -/
theorem Ends.notLost {p : Program} {n : Nat} {s : State} {out : Out}
    (h : Ends p n s (.returned out)) (hL : Lost (evalStepV2 p s)) : False := by
  cases n with
  | zero => exact hL.returned out h
  | succ n =>
    exact match h with
    | ⟨t, ht, _⟩ => hL.step t ht

end

end Anneal.EquivV2
