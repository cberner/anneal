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
public import Anneal.EquivV2.Explore
public import Anneal.EquivV2.Value

public section

/-!
# When a description covers a state (`Anneal.EquivV2.Cover`)

A path may stop at a pair of blocks whose description `s` is true of the state
that it reached. `covers` decides this from the description of that state.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- `f` implies `f'`. -/
@[expose] def factLe : Fact → Fact → Bool
  | _, .none => true
  | .bool b, .bool b' => boolEq b b'
  | .is c, .is c' => Nat.beq c c'
  | .is c, .isNot cs => !isIn c cs
  | .isNot cs, .isNot cs' => cs'.all (fun c => isIn c cs)
  | .outside, .outside => true
  | _, _ => false

/-- The locals that a projection reads. -/
@[expose] def projRefs : List ProjectionElem → List LocalId
  | [] => []
  | .index k :: ps => k :: projRefs ps
  | _ :: ps => projRefs ps

/-- The locals that an operand reads. -/
@[expose] def opRefs : Operand → List LocalId
  | .copy pl | .move pl => pl.localId :: projRefs pl.projection
  | .constant _ => []

/-- `opRefs` for all operands. -/
@[expose] def opsRefs : List Operand → List LocalId
  | [] => []
  | a :: as => opRefs a ++ opsRefs as

/-- The locals that a right-hand side reads. -/
@[expose] def rvRefs : Rvalue → List LocalId
  | .use a | .useRetag a | .unaryOp _ a | .cast _ a _ | .repeat_ a _ _
  | .aggregateRangeTo _ a | .aggregateRangeFrom _ a
  | .aggregateOption _ _ (some a) => opRefs a
  | .binaryOp _ a b | .aggregateRange _ a b => opRefs a ++ opRefs b
  | .discriminant pl | .ref _ pl | .fakeAddressOf pl =>
    pl.localId :: projRefs pl.projection
  | .aggregateTuple as | .aggregateArray _ as | .aggregateStruct _ as
  | .aggregateAdtEnum _ _ as => opsRefs as
  | _ => []

/-- The entries that the computation of an entry reads. -/
@[expose] def keyRefs (e : Entry) : List Nat :=
  match e.key, e.call with
  | some (rv, _), _ => rvRefs rv
  | none, some (_, as) => opsRefs as
  | none, none => []

/-- Match the entries of a description, from entry `i` on, with entries of the
state. A description numbers its entries in the order in which its locals use
them, followed by the entries that these are computed from, and then by what it
knows about other values, such as the condition of a branch. Nothing relies on
this: `covers` checks the result. -/
@[expose] def pairUp : List Loc → List Loc → Nat → Option (List Nat)
  | l :: σ, l' :: σ', i =>
    match l with
    | .at i' =>
      match Nat.beq i i' with
      | false => pairUp σ σ' i
      | true =>
        match l', pairUp σ σ' (i + 1) with
        | .at j, some θ => some (j :: θ)
        | _, _ => none
    | _ => pairUp σ σ' i
  | _, _, _ => some []

/-- What the entries `js'` match if a computation reads `js` in the place of
`js'` in the description. The next number of the description is `n`. -/
@[expose] def pairRefs : List Nat → List Nat → Nat → List Nat × Nat
  | j' :: js', j :: js, n =>
    match Nat.beq j' n with
    | true =>
      match pairRefs js' js (n + 1) with
      | (θ, k) => (j :: θ, k)
    | false => pairRefs js' js n
  | _, _, n => ([], n)

/-- Match the entries that the matched entries are computed from. -/
@[expose] noncomputable def pairKeys (es : List Entry) :
    List Entry → List Nat → Nat → List Nat
  | e' :: es', j :: θ, n =>
    match nth es j with
    | some e =>
      match pairRefs (keyRefs e') (keyRefs e) n with
      | (θ', k) => j :: pairKeys es es' (θ ++ θ') k
    | none => j :: pairKeys es es' θ n
  | _, θ, _ => θ

/-- The position of `j` in `θ`, which starts at position `i`. -/
@[expose] def findIn (j : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | j' :: θ, i =>
    match Nat.beq j j' with
    | true => some i
    | false => findIn j θ (i + 1)

/-- Read the entries `es` of a state as entries of a description. -/
@[expose] noncomputable def backRen (es : List Entry) (θ : List Nat) : Ren where
  name j := findIn j θ 0
  tyOf j :=
    match nth es j with
    | some e => some e.ty
    | none => none
  imm j :=
    match nth es j with
    | some e => !e.mem
    | none => false
  mayMove _ := false
  mem j :=
    match nth es j with
    | some e => e.mem
    | none => false

/-- Whether the computation `k` of an entry of the state is the computation
`k'` of the description. -/
@[expose] noncomputable def keyLe (r : Ren) (d : MirTy) :
    Option (Rvalue × Bool) → Option (Rvalue × Bool) → Bool
  | _, none => true
  | some (rv, _), some (rv', st) =>
    (match rnRvalue r d rv with
      | some (rv'', []) => rvalueEq rv' rv''
      | _ => false) &&
    match st with
    | true => stableRvalue r rv
    | false => true
  | none, some _ => false

/-- Whether the core operation `c` of an entry of the state is the operation
`c'` of the description. -/
@[expose] noncomputable def callLe (r : Ren) :
    Option (CoreCallOp × List Operand) → Option (CoreCallOp × List Operand) →
      Bool
  | _, none => true
  | some (op, as), some (op', as') => coreEq op op' &&
    match rnArgs r as with
    | some (as'', []) => listEq operandEq as' as''
    | _ => false
  | none, some _ => false

/-- Whether what `e'` says is true of a slot that `e` describes. -/
@[expose] noncomputable def entryLe (r : Ren) (e e' : Entry) : Bool :=
  MirTy.beq e'.ty e.ty && (boolEq e'.mem e.mem &&
    match e.mem with
    | true => true
    | false => factLe e.fact e'.fact && (keyLe r e.ty e.key e'.key &&
        callLe r e.call e'.call))

/-- Whether something is known about a value that is computed from others. -/
@[expose] def isKnown (e : Entry) : Bool :=
  match e.fact, keyRefs e with
  | .none, _ | .outside, _ | _, [] => false
  | _, _ :: _ => true

/-- The first entry of the state, from entry `j` on, that says what `e'`
does. -/
@[expose] noncomputable def findSame (r : Ren) (e' : Entry) :
    List Entry → Nat → Option Nat
  | [], _ => none
  | e :: es, j =>
    match isKnown e && entryLe r e e' with
    | true => some j
    | false => findSame r e' es (j + 1)

/-- Match what a description knows about other values. -/
@[expose] noncomputable def pairFacts (es : List Entry) (r : Ren) :
    List Entry → List Nat
  | [] => []
  | e' :: es' =>
    match findSame r e' es 0 with
    | some j => j :: pairFacts es r es'
    | none => []

/-- Match all entries of a description whose locals match `θ`. -/
@[expose] noncomputable def pairRest (es es' : List Entry) (θ : List Nat) :
    List Nat :=
  match pairKeys es es' θ θ.length with
  | θ' => θ' ++ pairFacts es (backRen es θ') (es'.drop θ'.length)

/-- `entryLe` for all entries of a description. -/
@[expose] noncomputable def entriesLe (es : List Entry) (r : Ren) :
    List Entry → List Nat → Bool
  | [], [] => true
  | e' :: es', j :: θ =>
    (match nth es j with
      | some e => entryLe r e e'
      | none => false) && entriesLe es r es' θ
  | _, _ => false

/-- Whether `l'` is true of a slot that `l` describes. -/
@[expose] noncomputable def locLe (es : List Entry) (θ : List Nat) :
    Loc → Loc → Bool
  | _, .any => true
  | l, .plain => notMem es l
  | l, .live => isOpen es l
  | .dead, .dead => true
  | .uninit, .uninit => true
  | .at j, .at i =>
    match nth θ i with
    | some j' => Nat.beq j j'
    | none => false
  | _, _ => false

/-- `locLe` for all locals. -/
@[expose] noncomputable def locsLe (es : List Entry) (θ : List Nat) :
    List Loc → List Loc → Bool
  | [], [] => true
  | l :: σ, l' :: σ' => locLe es θ l l' && locsLe es θ σ σ'
  | _, _ => false

/-- Whether the description `s` is true of the state that `es`, `σ₁` and `σ₂`
describe. -/
@[expose] noncomputable def covers (s : Sync) (es : List Entry)
    (σ₁ σ₂ : List Loc) : Bool :=
  match pairUp (s.σ₁ ++ s.σ₂) (σ₁ ++ σ₂) 0 with
  | none => false
  | some θ₀ =>
    match pairRest es s.es θ₀ with
    | θ => locsLe es θ σ₁ s.σ₁ && (locsLe es θ σ₂ s.σ₂ &&
        entriesLe es (backRen es θ) s.es θ)

/-- The slots of the matched entries. -/
@[expose] noncomputable def pick (ρ : List LocalSlot) (θ : List Nat) :
    List LocalSlot :=
  θ.map (fun j =>
    match Trusted.MirSemantics.getElem? ρ j with
    | some s => s
    | none => .dead)

theorem pick_get {ρ : List LocalSlot} {θ : List Nat} {i j : Nat}
    {s : LocalSlot} (hi : Trusted.MirSemantics.getElem? θ i = some j)
    (hj : Trusted.MirSemantics.getElem? ρ j = some s) :
    Trusted.MirSemantics.getElem? (pick ρ θ) i = some s := by
  unfold pick
  rw [AutoV2.getElem?_map, hi]
  change some (match Trusted.MirSemantics.getElem? ρ j with
    | some s => s
    | none => LocalSlot.dead) = _
  rw [hj]

theorem pick_mem {ρ : List LocalSlot} {θ : List Nat} {i : Nat} {p : MemPlace}
    (h : Trusted.MirSemantics.getElem? (pick ρ θ) i = some (.indirect p)) :
    ∃ j, Trusted.MirSemantics.getElem? ρ j = some (.indirect p) := by
  unfold pick at h
  rw [AutoV2.getElem?_map] at h
  cases hi : Trusted.MirSemantics.getElem? θ i with
  | none => rw [hi] at h; injection h
  | some j =>
    rw [hi] at h
    have h : some (match Trusted.MirSemantics.getElem? ρ j with
      | some s => s
      | none => LocalSlot.dead) = some (.indirect p) := h
    injection h with h
    cases hj : Trusted.MirSemantics.getElem? ρ j with
    | none => rw [hj] at h; injection h
    | some s => rw [hj] at h; exact ⟨j, hj.trans (congrArg some h)⟩

theorem findIn_ok {j : Nat} : ∀ {θ : List Nat} {n r : Nat},
    findIn j θ n = some r → ∃ i, r = n + i ∧
      Trusted.MirSemantics.getElem? θ i = some j
  | [], _, _, h => by injection h
  | j' :: θ, n, r, h => by
    unfold findIn at h
    cases hb : Nat.beq j j' with
    | true =>
      rw [hb] at h
      injection h with h
      rw [← nat_eq_of_beq hb]
      exact ⟨0, h.symm, rfl⟩
    | false =>
      rw [hb] at h
      exact match findIn_ok h with
      | ⟨i, h1, h2⟩ => ⟨i + 1, h1.trans (Nat.add_right_comm n 1 i), h2⟩

theorem isIn_all {cs : List Nat} : ∀ {cs' : List Nat} {c : Nat},
    cs'.all (fun c => isIn c cs) = true → isIn c cs' = true →
      isIn c cs = true
  | [], _, _, h => by injection h
  | c' :: cs', c, h, hc => by
    have h' : (isIn c' cs && cs'.all (fun c => isIn c cs)) = true := h
    rw [isIn_cons] at hc
    cases hb : Nat.beq c c' with
    | true => rw [nat_eq_of_beq hb]; exact bool_and_left h'
    | false => rw [hb] at hc; exact isIn_all (bool_and_right h') hc

theorem factLe_ok {f f' : Fact} {v : Val} (h : factLe f f' = true)
    (hf : f.Holds v) : f'.Holds v := by
  cases f' with
  | none => exact trivial
  | bool b =>
    cases f with
    | bool b' => rw [← boolEq_sound h]; exact hf
    | _ => injection h
  | is c =>
    cases f with
    | is c' => rw [← nat_eq_of_beq h]; exact hf
    | _ => injection h
  | isNot cs =>
    cases f with
    | is c =>
      exact match hf with
      | ⟨sv, h1, h2⟩ => by
        refine ⟨sv, h1, fun c' hc hcc => ?_⟩
        have hNo := bool_not_true_eq_false h
        rw [← h2, hcc, hc] at hNo
        injection hNo
    | isNot cs' =>
      exact match hf with
      | ⟨sv, h1, h2⟩ => ⟨sv, h1, fun c hc => h2 c (isIn_all h hc)⟩
    | _ => injection h
  | outside => exact trivial

theorem entriesLe_get {es : List Entry} {r : Ren} : ∀ {es' : List Entry}
    {θ : List Nat}, entriesLe es r es' θ = true →
      es'.length = θ.length ∧ ∀ {i : Nat} {e' : Entry},
        Trusted.MirSemantics.getElem? es' i = some e' → ∃ j e,
          Trusted.MirSemantics.getElem? θ i = some j ∧
          Trusted.MirSemantics.getElem? es j = some e ∧
          entryLe r e e' = true
  | [], [], _ => ⟨rfl, fun h => (by injection h)⟩
  | [], _ :: _, h => by injection h
  | _ :: _, [], h => by injection h
  | e' :: es', j :: θ, h => by
    have ih := entriesLe_get (bool_and_right h)
    refine ⟨congrArg Nat.succ ih.1, fun {i e''} hi => ?_⟩
    cases i with
    | zero =>
      injection hi with hi
      subst hi
      have h1 := bool_and_left h
      cases he : Trusted.MirSemantics.getElem? es j with
      | none => rw [nth_eq, he] at h1; injection h1
      | some e => rw [nth_eq, he] at h1; exact ⟨j, e, rfl, he, h1⟩
    | succ i => exact ih.2 (i := i) hi

theorem locsLe_get {es : List Entry} {θ : List Nat} : ∀ {σ σ' : List Loc},
    locsLe es θ σ σ' = true → σ'.length = σ.length ∧
      ∀ {k : Nat} {l' : Loc}, Trusted.MirSemantics.getElem? σ' k = some l' →
        ∃ l, Trusted.MirSemantics.getElem? σ k = some l ∧
          locLe es θ l l' = true
  | [], [], _ => ⟨rfl, fun h => (by injection h)⟩
  | [], _ :: _, h => by injection h
  | _ :: _, [], h => by injection h
  | l :: σ, l' :: σ', h => by
    have ih := locsLe_get (bool_and_right h)
    refine ⟨congrArg Nat.succ ih.1, fun {k l''} hk => ?_⟩
    cases k with
    | zero =>
      injection hk with hk
      subst hk
      exact ⟨l, rfl, bool_and_left h⟩
    | succ k => exact ih.2 (k := k) hk

section
variable {vt : List VTableDesc} {m : MemoryState} {es es' : List Entry}
  {ρ : List LocalSlot} {θ : List Nat}

/-- An entry of a state and the matching entry of the description. -/
theorem entriesLe_ty (h : entriesLe es (backRen es θ) es' θ = true)
    {i j : Nat} {e : Entry}
    (hi : Trusted.MirSemantics.getElem? θ i = some j)
    (hj : Trusted.MirSemantics.getElem? es j = some e) :
    Trusted.MirSemantics.getElem? (tysOf es') i = some e.ty := by
  have hG := entriesLe_get h
  have hlt := AutoV2.lt_of_getElem? hi
  rw [← hG.1] at hlt
  exact match AutoV2.getElem?_of_lt hlt with
  | ⟨e', he'⟩ => by
    exact match hG.2 he' with
    | ⟨j', e0, h1, h2, h3⟩ => by
      rw [hi] at h1
      injection h1 with h1
      subst h1
      rw [hj] at h2
      injection h2 with h2
      subst h2
      rw [tysOf_get he', AutoV2.mirTy_beq_sound _ _ (bool_and_left h3)]

/-- The entries of a state, read as entries of the description. -/
theorem back_sees (hT : TableOk vt m es ρ)
    (h : entriesLe es (backRen es θ) es' θ = true) {τ' : List MirTy}
    {ρ' : List LocalSlot} (hτ : Grows (tysOf es') τ')
    (hρ : Grows (pick ρ θ) ρ') :
    Sees (backRen es θ) (tysOf es) ρ τ' ρ' where
  ty {j i t} hn ht := by
    exact match findIn_ok hn, tysOf_inv ht with
    | ⟨i', h1, h2⟩, ⟨e, h3, h4⟩ => by
      rw [Nat.zero_add] at h1
      subst h1
      subst h4
      exact hτ (entriesLe_ty h h2 h3)
  slot {j i s} hn hs := by
    exact match findIn_ok hn with
    | ⟨i', h1, h2⟩ => by
      rw [Nat.zero_add] at h1
      subst h1
      exact hρ (pick_get h2 hs)
  tyOf {j t} ht := by
    unfold backRen at ht
    dsimp only at ht
    cases he : Trusted.MirSemantics.getElem? es j with
    | none => rw [nth_eq, he] at ht; injection ht
    | some e =>
      rw [nth_eq, he] at ht
      injection ht with ht
      subst ht
      exact tysOf_get he
  imm {j} hi := by
    unfold backRen at hi
    dsimp only at hi
    cases he : Trusted.MirSemantics.getElem? es j with
    | none => rw [nth_eq, he] at hi; injection hi
    | some e =>
      rw [nth_eq, he] at hi
      exact match hT.slot he with
      | ⟨s, h1, h2⟩ => by
        unfold Entry.Ok at h2
        rw [bool_not_true_eq_false hi] at h2
        exact match h2 with
        | ⟨v, hv, _⟩ => by subst hv; exact not_mem h1
  move hm := by injection hm
  mem {j} hi := by
    unfold backRen at hi
    dsimp only at hi
    cases he : Trusted.MirSemantics.getElem? es j with
    | none => rw [nth_eq, he] at hi; injection hi
    | some e =>
      rw [nth_eq, he] at hi
      exact match hT.slot he with
      | ⟨s, h1, h2⟩ => by
        unfold Entry.Ok at h2
        rw [show e.mem = true from hi] at h2
        exact match h2 with
        | ⟨p, hp⟩ => by subst hp; exact ⟨p, h1⟩

theorem keyLe_inv {r : Ren} {d : MirTy} {k : Option (Rvalue × Bool)}
    {rv' : Rvalue} {st : Bool} (h : keyLe r d k (some (rv', st)) = true) :
    ∃ rv st₀, k = some (rv, st₀) ∧ rnRvalue r d rv = some (rv', []) ∧
      (st = true → stableRvalue r rv = true) := by
  cases k with
  | none => injection h
  | some q =>
    exact match q, h with
    | (rv, st₀), h => by
      unfold keyLe at h
      dsimp only at h
      have h1 := bool_and_left h
      have h2 := bool_and_right h
      cases hr : rnRvalue r d rv with
      | none => rw [hr] at h1; injection h1
      | some q =>
        exact match q, hr with
        | (rv'', []), hr => by
          rw [hr] at h1
          have hE := rvalueEq_sound h1
          subst hE
          refine ⟨rv, st₀, rfl, hr, fun hst => ?_⟩
          rw [hst] at h2
          exact h2
        | (_, _ :: _), hr => by rw [hr] at h1; injection h1

theorem callLe_inv {r : Ren} {c : Option (CoreCallOp × List Operand)}
    {op : CoreCallOp} {as' : List Operand}
    (h : callLe r c (some (op, as')) = true) :
    ∃ as, c = some (op, as) ∧ rnArgs r as = some (as', []) := by
  cases c with
  | none => injection h
  | some q =>
    exact match q, h with
    | (op', as), h => by
      unfold callLe at h
      dsimp only at h
      have hO := coreEq_sound (bool_and_left h)
      subst hO
      have h1 := bool_and_right h
      cases hr : rnArgs r as with
      | none => rw [hr] at h1; injection h1
      | some q =>
        exact match q, hr with
        | (as'', []), hr => by
          rw [hr] at h1
          have hE := listEq_sound operandEq_sound h1
          subst hE
          exact ⟨as, rfl, hr⟩
        | (_, _ :: _), hr => by rw [hr] at h1; injection h1

/-- The description is true of the matched slots. -/
theorem entriesLe_ok (hT : TableOk vt m es ρ)
    (h : entriesLe es (backRen es θ) es' θ = true) :
    TableOk vt m es' (pick ρ θ) := by
  have hG := entriesLe_get h
  refine ⟨?_, fun {i e'} hi => ?_, fun {i e' v} hi hO hv => ?_⟩
  · rw [hG.1]
    unfold pick
    have hLen : ∀ {α β : Type} (f : α → β) (xs : List α),
        (xs.map f).length = xs.length := by
      intro α β f xs
      induction xs with
      | nil => rfl
      | cons x xs ih => exact congrArg Nat.succ ih
    exact hLen _ θ
  · exact match hG.2 hi with
    | ⟨j, e, h1, h2, h3⟩ => by
      exact match hT.slot h2 with
      | ⟨s, h4, h5⟩ => by
        refine ⟨s, pick_get h1 h4, ?_⟩
        have hTy := AutoV2.mirTy_beq_sound _ _ (bool_and_left h3)
        have h6 := bool_and_right h3
        have hMem := boolEq_sound (bool_and_left h6)
        have h7 := bool_and_right h6
        unfold Entry.Ok at h5
        unfold Entry.Ok
        rw [hMem, hTy]
        cases hM : e.mem with
        | true => rw [hM] at h5; exact h5
        | false =>
          rw [hM] at h5 h7
          exact match h5 with
          | ⟨v, h8, h9, h10, h11⟩ => by
            have h12 := bool_and_right h7
            refine ⟨v, h8, h9, factLe_ok (bool_and_left h7) h10,
              fun {rv' st} hk => ?_, fun {op as'} hk => ?_⟩
            · have hKey := bool_and_left h12
              rw [hk] at hKey
              exact match keyLe_inv hKey with
              | ⟨rv, st₀, h12, h13, h14⟩ => by
                intro τ' ρ' m' hτ hρ hm
                refine (rvalue_rn (back_sees hT h hτ hρ) h13 ?_
                  (h11.1 h12 _ _ m (Grows.refl _) (Grows.refl _)
                    (.inl rfl))).2.2
                exact match hm with
                | .inl hm => .inl hm
                | .inr hst => .inr (h14 hst)
            · have hCall := bool_and_right h12
              rw [hk] at hCall
              exact match callLe_inv hCall with
              | ⟨as, h13, h14⟩ => by
                exact match h11.2 h13 with
                | ⟨vs, h15, h16⟩ => by
                  refine ⟨vs, h15, fun τ' ρ' hτ hρ => ?_⟩
                  exact (args_rn (back_sees hT h hτ hρ) h14 (.inl rfl)
                    (h16 _ _ (Grows.refl _) (Grows.refl _))).2.2
  · exact match hG.2 hi with
    | ⟨j, e, h1, h2, h3⟩ => by
      exact match hT.slot h2 with
      | ⟨s, h4, h5⟩ => by
        rw [pick_get h1 h4] at hv
        injection hv with hv
        subst hv
        have h7 := bool_and_right (bool_and_right h3)
        cases hM : e.mem with
        | true =>
          unfold Entry.Ok at h5
          rw [hM] at h5
          exact match h5 with
          | ⟨p, hp⟩ => nomatch hp
        | false =>
          rw [hM] at h7
          have h8 := bool_and_left h7
          rw [hO] at h8
          have hF : e.fact = .outside := by
            cases hf : e.fact with
            | outside => rfl
            | _ => rw [hf] at h8; injection h8
          have hOld : Outside m ρ v := hT.outside h2 hF h4
          exact fun ha => ⟨(hOld ha).1, fun hk =>
            match pick_mem hk with | ⟨_, h9⟩ => (hOld ha).2 h9⟩

/-- The description is true of the locals. -/
theorem locsLe_ok (hT : TableOk vt m es ρ)
    (h : entriesLe es (backRen es θ) es' θ = true) {tys : List MirTy}
    {ls : List LocalSlot} {σ σ' : List Loc}
    (hTr : Tracks tys ls σ (tysOf es) ρ) (hl : locsLe es θ σ σ' = true) :
    Tracks tys ls σ' (tysOf es') (pick ρ θ) := by
  have hG := locsLe_get hl
  refine ⟨hG.1.trans hTr.len, fun {k l'} hk => ?_⟩
  exact match hG.2 hk with
  | ⟨l, h1, h2⟩ => by
    have hL := hTr.loc h1
    cases l' with
    | any => exact trivial
    | plain =>
      have hn : notMem es l = true := by cases l <;> exact h2
      intro p hp
      exact notMem_ok hT hTr h1 hn hp p rfl
    | live =>
      have hn : isOpen es l = true := by cases l <;> exact h2
      exact isOpen_ok hT hTr h1 hn
    | dead =>
      cases l with
      | dead => exact hL
      | _ => injection h2
    | uninit =>
      cases l with
      | uninit => exact hL
      | _ => injection h2
    | «at» i =>
      cases l with
      | «at» j =>
        unfold locLe at h2
        dsimp only at h2
        cases hi : Trusted.MirSemantics.getElem? θ i with
        | none => rw [nth_eq, hi] at h2; injection h2
        | some j' =>
          rw [nth_eq, hi] at h2
          have hj := nat_eq_of_beq h2
          subst hj
          exact match hL with
          | ⟨t, s, h3, h4, h5, h6⟩ => by
            exact match tysOf_inv h4 with
            | ⟨e, h7, h8⟩ => by
              subst h8
              exact ⟨e.ty, s, h3, entriesLe_ty h hi h7, h5, pick_get hi h6⟩
      | _ => injection h2
    | part i => cases l <;> injection h2

/-- A description that `covers` accepts is true of the state. -/
theorem covers_ok (hT : TableOk vt m es ρ) {s : Sync}
    {tys₁ tys₂ : List MirTy} {ls₁ ls₂ : List LocalSlot} {σ₁ σ₂ : List Loc}
    (h₁ : Tracks tys₁ ls₁ σ₁ (tysOf es) ρ)
    (h₂ : Tracks tys₂ ls₂ σ₂ (tysOf es) ρ) (h : covers s es σ₁ σ₂ = true) :
    ∃ ρ', TableOk vt m s.es ρ' ∧ Tracks tys₁ ls₁ s.σ₁ (tysOf s.es) ρ' ∧
      Tracks tys₂ ls₂ s.σ₂ (tysOf s.es) ρ' := by
  unfold covers at h
  cases hθ : pairUp (s.σ₁ ++ s.σ₂) (σ₁ ++ σ₂) 0 with
  | none => rw [hθ] at h; injection h
  | some θ₀ =>
    rw [hθ] at h
    have hE := bool_and_right (bool_and_right h)
    exact ⟨pick ρ (pairRest es s.es θ₀), entriesLe_ok hT hE,
      locsLe_ok hT hE h₁ (bool_and_left h),
      locsLe_ok hT hE h₂ (bool_and_left (bool_and_right h))⟩

end

end Anneal.EquivV2
