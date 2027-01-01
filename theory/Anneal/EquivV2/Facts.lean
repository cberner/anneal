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
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Branch
public import Anneal.AutoV2.Bytes
public import Anneal.AutoV2.Ints
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Lists
public import Anneal.EquivV2.Jump
public import Anneal.EquivV2.Negated

public section

/-!
# What a branch tells about a value (`Anneal.EquivV2.Facts`)

A branch and an assertion read an entry of the table. On each path that follows
them, more is known about that entry.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Replace what is known about entry `n`. -/
@[expose] def setFact : Nat → Fact → List Entry → List Entry
  | _, _, [] => []
  | 0, f, e :: es => { e with fact := f } :: es
  | n + 1, f, e :: es => e :: setFact n f es

/-- Whether a constant has a value of its type that does not depend on
memory. -/
@[expose] noncomputable def constValid (c : ConstOperand) : Bool :=
  constOk c &&
    match evalOperandToSlotV2 [] [] .empty (.constant c) with
    | .ok (_, some v, _, _) => checkValV2 v c.ty
    | _ => false

/-- The entry of the value of an operand, and the locals that it moves. -/
@[expose] noncomputable def readEntry (es : List Entry) (σ : List Loc) :
    Operand → Option (List Entry × Nat × List LocalId)
  | .constant c =>
    match constValid c with
    | true =>
      let r := intern es c.ty (.use (.constant c)) true
      some (r.1, r.2, [])
    | false => none
  | .copy pl =>
    match pl.projection, entryOf es σ pl.localId with
    | [], some (n, e) =>
      match e.mem with
      | false => some (es, n, [])
      | true => none
    | _, _ => none
  | .move pl =>
    match pl.projection, entryOf es σ pl.localId with
    | [], some (n, e) =>
      match !e.mem && startsEmpty e.ty with
      | true => some (es, n, [pl.localId])
      | false => none
    | _, _ => none

/-- The cases of a branch on the integer in entry `n`: what is then known, and
the target. `seen` are the values of earlier cases. -/
@[expose] noncomputable def intCases (w : IntWidth) (es : List Entry) (n : Nat)
    (f : Fact) (otherwise : BasicBlockId) :
    List (BitVec 128 × BasicBlockId) → List Nat →
      List (List Entry × BasicBlockId)
  | [], seen =>
    match f with
    | .is _ => [(es, otherwise)]
    | .isNot cs => [(setFact n (.isNot (seen ++ cs)) es, otherwise)]
    | .none | .bool _ | .outside =>
      [(setFact n (.isNot seen) es, otherwise)]
  | (bits, t) :: rest, seen =>
    let c := (truncateBits w bits).toNat
    match f with
    | .is c' =>
      match Nat.beq c' c with
      | true => [(es, t)]
      | false => intCases w es n f otherwise rest seen
    | .isNot cs =>
      match isIn c cs with
      | true => intCases w es n f otherwise rest seen
      | false => (setFact n (.is c) es, t) ::
          intCases w es n f otherwise rest (c :: seen)
    | .none | .bool _ | .outside => (setFact n (.is c) es, t) ::
        intCases w es n f otherwise rest (c :: seen)

/-- The case of a branch on the boolean `b`. -/
@[expose] noncomputable def boolCase (es : List Entry) (n : Nat)
    (targets : SwitchTargets) (b : Bool) : List (List Entry × BasicBlockId) :=
  match evalBoolSwitchBranches b targets.otherwise targets.branches with
  | .ok t => [(setFact n (.bool b) es, t)]
  | .error _ => []

/-- The cases of a branch on entry `n`. -/
@[expose] noncomputable def branchCases (es : List Entry) (n : Nat)
    (targets : SwitchTargets) : Option (List (List Entry × BasicBlockId)) :=
  match nth es n with
  | none => none
  | some e =>
    match e.mem, e.ty with
    | false, .bool =>
      match factAt es n with
      | .bool b => some (boolCase es n targets b)
      | _ => some (boolCase es n targets true ++ boolCase es n targets false)
    | false, .int w _ =>
      some (intCases w es n e.fact targets.otherwise targets.branches [])
    | _, _ => none

/-- Whether entry `n` is known to be the boolean `b`. -/
@[expose] noncomputable def isBool (es : List Entry) (n : Nat) (b : Bool) :
    Bool :=
  match factAt es n with
  | .bool b' => boolEq b b'
  | _ => false

section
variable {vt : List VTableDesc} {m : MemoryState} {es es' : List Entry}
  {ρ : List LocalSlot} {tys : List MirTy} {ls : List LocalSlot} {σ : List Loc}

theorem setFact_get {f : Fact} : ∀ {n k : Nat} {es : List Entry} {e : Entry},
    Trusted.MirSemantics.getElem? (setFact n f es) k = some e →
      ∃ e', Trusted.MirSemantics.getElem? es k = some e' ∧
        (k = n ∧ e = { e' with fact := f } ∨ e = e')
  | 0, _, [], _, h | _ + 1, _, [], _, h => by injection h
  | 0, 0, e' :: _, _, h => by
    injection h with h
    exact ⟨e', rfl, .inl ⟨rfl, h.symm⟩⟩
  | 0, _ + 1, _ :: _, e, h => ⟨e, h, .inr rfl⟩
  | _ + 1, 0, e' :: _, _, h => by
    injection h with h
    exact ⟨e', rfl, .inr h.symm⟩
  | n + 1, k + 1, _ :: es, _, h => by
    exact match setFact_get (n := n) (k := k) (es := es) h with
    | ⟨e', h1, h2⟩ => ⟨e', h1, match h2 with
      | .inl ⟨h3, h4⟩ => .inl ⟨congrArg Nat.succ h3, h4⟩
      | .inr h3 => .inr h3⟩

theorem setFact_length {f : Fact} : ∀ (n : Nat) (es : List Entry),
    (setFact n f es).length = es.length
  | 0, [] | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | n + 1, _ :: es => congrArg Nat.succ (setFact_length n es)

theorem tysOf_setFact {f : Fact} : ∀ (n : Nat) (es : List Entry),
    tysOf (setFact n f es) = tysOf es
  | 0, [] | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | n + 1, e :: es => congrArg (List.cons e.ty) (tysOf_setFact n es)

/-- Learn a fact about a value. -/
theorem setFact_ok (h : TableOk vt m es ρ) {n : Nat} {v : Val} {f : Fact}
    (hs : Trusted.MirSemantics.getElem? ρ n = some (.immediate (some v)))
    (hf : f.Holds v) (hN : f ≠ .outside) :
    TableOk vt m (setFact n f es) ρ := by
  refine ⟨h.len.trans (setFact_length n es).symm, fun {k e} hk => ?_,
    fun {k e w} hk hO hw => match setFact_get hk with
      | ⟨_, h1, .inr h2⟩ => by subst h2; exact h.outside h1 hO hw
      | ⟨_, _, .inl ⟨_, h2⟩⟩ => by subst h2; exact absurd hO hN⟩
  rw [tysOf_setFact]
  exact match setFact_get hk with
  | ⟨e', h1, h2⟩ => by
    exact match h.slot h1 with
    | ⟨s, h3, h4⟩ => by
      refine ⟨s, h3, ?_⟩
      exact match h2 with
      | .inr h5 => by subst h5; exact h4
      | .inl ⟨h5, h6⟩ => by
        subst h5
        subst h6
        rw [hs] at h3
        injection h3 with h3
        subst h3
        unfold Entry.Ok at h4
        unfold Entry.Ok
        dsimp only
        cases hM : e'.mem with
        | true =>
          rw [hM] at h4
          exact match h4 with
          | ⟨p, hp⟩ => nomatch hp
        | false =>
          rw [hM] at h4
          exact match h4 with
          | ⟨w, h7, h8, _, h9⟩ => by
            injection h7 with h7
            injection h7 with h7
            subst h7
            exact ⟨v, rfl, h8, hf, h9⟩

/-- The entry of a value that is not in memory. -/
theorem entry_value (h : TableOk vt m es ρ) {n : Nat} {v : Val}
    (hs : Trusted.MirSemantics.getElem? ρ n = some (.immediate (some v))) :
    ∃ e, Trusted.MirSemantics.getElem? es n = some e ∧ e.mem = false ∧
      checkValV2 v e.ty = true ∧ e.fact.Holds v := by
  have hlt := AutoV2.lt_of_getElem? hs
  rw [h.len] at hlt
  exact match AutoV2.getElem?_of_lt hlt with
  | ⟨e, he⟩ => by
    refine ⟨e, he, ?_⟩
    exact match h.slot he with
    | ⟨s, h1, h2⟩ => by
      rw [hs] at h1
      injection h1 with h1
      subst h1
      unfold Entry.Ok at h2
      cases hM : e.mem with
      | true =>
        rw [hM] at h2
        exact match h2 with
        | ⟨p, hp⟩ => nomatch hp
      | false =>
        rw [hM] at h2
        exact match h2 with
        | ⟨w, h7, h8, h9, _⟩ => by
          injection h7 with h7
          injection h7 with h7
          subst h7
          exact ⟨rfl, h8, h9⟩

/-- An operand that a branch or an assertion reads is entry `n`. -/
structure Read (vt : List VTableDesc) (m : MemoryState) (tys : List MirTy)
    (es : List Entry) (ρ : List LocalSlot) (es' : List Entry) (σ' : List Loc)
    (ls' ρ' : List LocalSlot) (n : Nat) (v : Val) : Prop
    extends Next vt m tys es ρ es' σ' ls' ρ' where
  value : Trusted.MirSemantics.getElem? ρ' n = some (.immediate (some v))

theorem const_computes (τ : List MirTy) (ρ : List LocalSlot)
    {c : ConstOperand} (hc : constValid c = true)
    {v : Val} {t : MirTy} {ls1 : List LocalSlot} {m1 : MemoryState}
    (he : evalOperandToSlotV2 tys ls m (.constant c) =
      .ok (t, some v, ls1, m1)) :
    ls1 = ls ∧ m1 = m ∧ checkValV2 v c.ty = true ∧
      Computes vt m τ ρ c.ty (.use (.constant c)) true v := by
  have hOk := bool_and_left hc
  have hv := bool_and_right hc
  have ht := const_ty tys ls m hOk he
  subst ht
  have hR := const_relist [] tys [] ls .empty m hOk
  rw [he] at hR
  cases hE : evalOperandToSlotV2 [] [] .empty (.constant c) with
  | error k => rw [hE] at hR; injection hR
  | ok q =>
    exact match q, hE with
    | (t', o, l, mm), hE => by
      rw [hE] at hR
      injection hR with hR
      injection hR with h1 hR
      injection hR with h2 hR
      injection hR with h3 h4
      subst h1
      subst h2
      subst h3
      subst h4
      rw [hE] at hv
      refine ⟨rfl, rfl, hv, fun τ' ρ' m' _ _ _ => ?_⟩
      unfold evalRvalueV2
      dsimp only
      rw [const_relist [] τ' [] ρ' .empty m' hOk, hE]
      change (if !MirTy.beq c.ty c.ty then _ else _) = _
      rw [AutoV2.mirTy_beq_refl]
      rfl

theorem readEntry_ok (hT : TableOk vt m es ρ)
    (h : Tracks tys ls σ (tysOf es) ρ) {op : Operand} {n : Nat}
    {js : List LocalId} (hr : readEntry es σ op = some (es', n, js)) {v : Val}
    {ls1 : List LocalSlot} {m1 : MemoryState}
    (he : evalPrimitiveOperandV2 tys ls m op = .ok (v, ls1, m1)) :
    m1 = m ∧ ∃ ρ', Read vt m tys es ρ es' (takeOut js σ) ls1 ρ' n v := by
  exact match prim_inv he with
  | ⟨t, hE⟩ => by
    have hLocal : ∀ {k n' : Nat} {e : Entry} {b : Bool},
        entryOf es σ k = some (n', e) → e.mem = false →
        (b = true → startsEmpty e.ty = true) →
        readPlaceV2 tys ls m b ⟨k, []⟩ = .ok (t, some v, ls1, m1) →
        m1 = m ∧ Read vt m tys es ρ es
          (takeOut (match b with | true => [k] | false => []) σ) ls1 ρ n' v := by
      intro k n' e b hk hM hb hE
      exact match h.entry hT hk with
      | ⟨s, h1, h2, h3, h4⟩ => by
        unfold Entry.Ok at h4
        rw [hM] at h4
        exact match h4 with
        | ⟨w, h5, _⟩ => by
          subst h5
          rw [readPlace_imm m b h2, h1] at hE
          dsimp only at hE
          cases hS : unsupportedLocalReadV2 b e.ty with
          | true => rw [hS] at hE; injection hE
          | false =>
            rw [hS] at hE
            cases b with
            | false =>
              injection hE with hE
              injection hE with _ hE
              injection hE with h6 hE
              injection hE with h7 h8
              injection h6 with h6
              subst h6
              subst h7
              subst h8
              exact ⟨rfl, ⟨hT, h, Grows.refl _, Grows.refl _⟩, h3⟩
            | true =>
              rw [startsEmpty_ok (hb rfl)] at hE
              change (match Trusted.MirSemantics.setElem? ls k
                (.immediate none) with
                | some ls1 => _
                | none => _) = _ at hE
              cases hSet : Trusted.MirSemantics.setElem? ls k
                  (.immediate none) with
              | none => rw [hSet] at hE; injection hE
              | some ls2 =>
                rw [hSet] at hE
                injection hE with hE
                injection hE with _ hE
                injection hE with h6 hE
                injection hE with h7 h8
                injection h6 with h6
                subst h6
                subst h7
                subst h8
                exact ⟨rfl, ⟨hT, h.moved (moved_one hSet), Grows.refl _,
                  Grows.refl _⟩, h3⟩
    cases op with
    | constant c =>
      unfold readEntry at hr
      dsimp only at hr
      cases hc : constValid c with
      | false => rw [hc] at hr; injection hr
      | true =>
        rw [hc] at hr
        injection hr with hr
        injection hr with h1 hr
        injection hr with h2 h3
        subst h1
        subst h2
        subst h3
        exact match const_computes (vt := vt) (tysOf es) ρ hc hE with
        | ⟨h4, h5, h6, h7⟩ => by
          subst h4
          subst h5
          exact match intern_ok hT h7 h6 with
          | ⟨ρ', hA⟩ => ⟨rfl, ρ', ⟨hA.ok, h.grow hA.tys hA.slots, hA.tys,
              hA.slots⟩, hA.slot⟩
    | copy pl =>
      exact match pl, hr, hE with
      | ⟨k, _ :: _⟩, hr, _ => nomatch hr
      | ⟨k, []⟩, hr, hE => by
        unfold readEntry at hr
        dsimp only at hr
        cases hk : entryOf es σ k with
        | none => rw [hk] at hr; injection hr
        | some q =>
          exact match q, hk with
          | (n', e), hk => by
            rw [hk] at hr
            dsimp only at hr
            cases hM : e.mem with
            | true => rw [hM] at hr; injection hr
            | false =>
              rw [hM] at hr
              injection hr with hr
              injection hr with h1 hr
              injection hr with h2 h3
              subst h1
              subst h2
              subst h3
              have hL := hLocal (b := false) hk hM (fun hc => by cases hc) hE
              exact ⟨hL.1, ρ, hL.2⟩
    | move pl =>
      exact match pl, hr, hE with
      | ⟨k, _ :: _⟩, hr, _ => nomatch hr
      | ⟨k, []⟩, hr, hE => by
        unfold readEntry at hr
        dsimp only at hr
        cases hk : entryOf es σ k with
        | none => rw [hk] at hr; injection hr
        | some q =>
          exact match q, hk with
          | (n', e), hk => by
            rw [hk] at hr
            dsimp only at hr
            cases hM : !e.mem && startsEmpty e.ty with
            | false => rw [hM] at hr; injection hr
            | true =>
              rw [hM] at hr
              injection hr with hr
              injection hr with h1 hr
              injection hr with h2 h3
              subst h1
              subst h2
              subst h3
              have hL := hLocal (b := true) hk
                (bool_not_true_eq_false (bool_and_left hM))
                (fun _ => bool_and_right hM) hE
              exact ⟨hL.1, ρ, hL.2⟩

theorem isBool_ok (hT : TableOk vt m es ρ) {n : Nat} {b b' : Bool}
    (hs : Trusted.MirSemantics.getElem? ρ n = some (.immediate
      (some (.bool b')))) (h : isBool es n b = true) : b' = b := by
  have hF := factAt_ok hT hs
  unfold isBool at h
  cases hE : factAt es n with
  | bool c =>
    rw [hE] at h hF
    have h4 := boolEq_sound h
    subst h4
    injection hF
  | _ => rw [hE] at h; injection h

/-- What a path knows after a branch on entry `n` to block `t`. -/
@[expose] def CaseOk (vt : List VTableDesc) (m : MemoryState)
    (es : List Entry) (ρ : List LocalSlot)
    (cs : List (List Entry × BasicBlockId)) (t : BasicBlockId) : Prop :=
  ∃ es', (es', t) ∈ cs ∧ TableOk vt m es' ρ ∧ tysOf es' = tysOf es

theorem CaseOk.cons {cs : List (List Entry × BasicBlockId)}
    {c : List Entry × BasicBlockId} {t : BasicBlockId}
    (h : CaseOk vt m es ρ cs t) : CaseOk vt m es ρ (c :: cs) t :=
  match h with
  | ⟨es', h1, h2⟩ => ⟨es', .tail _ h1, h2⟩

theorem CaseOk.learn (hT : TableOk vt m es ρ) {n : Nat} {v : Val}
    (hs : Trusted.MirSemantics.getElem? ρ n = some (.immediate (some v)))
    {f : Fact} (hf : f.Holds v) (hN : f ≠ .outside) (t : BasicBlockId)
    (cs : List (List Entry × BasicBlockId)) :
    CaseOk vt m es ρ ((setFact n f es, t) :: cs) t :=
  ⟨_, .head _, setFact_ok hT hs hf hN, tysOf_setFact n es⟩

theorem isIn_append_or {c : Nat} {as bs : List Nat}
    (h : isIn c (as ++ bs) = true) : isIn c as = true ∨ isIn c bs = true := by
  rw [isIn_append] at h
  cases ha : isIn c as with
  | true => exact .inl rfl
  | false => rw [ha] at h; exact .inr h

theorem bits_eq {w : IntWidth} {a b : BitVec 128} :
    (truncateBits w a == truncateBits w b) =
      Nat.beq (truncateBits w a).toNat (truncateBits w b).toNat := by
  cases h : truncateBits w a == truncateBits w b with
  | true => rw [eq_of_beq h, nat_beq_refl]
  | false =>
    cases hn : Nat.beq (truncateBits w a).toNat (truncateBits w b).toNat with
    | false => rfl
    | true =>
      have h1 := congrArg (BitVec.ofNat 128) (nat_eq_of_beq hn)
      rw [AutoV2.bitVec128_ofNat_toNat, AutoV2.bitVec128_ofNat_toNat] at h1
      rw [h1, beq_self_eq_true] at h
      injection h

/-- The cases of a branch on an integer cover the target that it takes. -/
theorem intCases_ok (hT : TableOk vt m es ρ) {n : Nat} {sv : ScalarVal}
    (hs : Trusted.MirSemantics.getElem? ρ n = some (.immediate
      (some (.scalar sv)))) {f : Fact} (hf : f.Holds (.scalar sv))
    {otherwise t : BasicBlockId} :
    ∀ {branches : List (BitVec 128 × BasicBlockId)} {seen : List Nat},
      (∀ c, isIn c seen = true → bitsOf sv ≠ c) →
      evalSwitchBranches sv.width sv.bits otherwise branches = .ok t →
      CaseOk vt m es ρ (intCases sv.width es n f otherwise branches seen) t
  | [], seen, hSeen, he => by
    injection he with he
    subst he
    have hNot : ∀ {cs : List Nat},
        (∀ c, isIn c cs = true → bitsOf sv ≠ c) →
        (Fact.isNot cs).Holds (.scalar sv) := fun h => ⟨sv, rfl, h⟩
    unfold intCases
    cases f with
    | is c => exact ⟨es, .head _, hT, rfl⟩
    | isNot cs =>
      refine CaseOk.learn hT hs (hNot fun c hc => ?_)
        (fun hc => by injection hc) _ _
      exact match isIn_append_or hc with
      | .inl h => hSeen c h
      | .inr h => by
        exact match hf with
        | ⟨sv', h1, h2⟩ => by
          injection h1 with h1
          subst h1
          exact h2 c h
    | _ =>
      exact CaseOk.learn hT hs (hNot hSeen) (fun hc => by injection hc) _ _
  | (bits, t') :: rest, seen, hSeen, he => by
    rw [AutoV2.evalSwitch_cons, bits_eq] at he
    cases hW : truncateBits sv.width bits != bits with
    | true => rw [hW] at he; injection he
    | false =>
      rw [hW] at he
      change (if Nat.beq (bitsOf sv) (truncateBits sv.width bits).toNat
        then Except.ok t' else _) = _ at he
      have hIs : bitsOf sv = (truncateBits sv.width bits).toNat →
          (Fact.is (truncateBits sv.width bits).toNat).Holds (.scalar sv) :=
        fun h => ⟨sv, rfl, h⟩
      unfold intCases
      dsimp only
      cases hB : Nat.beq (bitsOf sv) (truncateBits sv.width bits).toNat with
      | true =>
        rw [hB] at he
        injection he with he
        subst he
        have hEq := nat_eq_of_beq hB
        cases f with
        | is c =>
          exact match hf with
          | ⟨sv', h1, h2⟩ => by
            injection h1 with h1
            subst h1
            subst h2
            dsimp only
            rw [hB]
            exact ⟨es, .head _, hT, rfl⟩
        | isNot cs =>
          exact match hf with
          | ⟨sv', h1, h2⟩ => by
            injection h1 with h1
            subst h1
            dsimp only
            cases hc : isIn (truncateBits sv.width bits).toNat cs with
            | true => exact absurd hEq (h2 _ hc)
            | false =>
              exact CaseOk.learn hT hs (hIs hEq) (fun hc => by injection hc) _ _
        | _ => exact CaseOk.learn hT hs (hIs hEq) (fun hc => by cases hc) _ _
      | false =>
        rw [hB] at he
        have hNe : bitsOf sv ≠ (truncateBits sv.width bits).toNat := by
          intro hc
          rw [hc, nat_beq_refl] at hB
          injection hB
        have hSeen' : ∀ c,
            isIn c ((truncateBits sv.width bits).toNat :: seen) = true →
              bitsOf sv ≠ c := by
          intro c hc
          rw [isIn_cons] at hc
          cases hcc : Nat.beq c (truncateBits sv.width bits).toNat with
          | true => rw [nat_eq_of_beq hcc]; exact hNe
          | false => rw [hcc] at hc; exact hSeen c hc
        cases f with
        | is c =>
          exact match hf with
          | ⟨sv', h1, h2⟩ => by
            injection h1 with h1
            subst h1
            subst h2
            dsimp only
            rw [hB]
            exact intCases_ok hT hs hf hSeen he
        | isNot cs =>
          dsimp only
          cases hc : isIn (truncateBits sv.width bits).toNat cs with
          | true => exact intCases_ok hT hs hf hSeen he
          | false => exact (intCases_ok hT hs hf hSeen' he).cons
        | _ => exact (intCases_ok hT hs hf hSeen' he).cons

theorem boolCase_ok (hT : TableOk vt m es ρ) {n : Nat} {b : Bool}
    (hs : Trusted.MirSemantics.getElem? ρ n = some (.immediate
      (some (.bool b)))) {targets : SwitchTargets} {t : BasicBlockId}
    (he : evalBoolSwitchBranches b targets.otherwise targets.branches =
      .ok t) : CaseOk vt m es ρ (boolCase es n targets b) t := by
  unfold boolCase
  rw [he]
  exact CaseOk.learn hT hs (f := .bool b) (show Val.bool b = .bool b from rfl)
    (fun hc => by injection hc) t []

/-- The cases of a branch cover the target that it takes. -/
theorem branchCases_ok (hT : TableOk vt m es ρ) {n : Nat} {v : Val}
    (hs : Trusted.MirSemantics.getElem? ρ n = some (.immediate (some v)))
    {targets : SwitchTargets} {cs : List (List Entry × BasicBlockId)}
    (hc : branchCases es n targets = some cs) :
    ((∃ sv, v = .scalar sv) ∨ ∃ b, v = .bool b) ∧
      ∀ {t : BasicBlockId}, branchTo v targets = .ok t →
        CaseOk vt m es ρ cs t := by
  exact match entry_value hT hs with
  | ⟨e, h1, h2, h3, h4⟩ => by
    unfold branchCases at hc
    rw [nth_eq, h1] at hc
    dsimp only at hc
    rw [h2] at hc
    cases hTy : e.ty with
    | bool =>
      rw [hTy] at hc h3
      exact match AutoV2.bool_check_inv h3 with
      | ⟨b, hb⟩ => by
        subst hb
        refine ⟨.inr ⟨b, rfl⟩, fun {t} he => ?_⟩
        have hB := boolCase_ok hT hs (targets := targets) he
        have hBoth : some (boolCase es n targets true ++
            boolCase es n targets false) = some cs →
            CaseOk vt m es ρ cs t := by
          intro hc
          injection hc with hc
          subst hc
          exact match hB with
          | ⟨es', h5, h6⟩ => by
            refine ⟨es', ?_, h6⟩
            cases b with
            | true => exact AutoV2.mem_append_left _ h5
            | false => exact AutoV2.mem_append_right _ h5
        have hKnown := factAt_ok hT hs
        cases hF : factAt es n with
        | bool b' =>
          rw [hF] at hc hKnown
          injection hKnown with hKnown
          subst hKnown
          injection hc with hc
          subst hc
          exact hB
        | _ => rw [hF] at hc; exact hBoth hc
    | int w s =>
      rw [hTy] at hc h3
      injection hc with hc
      exact match AutoV2.int_check_inv h3 with
      | ⟨bits, hv, _⟩ => by
        subst hv
        refine ⟨.inl ⟨_, rfl⟩, fun {t} he => ?_⟩
        subst hc
        exact intCases_ok (sv := ⟨w, s, bits⟩) hT hs h4
          (fun c hc => by injection hc) he
    | _ => rw [hTy] at hc; injection hc

end

end Anneal.EquivV2
