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
public import Anneal.EquivV2.Args
public import Anneal.EquivV2.Unary
public import Anneal.EquivV2.Binary
public import Anneal.EquivV2.Aggregate
public import Anneal.EquivV2.Discr
public import Anneal.EquivV2.Borrow

public section

/-!
# Values that a body computes (`Anneal.EquivV2.Value`)

`rnRvalue` renames the locals of a right-hand side that changes nothing but the
locals it moves. `rvalue_rn` says that the renamed right-hand side has the same
value.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- `usize`. -/
@[expose] def isUsize : MirTy → Bool
  | .int .isize false => true
  | _ => false

theorem isUsize_eq {t : MirTy} (h : isUsize t = true) :
    t = .int .isize false := by
  cases t with
  | int w s => cases w <;> cases s <;> first | rfl | injection h
  | _ => injection h

/-- A reference to a slice. -/
@[expose] def isSliceRef : MirTy → Bool
  | .ref _ (.slice _) => true
  | _ => false

/-- A raw pointer to a slice. -/
@[expose] def isSlicePtr : MirTy → Bool
  | .rawPtr _ (.slice _) => true
  | _ => false

/-- Test the type of an operand, if it is known. -/
@[expose] def tyIs (r : Ren) (f : MirTy → Bool) (op : Operand) : Bool :=
  match operandTy r op with
  | some t => f t
  | none => false

theorem tyIs_inv {r : Ren} {f : MirTy → Bool} {op : Operand}
    (h : tyIs r f op = true) : ∃ t, operandTy r op = some t ∧ f t = true := by
  unfold tyIs at h
  cases ht : operandTy r op with
  | none => rw [ht] at h; injection h
  | some t => rw [ht] at h; exact ⟨t, rfl, h⟩

/-- A borrow of an array as a slice: whether the operand and the cast have these
types. -/
@[expose] def isUnsize : MirTy → MirTy → Bool
  | .ref _ (.array _ _), .ref _ (.slice _) => true
  | _, _ => false

/-- Apply `f` to a renamed operand. -/
@[expose] def onOperand (r : Ren) (op : Operand) (f : Operand → Rvalue) :
    Option (Rvalue × List LocalId) :=
  match rnOperand r op with
  | some (op', js) => some (f op', js)
  | none => none

/-- Apply `f` to renamed operands. -/
@[expose] def onArgs (r : Ren) (ops : List Operand)
    (f : List Operand → Rvalue) : Option (Rvalue × List LocalId) :=
  match rnArgs r ops with
  | some (ops', js) => some (f ops', js)
  | none => none

/-- Apply `f` to two renamed operands. -/
@[expose] def onTwo (r : Ren) (a b : Operand)
    (f : Operand → Operand → Rvalue) : Option (Rvalue × List LocalId) :=
  match rnArgs r [a, b] with
  | some ([a', b'], js) => some (f a' b', js)
  | _ => none

/-- `x` if `b` holds. -/
@[expose] def guardOpt {α : Type} (b : Bool) (x : Option α) : Option α :=
  match b with
  | true => x
  | false => none

/-- Rename the locals of a right-hand side with the type `d`, and list the
locals it moves. -/
@[expose] def rnRvalue (r : Ren) (d : MirTy) :
    Rvalue → Option (Rvalue × List LocalId)
  | .use op => onOperand r op .use
  | .useRetag op => onOperand r op .useRetag
  | .binaryOp op a b =>
    match op with
    | .offset => none
    | op => onTwo r a b (.binaryOp op)
  | .unaryOp op a =>
    match op with
    | .ptrMetadata =>
      guardOpt (tyIs r isSliceRef a || tyIs r isSlicePtr a)
        (onOperand r a (.unaryOp .ptrMetadata))
    | op => onOperand r a (.unaryOp op)
  | .cast k a t =>
    match k with
    | .intToInt => onOperand r a (.cast .intToInt · t)
    | .ptrToPtr => onOperand r a (.cast .ptrToPtr · t)
    | .unsize =>
      guardOpt (tyIs r (isUnsize · t) a) (onOperand r a (.cast .unsize · t))
    | _ => none
  | .discriminant pl =>
    match pl.projection, r.name pl.localId with
    | [], some n => some (.discriminant ⟨n, []⟩, [])
    | .deref :: p :: ps, some n =>
      guardOpt (AutoV2.allFields (p :: ps))
        (some (.discriminant ⟨n, .deref :: p :: ps⟩, []))
    | _, _ => none
  | .ref mu pl =>
    guardOpt (viaPointer pl.projection || r.mem pl.localId)
      (match rnPlace r pl with
        | some pl' => some (.ref mu pl', [])
        | none => none)
  | .fakeAddressOf pl =>
    match pl.projection, r.name pl.localId with
    | [.deref], some n => some (.fakeAddressOf ⟨n, [.deref]⟩, [])
    | _, _ => none
  | .aggregateTuple ops =>
    match d with
    | .tuple _ => onArgs r ops .aggregateTuple
    | .unit =>
      match ops with
      | [] => some (.aggregateTuple [], [])
      | _ => none
    | _ => none
  | .aggregateArray t ops =>
    match d with
    | .array _ _ => onArgs r ops (.aggregateArray t)
    | _ => none
  | .repeat_ op t n =>
    match d with
    | .array _ _ => onOperand r op (.repeat_ · t n)
    | _ => none
  | .aggregateRangeTo t op =>
    guardOpt (isUsize t && tyIs r isUsize op)
      (onOperand r op (.aggregateRangeTo t))
  | .aggregateRangeFrom t op =>
    guardOpt (isUsize t && tyIs r isUsize op)
      (onOperand r op (.aggregateRangeFrom t))
  | .aggregateRange t a b =>
    guardOpt (isUsize t && (tyIs r isUsize a && tyIs r isUsize b))
      (onTwo r a b (.aggregateRange t))
  | .aggregateOption i t op =>
    match i, op with
    | 0, none => some (.aggregateOption 0 t none, [])
    | 1, some op => onOperand r op (fun op' => .aggregateOption 1 t (some op'))
    | _, _ => none
  | .aggregateStruct t ops =>
    match t with
    | .struct_ _ _ => onArgs r ops (.aggregateStruct t)
    | _ => none
  | .aggregateAdtEnum t i ops => onArgs r ops (.aggregateAdtEnum t i)
  | .aggregateOrdering i => some (.aggregateOrdering i, [])
  | _ => none

/-- Right-hand sides whose value does not depend on memory. -/
@[expose] def stableRvalue (r : Ren) : Rvalue → Bool
  | .use op | .cast .intToInt op _ | .cast .ptrToPtr op _ => stableOperand r op
  | .unaryOp op a =>
    match op with
    | .ptrMetadata => tyIs r isSlicePtr a && stableOperand r a
    | _ => stableOperand r a
  | .binaryOp _ a b => stableArgs r [a, b]
  | .discriminant pl => pl.projection.isEmpty && r.imm pl.localId
  | .aggregateTuple ops | .aggregateArray _ ops | .aggregateStruct _ ops
  | .aggregateAdtEnum _ _ ops => stableArgs r ops
  | .repeat_ op _ _ => stableOperand r op
  | .aggregateRangeTo _ op | .aggregateRangeFrom _ op => stableOperand r op
  | .aggregateRange _ a b => stableArgs r [a, b]
  | .aggregateOption _ _ op =>
    match op with
    | some op => stableOperand r op
    | none => true
  | .aggregateOrdering _ => true
  | _ => false

theorem onOperand_inv {r : Ren} {op : Operand} {f : Operand → Rvalue}
    {rv' : Rvalue} {js : List LocalId}
    (h : onOperand r op f = some (rv', js)) :
    ∃ op', rnOperand r op = some (op', js) ∧ rv' = f op' := by
  unfold onOperand at h
  cases ho : rnOperand r op with
  | none => rw [ho] at h; injection h
  | some q =>
    exact match q, ho with
    | (op', js'), ho => by
      rw [ho] at h
      injection h with h
      injection h with h1 h2
      subst h2
      exact ⟨op', rfl, h1.symm⟩

theorem onArgs_inv {r : Ren} {ops : List Operand} {f : List Operand → Rvalue}
    {rv' : Rvalue} {js : List LocalId}
    (h : onArgs r ops f = some (rv', js)) :
    ∃ ops', rnArgs r ops = some (ops', js) ∧ rv' = f ops' := by
  unfold onArgs at h
  cases ho : rnArgs r ops with
  | none => rw [ho] at h; injection h
  | some q =>
    exact match q, ho with
    | (op', js'), ho => by
      rw [ho] at h
      injection h with h
      injection h with h1 h2
      subst h2
      exact ⟨op', rfl, h1.symm⟩

theorem onTwo_inv {r : Ren} {a b : Operand} {f : Operand → Operand → Rvalue}
    {rv' : Rvalue} {js : List LocalId}
    (h : onTwo r a b f = some (rv', js)) :
    ∃ a' b', rnArgs r [a, b] = some ([a', b'], js) ∧ rv' = f a' b' := by
  unfold onTwo at h
  cases ho : rnArgs r [a, b] with
  | none => rw [ho] at h; injection h
  | some q =>
    exact match q, ho with
    | (ops', js'), ho => by
      rw [ho] at h
      exact match ops', ho, h with
      | [a', b'], ho, h => by
        injection h with h
        injection h with h1 h2
        subst h2
        exact ⟨a', b', rfl, h1.symm⟩
      | [], _, h => nomatch h
      | [_], _, h => nomatch h
      | _ :: _ :: _ :: _, _, h => nomatch h

theorem guardOpt_inv {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : guardOpt b x = some y) : b = true ∧ x = some y := by
  cases b with
  | true => exact ⟨rfl, h⟩
  | false => injection h

section
variable {r : Ren} {tys τ : List MirTy} {ls ρ : List LocalSlot}
  {m m' : MemoryState} {d : MirTy} {vt : List VTableDesc}

/-- A right-hand side has the same value after renaming. -/
theorem rvalue_rn (hS : Sees r tys ls τ ρ) {rv rv' : Rvalue}
    {js : List LocalId} (h : rnRvalue r d rv = some (rv', js))
    (hm : m' = m ∨ stableRvalue r rv = true) {v : Val} {ls1 : List LocalSlot}
    {m1 : MemoryState}
    (he : evalRvalueV2 tys ls m d rv vt = .ok (v, ls1, m1)) :
    m1 = m ∧ Moved js ls ls1 ∧
      evalRvalueV2 τ ρ m' d rv' vt = .ok (v, ρ, m') := by
  have hOnly : ∀ {b : Bool}, (m' = m ∨ b = true) → b = false → m' = m := by
    intro b h hb
    induction h with
    | inl h => exact h
    | inr h => rw [hb] at h; injection h
  cases rv with
  | use op =>
    exact match onOperand_inv h with
    | ⟨op', h1, h2⟩ => by subst h2; exact use_rn hS h1 hm he
  | useRetag op =>
    exact match onOperand_inv h with
    | ⟨op', h1, h2⟩ => by
      subst h2; exact useRetag_rn hS h1 (hOnly hm rfl) he
  | binaryOp op a b =>
    have hop : op ≠ .offset := by intro hc; subst hc; injection h
    have h' : onTwo r a b (.binaryOp op) = some (rv', js) := by
      cases op <;> first | exact h | exact absurd rfl hop
    exact match onTwo_inv h' with
    | ⟨a', b', h1, h2⟩ => by subst h2; exact binary_rn hop hS h1 hm he
  | unaryOp op a =>
    cases op with
    | ptrMetadata =>
      have hg := guardOpt_inv h
      exact match onOperand_inv hg.2 with
      | ⟨a', h1, h2⟩ => by
        subst h2
        cases hR : tyIs r isSlicePtr a with
        | true =>
          exact match tyIs_inv hR with
          | ⟨t, ht, hf⟩ => by
            have hm' : m' = m ∨ stableOperand r a = true := by
              induction hm with
              | inl h => exact .inl h
              | inr h => exact .inr (bool_and_right h)
            cases t with
            | rawPtr mu pt =>
              cases pt with
              | slice e => exact rawMeta_rn hS h1 ht hm' he
              | _ => injection hf
            | _ => injection hf
        | false =>
          have hm' : m' = m := by
            induction hm with
            | inl h => exact h
            | inr h =>
              have h' : (tyIs r isSlicePtr a && stableOperand r a) = true := h
              rw [hR] at h'
              injection h'
          have hR' : tyIs r isSliceRef a = true := by
            have h3 := hg.1
            rw [hR] at h3
            cases h4 : tyIs r isSliceRef a with
            | true => rfl
            | false => rw [h4] at h3; injection h3
          exact match tyIs_inv hR' with
          | ⟨t, ht, hf⟩ => by
            cases t with
            | ref mu pt =>
              cases pt with
              | slice e => exact refMeta_rn hS h1 ht hm' he
              | _ => injection hf
            | _ => injection hf
    | _ =>
      exact match onOperand_inv h with
      | ⟨a', h1, h2⟩ => by
        subst h2
        exact unary_rn (fun hc => by injection hc) hS h1 hm he
  | cast k a t =>
    cases k with
    | intToInt =>
      exact match onOperand_inv h with
      | ⟨a', h1, h2⟩ => by subst h2; exact intCast_rn hS h1 hm he
    | ptrToPtr =>
      exact match onOperand_inv h with
      | ⟨a', h1, h2⟩ => by subst h2; exact ptrCast_rn hS h1 hm he
    | unsize =>
      have hg := guardOpt_inv h
      exact match onOperand_inv hg.2, tyIs_inv hg.1 with
      | ⟨a', h1, h2⟩, ⟨t', ht, hf⟩ => by
        subst h2
        cases t' with
        | ref mu pt =>
          cases pt with
          | array e n =>
            cases t with
            | ref mu' pt' =>
              cases pt' with
              | slice e' => exact unsize_rn hS h1 ht (hOnly hm rfl) he
              | _ => injection hf
            | _ => injection hf
          | _ => injection hf
        | _ => injection hf
    | _ => injection h
  | discriminant pl =>
    exact match pl with
    | ⟨k, .deref :: p :: ps⟩ => by
      unfold rnRvalue at h
      dsimp only at h
      cases hn : r.name k with
      | none => rw [hn] at h; injection h
      | some n =>
        rw [hn] at h
        have hg := guardOpt_inv h
        have h1 := hg.2
        injection h1 with h1
        injection h1 with h1 h2
        subst h1
        subst h2
        have hmm := hOnly hm rfl
        subst hmm
        exact discrVia_rn hS hn hg.1 he
    | ⟨k, []⟩ => by
      unfold rnRvalue at h
      dsimp only at h
      cases hn : r.name k with
      | none => rw [hn] at h; injection h
      | some n =>
        rw [hn] at h
        injection h with h
        injection h with h1 h2
        subst h1
        subst h2
        exact discr_rn hS hn hm he
    | ⟨_, [.deref]⟩ | ⟨_, .field _ _ :: _⟩ | ⟨_, .index _ :: _⟩
    | ⟨_, .constantIndex _ _ _ :: _⟩ | ⟨_, .subslice _ _ _ :: _⟩
    | ⟨_, .downcast _ :: _⟩ | ⟨_, .unsupported :: _⟩ => nomatch h
  | ref mu pl =>
    have hg := guardOpt_inv h
    cases hp : rnPlace r pl with
    | none => have h2 := hg.2; rw [hp] at h2; injection h2
    | some pl' =>
      have h2 := hg.2
      rw [hp] at h2
      injection h2 with h2
      injection h2 with h3 h4
      subst h3
      subst h4
      have hmm := hOnly hm rfl
      subst hmm
      exact ref_rn hS hp hg.1 he
  | aggregateTuple ops =>
    cases d with
    | tuple fs =>
      exact match onArgs_inv h with
      | ⟨ops', h1, h2⟩ => by subst h2; exact tuple_rn hS h1 hm he
    | unit =>
      cases ops with
      | nil =>
        injection h with h
        injection h with h1 h2
        subst h1
        subst h2
        exact nullary_rn unit_eq he
      | cons _ _ => injection h
    | _ => injection h
  | aggregateArray t ops =>
    cases d with
    | array a n =>
      exact match onArgs_inv h with
      | ⟨ops', h1, h2⟩ => by subst h2; exact array_rn hS h1 hm he
    | _ => injection h
  | repeat_ op t n =>
    cases d with
    | array a k =>
      exact match onOperand_inv h with
      | ⟨op', h1, h2⟩ => by subst h2; exact repeat_rn hS h1 hm he
    | _ => injection h
  | aggregateRangeTo t op =>
    have hg := guardOpt_inv h
    have ht := isUsize_eq (bool_and_left hg.1)
    subst ht
    exact match onOperand_inv hg.2, tyIs_inv (bool_and_right hg.1) with
    | ⟨op', h1, h2⟩, ⟨t', ht, hf⟩ => by
      subst h2
      rw [isUsize_eq hf] at ht
      exact rangeTo_rn hS h1 ht hm he
  | aggregateRangeFrom t op =>
    have hg := guardOpt_inv h
    have ht := isUsize_eq (bool_and_left hg.1)
    subst ht
    exact match onOperand_inv hg.2, tyIs_inv (bool_and_right hg.1) with
    | ⟨op', h1, h2⟩, ⟨t', ht, hf⟩ => by
      subst h2
      rw [isUsize_eq hf] at ht
      exact rangeFrom_rn hS h1 ht hm he
  | aggregateRange t a b =>
    have hg := guardOpt_inv h
    have ht := isUsize_eq (bool_and_left hg.1)
    subst ht
    exact match onTwo_inv hg.2,
        tyIs_inv (bool_and_left (bool_and_right hg.1)),
        tyIs_inv (bool_and_right (bool_and_right hg.1)) with
    | ⟨a', b', h1, h2⟩, ⟨ta, hta, hfa⟩, ⟨tb, htb, hfb⟩ => by
      subst h2
      rw [isUsize_eq hfa] at hta
      rw [isUsize_eq hfb] at htb
      exact range_rn hS h1 hta htb hm he
  | aggregateOption i t op =>
    exact match i, op with
    | 0, none => by
      injection h with h
      injection h with h1 h2
      subst h1
      subst h2
      exact nullary_rn (none_eq t) he
    | 1, some op => by
      exact match onOperand_inv h with
      | ⟨op', h1, h2⟩ => by subst h2; exact some_rn hS h1 hm he
    | 0, some _ => nomatch h
    | 1, none => nomatch h
    | _ + 2, _ => nomatch h
  | aggregateStruct t ops =>
    cases t with
    | struct_ s fs =>
      exact match onArgs_inv h with
      | ⟨ops', h1, h2⟩ => by subst h2; exact struct_rn hS h1 hm he
    | _ => injection h
  | aggregateAdtEnum t i ops =>
    exact match onArgs_inv h with
    | ⟨ops', h1, h2⟩ => by subst h2; exact adtEnum_rn hS h1 hm he
  | aggregateOrdering i =>
    injection h with h
    injection h with h1 h2
    subst h1
    subst h2
    exact nullary_rn (ordering_eq i) he
  | fakeAddressOf pl =>
    exact match pl, h, he with
    | ⟨k, []⟩, h, _ => nomatch h
    | ⟨k, [.deref]⟩, h, he => by
      unfold rnRvalue at h
      dsimp only at h
      cases hn : r.name k with
      | none => rw [hn] at h; injection h
      | some n =>
        rw [hn] at h
        injection h with h
        injection h with h1 h2
        subst h1
        subst h2
        have hmm := hOnly hm rfl
        subst hmm
        exact fake_rn hS hn he
    | ⟨k, .deref :: _ :: _⟩, h, _ => nomatch h
    | ⟨k, .field _ _ :: _⟩, h, _ => nomatch h
    | ⟨k, .index _ :: _⟩, h, _ => nomatch h
    | ⟨k, .constantIndex _ _ _ :: _⟩, h, _ => nomatch h
    | ⟨k, .subslice _ _ _ :: _⟩, h, _ => nomatch h
    | ⟨k, .downcast _ :: _⟩, h, _ => nomatch h
    | ⟨k, .unsupported :: _⟩, h, _ => nomatch h
  | _ => injection h

end

end Anneal.EquivV2
