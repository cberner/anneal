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
public import Anneal.EquivV2.Intern
public import Anneal.EquivV2.Operand
public import Anneal.EquivV2.Table

public section

/-!
# Components of a value that a body built (`Anneal.EquivV2.Built`)

A body that builds a tuple, a struct or `Some` and reads a component of it gets
the operand back. This is common if a function returns several values.
`builtOp` finds the operand.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Whether reading an operand changes nothing: it is a constant, or a copy of
an entry that is not in memory. -/
@[expose] noncomputable def isRead (es : List Entry) : Operand → Bool
  | .constant c => constOk c
  | .copy pl =>
    match pl.projection, nth es pl.localId with
    | [], some e => !e.mem
    | _, _ => false
  | .move _ => false

/-- Operand `i`, if this and those before it only read. -/
@[expose] noncomputable def opAt (es : List Entry) :
    List Operand → Nat → Option Operand
  | [], _ => none
  | a :: as, i =>
    match isRead es a, i with
    | true, 0 => some a
    | true, i + 1 => opAt es as i
    | false, _ => none

/-- The number of the field that a projection selects. -/
@[expose] def fieldNo : List ProjectionElem → Option Nat
  | [.field i _] => some i
  | _ => none

/-- Whether a projection selects the payload of `Some`. -/
@[expose] def isPayload : List ProjectionElem → Bool
  | [.downcast 1, .field 0 _] => true
  | _ => false

/-- The operand that is field `i` of an aggregate. -/
@[expose] noncomputable def fieldOp (es : List Entry) (ops : List Operand) :
    Option Nat → Option Operand
  | some i => opAt es ops i
  | none => none

/-- The operand that is the component `ps` of the value of `rv`. -/
@[expose] noncomputable def builtFrom (es : List Entry) (rv : Rvalue)
    (ps : List ProjectionElem) : Option Operand :=
  match rv with
  | .aggregateTuple ops => fieldOp es ops (fieldNo ps)
  | .aggregateStruct (.struct_ _ _) ops => fieldOp es ops (fieldNo ps)
  | .aggregateOption _ _ (some a) =>
    match isPayload ps && isRead es a with
    | true => some a
    | false => none
  | _ => none

/-- The operand whose value a right-hand side copies out of an entry. -/
@[expose] noncomputable def builtOp (es : List Entry) : Rvalue → Option Operand
  | .use (.copy pl) | .useRetag (.copy pl) =>
    match nth es pl.localId with
    | some e =>
      match e.mem, e.key with
      | false, some (rv, _) => builtFrom es rv pl.projection
      | _, _ => none
    | none => none
  | _ => none

section
variable {vt : List VTableDesc} {m : MemoryState} {es : List Entry}
  {ρ : List LocalSlot}

/-- Reading an operand changes nothing. -/
theorem read_keeps (h : TableOk vt m es ρ) {a : Operand}
    (ha : isRead es a = true) {t : MirTy} {o : Option Val}
    {ls1 : List LocalSlot} {m1 : MemoryState}
    (he : evalOperandToSlotV2 (tysOf es) ρ m a = .ok (t, o, ls1, m1)) :
    ls1 = ρ ∧ m1 = m := by
  induction a with
  | move pl => injection ha
  | constant c =>
    have hR := const_relist (tysOf es) (tysOf es) ρ ρ m m ha
    rw [he] at hR
    injection hR with hR
    injection hR with _ hR
    injection hR with _ hR
    injection hR with h1 h2
    exact ⟨h1, h2⟩
  | copy pl =>
    exact match pl, ha, he with
    | ⟨n, _ :: _⟩, ha, _ => by injection ha
    | ⟨n, []⟩, ha, he => by
      unfold isRead at ha
      dsimp only at ha
      induction hn : Trusted.MirSemantics.getElem? es n with
      | none => rw [nth_eq, hn] at ha; injection ha
      | some e =>
        rw [nth_eq, hn] at ha
        exact match h.value hn (bool_not_true_eq_false ha) with
        | ⟨v, h1, _⟩ => by
          have he : readPlaceV2 (tysOf es) ρ m false ⟨n, []⟩ =
            .ok (t, o, ls1, m1) := he
          rw [readPlace_imm m false h1, tysOf_get hn] at he
          dsimp only at he
          induction hS : unsupportedLocalReadV2 false e.ty with
          | true => rw [hS] at he; injection he
          | false =>
            rw [hS] at he
            injection he with he
            injection he with _ he
            injection he with _ he
            injection he with h2 h3
            exact ⟨h2.symm, h3.symm⟩

/-- The value of operand `i` is component `i` of the values. -/
theorem opAt_ok (h : TableOk vt m es ρ) : ∀ {ops : List Operand} {i : Nat}
    {a : Operand} {tv : List (MirTy × Val)} {ls1 : List LocalSlot}
    {m1 : MemoryState}, opAt es ops i = some a →
    evalArgOperandsV2 (tysOf es) ρ m ops = .ok (tv, ls1, m1) →
    ∃ t u, evalOperandToSlotV2 (tysOf es) ρ m a = .ok (t, some u, ρ, m) ∧
      Trusted.MirSemantics.getElem? (argValues tv) i = some u
  | [], _, _, _, _, _, h1, _ => by injection h1
  | b :: ops, i, a, tv, ls1, m1, h1, h2 => by
    unfold opAt at h1
    induction hb : isRead es b with
    | false => rw [hb] at h1; injection h1
    | true =>
      rw [hb] at h1
      unfold evalArgOperandsV2 at h2
      induction h3 : evalOperandToSlotV2 (tysOf es) ρ m b with
      | error k => rw [h3] at h2; injection h2
      | ok q =>
        exact match q, h3 with
        | (t, none, l, mm), h3 => by rw [h3] at h2; injection h2
        | (t, some u, l, mm), h3 => by
          have hK := read_keeps h hb h3
          rw [h3] at h2
          rw [hK.1, hK.2] at h2
          rw [hK.1, hK.2] at h3
          dsimp only at h2
          induction h4 : evalArgOperandsV2 (tysOf es) ρ m ops with
          | error k => rw [h4] at h2; injection h2
          | ok q2 =>
            exact match q2, h4 with
            | (vs, l2, m2), h4 => by
              rw [h4] at h2
              injection h2 with h2
              injection h2 with h2 _
              subst h2
              exact match i, h1 with
              | 0, h1 => by
                injection h1 with h1
                subst h1
                exact ⟨t, u, h3, rfl⟩
              | i + 1, h1 =>
                match opAt_ok h h1 h4 with
                | ⟨t', u', h5, h6⟩ => ⟨t', u', h5, h6⟩

/-- What a use reads. -/
theorem use_inv {τ : List MirTy} {ls ls1 : List LocalSlot} {m1 : MemoryState}
    {d : MirTy} {a : Operand} {rv : Rvalue} {v : Val}
    (hrv : rv = .use a ∨ rv = .useRetag a)
    (he : evalRvalueV2 τ ls m d rv vt = .ok (v, ls1, m1)) :
    evalOperandToSlotV2 τ ls m a = .ok (d, some v, ls1, m1) := by
  induction hE : evalOperandToSlotV2 τ ls m a with
  | error k =>
    induction hrv with
    | inl h =>
      subst h
      unfold evalRvalueV2 at he
      dsimp only at he
      rw [hE] at he
      injection he
    | inr h =>
      subst h
      unfold evalRvalueV2 at he
      dsimp only at he
      rw [hE] at he
      injection he
  | ok q =>
    exact match q, hE with
    | (t, none, l, mm), hE => by
      induction hrv with
      | inl h =>
        subst h
        unfold evalRvalueV2 at he
        dsimp only at he
        rw [hE] at he
        change (if !MirTy.beq t d then _ else _) = _ at he
        induction hB : !MirTy.beq t d <;> rw [hB] at he <;> injection he
      | inr h =>
        subst h
        unfold evalRvalueV2 at he
        dsimp only at he
        rw [hE] at he
        change (if !MirTy.beq t d then _ else _) = _ at he
        induction hB : !MirTy.beq t d <;> rw [hB] at he <;> injection he
    | (t, some w, l, mm), hE => by
      induction hrv with
      | inl h =>
        subst h
        unfold evalRvalueV2 at he
        dsimp only at he
        rw [hE] at he
        change (if !MirTy.beq t d then _ else _) = _ at he
        induction hB : !MirTy.beq t d with
        | true => rw [hB] at he; injection he
        | false =>
          rw [hB] at he
          injection he with he
          have ht := AutoV2.mirTy_beq_sound _ _ (bool_not_false_eq_true hB)
          subst ht
          injection he with h1 he
          injection he with h2 h3
          subst h1
          subst h2
          subst h3
          rfl
      | inr h =>
        subst h
        unfold evalRvalueV2 at he
        dsimp only at he
        rw [hE] at he
        change (if !MirTy.beq t d then _ else _) = _ at he
        induction hB : !MirTy.beq t d with
        | true => rw [hB] at he; injection he
        | false =>
          rw [hB] at he
          dsimp only at he
          have ht := AutoV2.mirTy_beq_sound _ _ (bool_not_false_eq_true hB)
          subst ht
          induction hR : !(if !tyHasDynV2 t then refsValidInMem mm t w
              else refsValidInMemWithVTables vt mm t w) with
          | true => rw [hR] at he; injection he
          | false =>
            rw [hR] at he
            injection he with he
            injection he with h1 he
            injection he with h2 h3
            subst h1
            subst h2
            subst h3
            rfl

/-- If a read is unsupported, then it is no read of a part of a union. -/
theorem unionPart_unsupported (ty : MirTy) (v : Val)
    (projs : List ProjectionElem) :
    ∃ k, readUnionPartV2 ty v projs .unsupported = .error k := by
  unfold readUnionPartV2
  cases unionPlaceV2 ty v projs with
  | error _ => exact ⟨_, rfl⟩
  | ok r => cases r <;> exact ⟨_, rfl⟩

/-- Reading component `i` of a tuple or a struct in a register. If there is no
such component, the read is unsupported and not undefined. -/
theorem read_component {τ : List MirTy} {ls ls1 : List LocalSlot}
    {m1 : MemoryState} {n i : Nat} {t0 ft t : MirTy} {vs : List Val}
    {o : Option Val}
    (ht : (∃ fs, t0 = .tuple fs) ∨ ∃ l fs, t0 = .struct_ l fs)
    (hty : Trusted.MirSemantics.getElem? τ n = some t0)
    (hs : Trusted.MirSemantics.getElem? ls n =
      some (.immediate (some (.tuple vs))))
    (he : readPlaceV2 τ ls m false ⟨n, [.field i ft]⟩ =
      .ok (t, o, ls1, m1)) :
    ∃ u, Trusted.MirSemantics.getElem? vs i = some u ∧ o = some u := by
  unfold readPlaceV2 at he
  rw [hty, hs] at he
  have hG : ∀ fs : List MirTy,
      (match (match (match Trusted.MirSemantics.getElem? fs i,
            Trusted.MirSemantics.getElem? vs i with
          | some elemTy, some elemVal =>
            if !MirTy.beq elemTy ft then Except.error FaultKind.unsupported
            else .ok (elemTy, elemVal)
          | _, _ => .error .unsupported) with
        | .error k => Except.error k
        | .ok (t, u) => .ok (t, u)) with
      | .error k =>
        match readUnionPartV2 t0 (.tuple vs) [.field i ft] k with
        | .error k' => Except.error k'
        | .ok (fty, o) => .ok (fty, o, ls, m)
      | .ok (fty, fv) => .ok (fty, some fv, ls, m)) = .ok (t, o, ls1, m1) →
      ∃ u, Trusted.MirSemantics.getElem? vs i = some u ∧ o = some u := by
    have hNo : (match readUnionPartV2 t0 (.tuple vs) [.field i ft]
          .unsupported with
        | .error k' => Except.error k'
        | .ok (fty, o) => .ok (fty, o, ls, m)) = .ok (t, o, ls1, m1) →
          False := by
      intro h
      exact match unionPart_unsupported t0 (.tuple vs) [.field i ft] with
      | ⟨_, hk⟩ => by rw [hk] at h; injection h
    intro fs h
    induction h1 : Trusted.MirSemantics.getElem? fs i with
    | none => rw [h1] at h; exact (hNo h).elim
    | some e =>
      induction h2 : Trusted.MirSemantics.getElem? vs i with
      | none => rw [h1, h2] at h; exact (hNo h).elim
      | some x =>
        rw [h1, h2] at h
        dsimp only at h
        induction h3 : !MirTy.beq e ft with
        | true => rw [h3] at h; exact (hNo h).elim
        | false =>
          rw [h3] at h
          injection h with h
          injection h with _ h
          injection h with h _
          exact ⟨x, rfl, h.symm⟩
  exact match ht with
  | .inl ⟨fs, h1⟩ => by subst h1; exact hG fs he
  | .inr ⟨l, fs, h1⟩ => by subst h1; exact hG fs he

/-- The payload of `Some`. -/
theorem read_some {τ : List MirTy} {ls ls1 : List LocalSlot}
    {m1 : MemoryState} {n : Nat} {t0 ft t : MirTy} {w : Val}
    {o : Option Val}
    (hty : Trusted.MirSemantics.getElem? τ n = some (.option t0))
    (hs : Trusted.MirSemantics.getElem? ls n =
      some (.immediate (some (.optionVal (some w)))))
    (he : readPlaceV2 τ ls m false ⟨n, [.downcast 1, .field 0 ft]⟩ =
      .ok (t, o, ls1, m1)) : o = some w := by
  have hItem : optionTupleFieldV2 1 [.field 0 ft] = none := by
    cases ft <;> rfl
  unfold readPlaceV2 at he
  rw [hty, hs] at he
  dsimp only at he
  rw [hItem] at he
  change (match projectValFieldV2 (.option t0) (.optionVal (some w))
      [.downcast 1, .field 0 ft] with
    | .error k => _
    | .ok (fty, fv) => Except.ok (fty, some fv, ls, m)) = _ at he
  have hE : projectValFieldV2 (.option t0) (.optionVal (some w))
      [.downcast 1, .field 0 ft] =
      if !Nat.beq 1 1 || !Nat.beq 0 0 || !MirTy.beq t0 ft then
        .error .unsupported
      else .ok (t0, w) := rfl
  rw [hE] at he
  induction hB : (!Nat.beq 1 1 || !Nat.beq 0 0 || !MirTy.beq t0 ft) with
  | true => rw [hB] at he; injection he
  | false =>
    rw [hB] at he
    injection he with he
    injection he with _ he
    injection he with he _
    exact he.symm

theorem fieldNo_inv {ps : List ProjectionElem} {i : Nat}
    (h : fieldNo ps = some i) : ∃ ft, ps = [.field i ft] := by
  exact match ps, h with
  | [.field _ ft], h => by injection h with h; subst h; exact ⟨ft, rfl⟩

theorem isPayload_inv {ps : List ProjectionElem} (h : isPayload ps = true) :
    ∃ ft, ps = [.downcast 1, .field 0 ft] := by
  exact match ps, h with
  | [.downcast 1, .field 0 ft], _ => ⟨ft, rfl⟩

theorem opAt_read : ∀ {ops : List Operand} {i : Nat} {a : Operand},
    opAt es ops i = some a → isRead es a = true
  | [], _, _, h => by injection h
  | b :: ops, i, a, h => by
    unfold opAt at h
    induction hb : isRead es b with
    | false => rw [hb] at h; injection h
    | true =>
      rw [hb] at h
      exact match i, h with
      | 0, h => by injection h with h; subst h; exact hb
      | i + 1, h => opAt_read (ops := ops) h

/-- What a built value consists of. -/
theorem builtFrom_inv {rv : Rvalue} {ps : List ProjectionElem} {a : Operand}
    (h : builtFrom es rv ps = some a) : isRead es a = true ∧
      ((∃ ops i ft, rv = .aggregateTuple ops ∧ ps = [.field i ft] ∧
          opAt es ops i = some a) ∨
        (∃ l fs ops i ft, rv = .aggregateStruct (.struct_ l fs) ops ∧
          ps = [.field i ft] ∧ opAt es ops i = some a) ∨
        ∃ i ty ft, rv = .aggregateOption i ty (some a) ∧
          ps = [.downcast 1, .field 0 ft]) := by
  have hF : ∀ {ops : List Operand}, fieldOp es ops (fieldNo ps) = some a →
      ∃ i ft, ps = [.field i ft] ∧ opAt es ops i = some a := by
    intro ops h
    induction hn : fieldNo ps with
    | none => rw [hn] at h; injection h
    | some i =>
      rw [hn] at h
      exact match fieldNo_inv hn with
      | ⟨ft, hp⟩ => ⟨i, ft, hp, h⟩
  induction rv with
  | aggregateTuple ops =>
    exact match hF h with
    | ⟨i, ft, h1, h2⟩ => ⟨opAt_read h2, .inl ⟨ops, i, ft, rfl, h1, h2⟩⟩
  | aggregateStruct ty ops =>
    cases ty with
    | struct_ l fs =>
      exact match hF h with
      | ⟨i, ft, h1, h2⟩ =>
        ⟨opAt_read h2, .inr (.inl ⟨l, fs, ops, i, ft, rfl, h1, h2⟩)⟩
    | _ => injection h
  | aggregateOption i ty o =>
    induction o with
    | none => injection h
    | some b =>
      have h : (match isPayload ps && isRead es b with
        | true => some b
        | false => none) = some a := h
      induction hP : isPayload ps && isRead es b with
      | false => rw [hP] at h; injection h
      | true =>
        rw [hP] at h
        injection h with h
        subst h
        exact match isPayload_inv (bool_and_left hP) with
        | ⟨ft, hp⟩ =>
          ⟨bool_and_right hP, .inr (.inr ⟨i, ty, ft, rfl, hp⟩)⟩
  | _ => injection h

/-- Reading a component of a built value gives the value of its operand. -/
theorem builtFrom_ok (h : TableOk vt m es ρ) {n : Nat} {t0 : MirTy} {w : Val}
    (hty : Trusted.MirSemantics.getElem? (tysOf es) n = some t0)
    (hs : Trusted.MirSemantics.getElem? ρ n = some (.immediate (some w)))
    {rv : Rvalue} {ps : List ProjectionElem} {a : Operand}
    (hB : builtFrom es rv ps = some a) {ls1 : List LocalSlot}
    {m1 : MemoryState}
    (hE : evalRvalueV2 (tysOf es) ρ m t0 rv vt = .ok (w, ls1, m1))
    {t : MirTy} {o : Option Val} {ls2 : List LocalSlot} {m2 : MemoryState}
    (he : readPlaceV2 (tysOf es) ρ m false ⟨n, ps⟩ = .ok (t, o, ls2, m2)) :
    ∃ t' u, evalOperandToSlotV2 (tysOf es) ρ m a = .ok (t', some u, ρ, m) ∧
      o = some u := by
  have hField : ∀ {ops : List Operand} {i : Nat} {ft : MirTy}
      {tv : List (MirTy × Val)} {l : List LocalSlot} {mm : MemoryState},
      ((∃ fs, t0 = .tuple fs) ∨ ∃ l fs, t0 = .struct_ l fs) →
      w = .tuple (argValues tv) → opAt es ops i = some a →
      evalArgOperandsV2 (tysOf es) ρ m ops = .ok (tv, l, mm) →
      ps = [.field i ft] →
      ∃ t' u, evalOperandToSlotV2 (tysOf es) ρ m a = .ok (t', some u, ρ, m) ∧
        o = some u := by
    intro ops i ft tv l mm ht hw ha hO hp
    subst hw
    subst hp
    exact match read_component ht hty hs he, opAt_ok h ha hO with
    | ⟨u, h1, h2⟩, ⟨t', u', h3, h4⟩ => by
      rw [h1] at h4
      injection h4 with h4
      subst h4
      exact ⟨t', u, h3, h2⟩
  exact match builtFrom_inv hB with
  | ⟨_, .inl ⟨ops, i, ft, hrv, hp, hA⟩⟩ => by
    subst hrv
    unfold evalRvalueV2 at hE
    dsimp only at hE
    cases t0 with
    | tuple fs =>
      dsimp only at hE
      induction hO : evalArgOperandsV2 (tysOf es) ρ m ops with
      | error k => rw [hO] at hE; injection hE
      | ok q =>
        exact match q, hO with
        | (tv, l, mm), hO => by
          rw [hO] at hE
          dsimp only at hE
          induction hC : !checkValV2List (argValues tv) fs with
          | true => rw [hC] at hE; injection hE
          | false =>
            rw [hC] at hE
            injection hE with hE
            injection hE with hE _
            exact hField (.inl ⟨fs, rfl⟩) hE.symm hA hO hp
    | unit =>
      cases ops with
      | nil => injection hA
      | cons b bs => injection hE
    | _ => injection hE
  | ⟨_, .inr (.inl ⟨l, fs, ops, i, ft, hrv, hp, hA⟩)⟩ => by
    subst hrv
    unfold evalRvalueV2 at hE
    dsimp only at hE
    induction hD : !MirTy.beq t0 (.struct_ l fs) with
    | true => rw [hD] at hE; injection hE
    | false =>
      have hD' := AutoV2.mirTy_beq_sound _ _ (bool_not_false_eq_true hD)
      rw [hD] at hE
      induction hO : evalArgOperandsV2 (tysOf es) ρ m ops with
      | error k => rw [hO] at hE; injection hE
      | ok q =>
        exact match q, hO with
        | (tv, l', mm), hO => by
          rw [hO] at hE
          dsimp only at hE
          induction hC : (!typedArgsMatchV2 tv fs ||
              !checkValV2List (argValues tv) fs) with
          | true => rw [hC] at hE; injection hE
          | false =>
            rw [hC] at hE
            injection hE with hE
            injection hE with hE _
            exact hField (.inr ⟨l, fs, hD'⟩) hE.symm hA hO hp
  | ⟨hR, .inr (.inr ⟨i, ty, ft, hrv, hp⟩)⟩ => by
    subst hrv
    subst hp
    unfold evalRvalueV2 at hE
    dsimp only at hE
    induction hD : !MirTy.beq t0 (.option ty) with
    | true => rw [hD] at hE; injection hE
    | false =>
      have hD' := AutoV2.mirTy_beq_sound _ _ (bool_not_false_eq_true hD)
      subst hD'
      rw [hD] at hE
      exact match i, hE with
      | 0, hE => by injection hE
      | i + 2, hE => by injection hE
      | 1, hE => by
        have hE : (match evalOperandToSlotV2 (tysOf es) ρ m a with
          | .error k => Except.error k
          | .ok (pTy, some pVal, locals1, mem1) =>
            if !MirTy.beq pTy ty || !checkValV2 pVal ty then
              .error .unsupported
            else .ok (Val.optionVal (some pVal), locals1, mem1)
          | .ok (_, none, _, _) => .error .undefined) = .ok (w, ls1, m1) := hE
        induction hO : evalOperandToSlotV2 (tysOf es) ρ m a with
        | error k => rw [hO] at hE; injection hE
        | ok q =>
          exact match q, hO with
          | (t', none, l, mm), hO => by rw [hO] at hE; injection hE
          | (t', some u, l, mm), hO => by
            have hK := read_keeps h hR hO
            rw [hO] at hE
            dsimp only at hE
            induction hC : (!MirTy.beq t' ty || !checkValV2 u ty) with
            | true => rw [hC] at hE; injection hE
            | false =>
              rw [hC] at hE
              injection hE with hE
              injection hE with hE _
              subst hE
              exact ⟨t', u, by rw [hK.1, hK.2], read_some hty hs he⟩

/-- `builtOp` finds an operand that only reads. -/
theorem builtOp_read {rv : Rvalue} {a : Operand}
    (h : builtOp es rv = some a) : isRead es a = true := by
  have hPl : ∀ {pl : Place}, (match nth es pl.localId with
      | some e =>
        match e.mem, e.key with
        | false, some (rv, _) => builtFrom es rv pl.projection
        | _, _ => none
      | none => none) = some a → isRead es a = true := by
    intro pl h
    induction hn : nth es pl.localId with
    | none => rw [hn] at h; injection h
    | some e =>
      rw [hn] at h
      dsimp only at h
      induction hM : e.mem with
      | true => rw [hM] at h; injection h
      | false =>
        induction hK : e.key with
        | none => rw [hM, hK] at h; injection h
        | some q =>
          exact match q, hK with
          | (rv', _), hK => by rw [hM, hK] at h; exact (builtFrom_inv h).1
  induction rv with
  | use op =>
    induction op with
    | copy pl => exact hPl h
    | _ => injection h
  | useRetag op =>
    induction op with
    | copy pl => exact hPl h
    | _ => injection h
  | _ => injection h

/-- `builtOp` finds an operand with the value that is read. -/
theorem builtOp_ok (h : TableOk vt m es ρ) {rv : Rvalue} {a : Operand}
    (hB : builtOp es rv = some a) {d : MirTy} {v : Val} {ls1 : List LocalSlot}
    {m1 : MemoryState}
    (he : evalRvalueV2 (tysOf es) ρ m d rv vt = .ok (v, ls1, m1)) :
    ∃ t, evalOperandToSlotV2 (tysOf es) ρ m a = .ok (t, some v, ρ, m) := by
  have hPl : ∀ {pl : Place}, (match nth es pl.localId with
      | some e =>
        match e.mem, e.key with
        | false, some (rv, _) => builtFrom es rv pl.projection
        | _, _ => none
      | none => none) = some a →
      evalOperandToSlotV2 (tysOf es) ρ m (.copy pl) =
        .ok (d, some v, ls1, m1) →
      ∃ t, evalOperandToSlotV2 (tysOf es) ρ m a = .ok (t, some v, ρ, m) := by
    intro pl hB he
    exact match pl, hB, he with
    | ⟨n, ps⟩, hB, he => by
      dsimp only at hB
      induction hn : Trusted.MirSemantics.getElem? es n with
      | none => rw [nth_eq, hn] at hB; injection hB
      | some e =>
        rw [nth_eq, hn] at hB
        dsimp only at hB
        induction hM : e.mem with
        | true => rw [hM] at hB; injection hB
        | false =>
          induction hK : e.key with
          | none => rw [hM, hK] at hB; injection hB
          | some q =>
            exact match q, hK with
            | (rv', st'), hK => by
              rw [hM, hK] at hB
              exact match h.value hn hM with
              | ⟨w, h1, h2⟩ => by
                have hE := h2 hK _ _ m (Grows.refl _) (Grows.refl _) (.inl rfl)
                exact match builtFrom_ok h (tysOf_get hn) h1 hB hE he with
                | ⟨t', u, h3, h4⟩ => by
                  injection h4 with h4
                  subst h4
                  exact ⟨t', h3⟩
  induction rv with
  | use op =>
    induction op with
    | copy pl => exact hPl hB (use_inv (.inl rfl) he)
    | _ => injection hB
  | useRetag op =>
    induction op with
    | copy pl => exact hPl hB (use_inv (.inr rfl) he)
    | _ => injection hB
  | _ => injection hB

end

end Anneal.EquivV2
