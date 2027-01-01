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
public import Anneal.AutoV2.Item
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Shape
public import Anneal.EquivV2.Operand
public import Anneal.EquivV2.Table

public section

/-!
# Moves out of the item of an iterator (`Anneal.EquivV2.Part`)

A `for` loop moves the payload out of the `Option` that `next` returned, or one
component of it after the other if the payload is a tuple. The value is that of
the same place in the entry of the `Option`, which itself does not change.
`partRv` finds this place, and `part_value` proves it.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The first move of a component out of local `k`: its entry, and what is
known about the local afterwards. -/
@[expose] noncomputable def firstPart (es : List Entry) (σ : List Loc)
    (mv : Bool) (k : LocalId) : Option (Nat × Loc) :=
  match mv, entryOf es σ k with
  | true, some (n, e) =>
    match e.mem with
    | false => some (n, .part n)
    | true => none
  | _, _ => none

/-- The entry that a read of the projection `ps` of local `k` reads from, and
what is known about the local after it. `mv` says whether the read moves. It
returns nothing for a read that needs no special treatment. -/
@[expose] noncomputable def partOf (es : List Entry) (σ : List Loc)
    (mv : Bool) (k : LocalId) : List ProjectionElem → Option (Nat × Loc)
  | [.downcast vi, .field fi _] =>
    match mv && (Nat.beq vi 1 && Nat.beq fi 0), entryOf es σ k with
    | true, some (n, e) =>
      match e.mem, AutoV2.asOption e.ty with
      | false, some _ => some (n, .plain)
      | _, _ => none
    | _, _ => none
  | [.downcast vi, .field fi pty, .field _ _] =>
    match Nat.beq vi 1 && Nat.beq fi 0, AutoV2.asTuple pty with
    | true, some _ =>
      match nth σ k with
      | some (.part n) => some (n, .part n)
      | _ => firstPart es σ mv k
    | _, _ => none
  | _ => none

/-- `partOf` for the operand of a use, with the operand to use instead. -/
@[expose] noncomputable def partOp (es : List Entry) (σ : List Loc) :
    Operand → Option (Operand × LocalId × Loc)
  | .move ⟨k, ps⟩ =>
    match partOf es σ true k ps with
    | some (n, l) => some (.copy ⟨n, ps⟩, k, l)
    | none => none
  | .copy ⟨k, ps⟩ =>
    match partOf es σ false k ps with
    | some (n, l) => some (.copy ⟨n, ps⟩, k, l)
    | none => none
  | .constant _ => none

/-- `partOp` for a right-hand side. -/
@[expose] noncomputable def partRv (es : List Entry) (σ : List Loc) :
    Rvalue → Option (Rvalue × LocalId × Loc)
  | .use op =>
    match partOp es σ op with
    | some (op', k, l) => some (.use op', k, l)
    | none => none
  | .useRetag op =>
    match partOp es σ op with
    | some (op', k, l) => some (.useRetag op', k, l)
    | none => none
  | _ => none

section
variable {vt : List VTableDesc} {m : MemoryState} {es : List Entry}
  {ρ : List LocalSlot} {tys : List MirTy} {ls : List LocalSlot} {σ : List Loc}

/-- A read of a component that succeeds. -/
theorem read_item_inv {k : LocalId} {i : Nat} {ts : List MirTy}
    {t0 ft t : MirTy} {sl : LocalSlot} {mv : Bool} {o : Option Val}
    {ls1 : List LocalSlot} {m1 : MemoryState}
    (hty : Trusted.MirSemantics.getElem? tys k = some t0)
    (hl : Trusted.MirSemantics.getElem? ls k = some sl)
    (he : readPlaceV2 tys ls m mv
      ⟨k, [.downcast 1, .field 0 (.tuple ts), .field i ft]⟩ =
        .ok (t, o, ls1, m1)) :
    ∃ fs v, t0 = .option (.tuple ts) ∧ ft = t ∧
      optionTupleFieldsV2 sl = some fs ∧
      Trusted.MirSemantics.getElem? ts i = some t ∧
      Trusted.MirSemantics.getElem? fs i = some (some v) ∧ o = some v ∧
      m1 = m ∧ ((mv = false ∧ ls1 = ls) ∨ (mv = true ∧ ∃ fs',
        Trusted.MirSemantics.setElem? fs i none = some fs' ∧
        Trusted.MirSemantics.setElem? ls k (.partialTuple fs') =
          some ls1)) := by
  have hR : readOptionTupleFieldV2 ls m mv k t0 sl (ts, false, i, ft) =
      .ok (t, o, ls1, m1) := by
    unfold readPlaceV2 at he
    rw [hty, hl] at he
    induction sl with
    | dead => injection he
    | _ => exact he
  unfold readOptionTupleFieldV2 at hR
  dsimp only at hR
  cases t0 with
  | option t1 =>
    cases t1 with
    | tuple parts =>
      dsimp only at hR
      induction h1 : MirTy.beq (.tuple parts) (.tuple ts) with
      | false => rw [h1] at hR; injection hR
      | true =>
        rw [h1] at hR
        have h2 := AutoV2.mirTy_beq_sound _ _ h1
        injection h2 with h2
        subst h2
        unfold optionTupleViewV2 at hR
        induction h3 : optionTupleFieldsV2 sl with
        | none => rw [h3] at hR; injection hR
        | some fs =>
          rw [h3] at hR
          have hG : (match Trusted.MirSemantics.getElem? parts i with
            | none => Except.error FaultKind.unsupported
            | some ty =>
              if !MirTy.beq ty ft then .error .unsupported
              else
                match Trusted.MirSemantics.getElem? fs i with
                | some (some v) =>
                  if !mv then .ok (ty, some v, ls, m)
                  else
                    match Trusted.MirSemantics.setElem? fs i none with
                    | some fs' =>
                      match Trusted.MirSemantics.setElem? ls k
                          (.partialTuple fs') with
                      | some locals1 => .ok (ty, some v, locals1, m)
                      | none => .error .unsupported
                    | none => .error .unsupported
                | _ => .error .undefined) = .ok (t, o, ls1, m1) := hR
          induction h4 : Trusted.MirSemantics.getElem? parts i with
          | none => rw [h4] at hG; injection hG
          | some ty =>
            rw [h4] at hG
            dsimp only at hG
            induction h5 : MirTy.beq ty ft with
            | false => rw [h5] at hG; injection hG
            | true =>
              rw [h5] at hG
              have h6 := AutoV2.mirTy_beq_sound _ _ h5
              subst h6
              induction h7 : Trusted.MirSemantics.getElem? fs i with
              | none => rw [h7] at hG; injection hG
              | some x =>
                rw [h7] at hG
                induction x with
                | none => injection hG
                | some v =>
                  induction mv with
                  | false =>
                    injection hG with hG
                    injection hG with e1 hG
                    injection hG with e2 hG
                    injection hG with e3 e4
                    subst e1
                    exact ⟨fs, v, rfl, rfl, rfl, rfl, h7, e2.symm, e4.symm,
                      .inl ⟨rfl, e3.symm⟩⟩
                  | true =>
                    have hS : (match
                        Trusted.MirSemantics.setElem? fs i none with
                      | some fs' =>
                        match Trusted.MirSemantics.setElem? ls k
                            (.partialTuple fs') with
                        | some locals1 => Except.ok (ty, some v, locals1, m)
                        | none => .error FaultKind.unsupported
                      | none => .error FaultKind.unsupported) =
                        .ok (t, o, ls1, m1) := hG
                    induction h8 : Trusted.MirSemantics.setElem? fs i none with
                    | none => rw [h8] at hS; injection hS
                    | some fs' =>
                      rw [h8] at hS
                      dsimp only at hS
                      induction h9 : Trusted.MirSemantics.setElem? ls k
                          (.partialTuple fs') with
                      | none => rw [h9] at hS; injection hS
                      | some l1 =>
                        rw [h9] at hS
                        injection hS with hS
                        injection hS with e1 hS
                        injection hS with e2 hS
                        injection hS with e3 e4
                        subst e1
                        subst e3
                        exact ⟨fs, v, rfl, rfl, rfl, rfl, h7, e2.symm,
                          e4.symm, .inr ⟨rfl, fs', h8, h9⟩⟩
    | _ => injection hR
  | _ => injection hR

theorem map_some_get : ∀ {vs : List Val} {i : Nat} {v : Val},
    Trusted.MirSemantics.getElem? (vs.map some) i = some (some v) →
      Trusted.MirSemantics.getElem? vs i = some v
  | [], _, _, h => by injection h
  | _ :: _, 0, _, h => by injection h with h
  | _ :: vs, i + 1, _, h => map_some_get (vs := vs) (i := i) h

theorem get_map_some : ∀ {vs : List Val} {i : Nat} {v : Val},
    Trusted.MirSemantics.getElem? vs i = some v →
      Trusted.MirSemantics.getElem? (vs.map some) i = some (some v)
  | [], _, _, h => by injection h
  | _ :: _, 0, _, h => by
    injection h with h
    subst h
    rfl
  | _ :: vs, i + 1, _, h => get_map_some (vs := vs) (i := i) h

/-- Moving the payload out of an `Option`. A copy of it has the same value. -/
theorem read_payload_inv {k : LocalId} {inner ft t : MirTy} {v0 : Val}
    {o : Option Val} {ls1 : List LocalSlot} {m1 : MemoryState}
    (hty : Trusted.MirSemantics.getElem? tys k = some (.option inner))
    (hl : Trusted.MirSemantics.getElem? ls k = some (.immediate (some v0)))
    (he : readPlaceV2 tys ls m true ⟨k, [.downcast 1, .field 0 ft]⟩ =
      .ok (t, o, ls1, m1)) :
    m1 = m ∧ Trusted.MirSemantics.setElem? ls k (.movedEnumDiscr 1) =
        some ls1 ∧
      ∀ {τ' : List MirTy} {ρ' : List LocalSlot} {n : LocalId}
        (m' : MemoryState),
          Trusted.MirSemantics.getElem? τ' n = some (.option inner) →
          Trusted.MirSemantics.getElem? ρ' n = some (.immediate (some v0)) →
          readPlaceV2 τ' ρ' m' false ⟨n, [.downcast 1, .field 0 ft]⟩ =
            .ok (t, o, ρ', m') := by
  have hItem : optionTupleFieldV2 1 [.field 0 ft] = none := by
    cases ft <;> rfl
  have hGate : ∀ {x y : Except FaultKind
      (MirTy × Option Val × List LocalSlot × MemoryState)},
      (if true && !true then y else x) = .ok (t, o, ls1, m1) →
        x = .ok (t, o, ls1, m1) := fun h => h
  have hNoIdx : ∀ (τ' : List MirTy) (ρ' : List LocalSlot) (m' : MemoryState),
      resolveIndexProjsV2 τ' ρ' m' [.downcast 1, .field 0 ft] =
        .ok [.downcast 1, .field 0 ft] := fun _ _ _ => rfl
  unfold readPlaceV2 at he
  rw [hty, hl] at he
  dsimp only at he
  rw [hItem] at he
  have he := hGate he
  rw [hNoIdx] at he
  dsimp only at he
  induction h1 : projectValFieldV2 (.option inner) v0 [.downcast 1, .field 0 ft]
    with
  | error e => rw [h1] at he; injection he
  | ok q =>
    exact match q, h1 with
    | (fty, fv), h1 => by
      rw [h1] at he
      have he : (match Trusted.MirSemantics.setElem? ls k
          (.movedEnumDiscr 1) with
        | some locals1 => Except.ok (fty, some fv, locals1, m)
        | none => .error FaultKind.unsupported) = .ok (t, o, ls1, m1) := he
      induction h2 : Trusted.MirSemantics.setElem? ls k (.movedEnumDiscr 1) with
      | none => rw [h2] at he; injection he
      | some l =>
        rw [h2] at he
        injection he with he
        injection he with e1 he
        injection he with e2 he
        injection he with e3 e4
        subst e1
        subst e2
        subst e3
        refine ⟨e4.symm, rfl, fun {τ' ρ' n} m' h3 h4 => ?_⟩
        unfold readPlaceV2
        rw [h3, h4]
        dsimp only
        rw [hItem]
        change (match resolveIndexProjsV2 τ' ρ' m'
            [.downcast 1, .field 0 ft] with
          | .error k => Except.error k
          | .ok projs =>
            match projectValFieldV2 (.option inner) v0 projs with
            | .error k =>
              match readUnionPartV2 (.option inner) v0 projs k with
              | .error k' => .error k'
              | .ok (fty, o) => .ok (fty, o, ρ', m')
            | .ok (fty, fv) => .ok (fty, some fv, ρ', m')) = _
        rw [hNoIdx]
        dsimp only
        rw [h1]

theorem fields_inv {v0 : Val} {fs : List (Option Val)}
    (h : optionTupleFieldsV2 (.immediate (some v0)) = some fs) :
    ∃ vs, v0 = .optionVal (some (.tuple vs)) ∧ fs = vs.map some := by
  cases v0 with
  | optionVal o =>
    induction o with
    | none => injection h
    | some x =>
      cases x with
      | tuple vs =>
        injection h with h
        exact ⟨vs, rfl, h.symm⟩
      | _ => injection h
  | _ => injection h

/-- Reading a component when the local has the tuple `vs` of entry `n`, or what
is left of it. -/
theorem component_ok (h : Tracks tys ls σ (tysOf es) ρ) {mv : Bool}
    {k n : LocalId} {i : Nat} {ts : List MirTy} {t0 ft t : MirTy}
    {sl : LocalSlot} {vs : List Val} {fs : List (Option Val)}
    {o : Option Val} {ls1 : List LocalSlot} {m1 : MemoryState}
    (hty : Trusted.MirSemantics.getElem? tys k = some t0)
    (hτ : Trusted.MirSemantics.getElem? (tysOf es) n = some t0)
    (hl : Trusted.MirSemantics.getElem? ls k = some sl)
    (hρ : Trusted.MirSemantics.getElem? ρ n =
      some (.immediate (some (.optionVal (some (.tuple vs))))))
    (hf : optionTupleFieldsV2 sl = some fs)
    (hR : ∀ {i : Nat} {v : Val}, Trusted.MirSemantics.getElem? fs i =
      some (some v) → Trusted.MirSemantics.getElem? vs i = some v)
    (hKeep : mv = false → ∃ fs, sl = .partialTuple fs)
    (he : readPlaceV2 tys ls m mv
      ⟨k, [.downcast 1, .field 0 (.tuple ts), .field i ft]⟩ =
        .ok (t, o, ls1, m1)) :
    m1 = m ∧ Tracks tys ls1 (putAt k (.part n) σ) (tysOf es) ρ ∧
      ∀ {τ' : List MirTy} {ρ' : List LocalSlot} (m' : MemoryState),
        Grows (tysOf es) τ' → Grows ρ ρ' →
          readPlaceV2 τ' ρ' m' false
            ⟨n, [.downcast 1, .field 0 (.tuple ts), .field i ft]⟩ =
              .ok (t, o, ρ', m') := by
  exact match read_item_inv hty hl he with
  | ⟨fs1, v, e1, e2, hf1, hi, hv, e3, e4, hOr⟩ => by
    subst e1
    subst e2
    subst e3
    rw [hf] at hf1
    injection hf1 with hf1
    subst hf1
    refine ⟨e4, ?_, fun m' g1 g2 => AutoV2.read_item false (g1 hτ) (g2 hρ)
      (fun hc => nomatch hc) rfl hi (get_map_some (hR hv))⟩
    exact match hOr with
    | .inl ⟨h1, h2⟩ => by
      subst h2
      exact match hKeep h1 with
      | ⟨fs2, h3⟩ => by
        subst h3
        injection hf with hf
        subst hf
        exact h.put (AutoV2.setElem?_self hl)
          ⟨_, vs, fs2, hty, hτ, hl, hρ, hR⟩
    | .inr ⟨_, fs', h2, h3⟩ => by
      have hS := AutoV2.setElem?_some h2
      refine h.put h3 ⟨_, vs, fs', hty, hτ, (AutoV2.setElem?_some h3).1, hρ,
        fun {j u} hj => ?_⟩
      induction Nat.decEq j i with
      | isTrue hji =>
        subst hji
        rw [hS.1] at hj
        injection hj with hj; injection hj
      | isFalse hji =>
        rw [hS.2.1 j hji] at hj
        exact hR hj

/-- What `partOf` finds is right: the read has the same value there. -/
theorem partOf_ok (hT : TableOk vt m es ρ)
    (h : Tracks tys ls σ (tysOf es) ρ) {mv : Bool} {k : LocalId}
    {ps : List ProjectionElem} {n : Nat} {l : Loc}
    (hP : partOf es σ mv k ps = some (n, l)) {t : MirTy} {o : Option Val}
    {ls1 : List LocalSlot} {m1 : MemoryState}
    (hE : readPlaceV2 tys ls m mv ⟨k, ps⟩ = .ok (t, o, ls1, m1)) :
    m1 = m ∧ Tracks tys ls1 (putAt k l σ) (tysOf es) ρ ∧
      ∀ {τ' : List MirTy} {ρ' : List LocalSlot} (m' : MemoryState),
        Grows (tysOf es) τ' → Grows ρ ρ' →
          readPlaceV2 τ' ρ' m' false ⟨n, ps⟩ = .ok (t, o, ρ', m') := by
  -- An entry outside of memory holds a value.
  have hEntry : ∀ {n : Nat} {e : Entry}, entryOf es σ k = some (n, e) →
      e.mem = false → ∃ v0, Trusted.MirSemantics.getElem? tys k = some e.ty ∧
        Trusted.MirSemantics.getElem? (tysOf es) n = some e.ty ∧
        Trusted.MirSemantics.getElem? ls k = some (.immediate (some v0)) ∧
        Trusted.MirSemantics.getElem? ρ n =
          some (.immediate (some v0)) := by
    intro n e hk hM
    exact match h.entry hT hk with
    | ⟨s, h1, h2, h3, h4⟩ => by
      unfold Entry.Ok at h4
      rw [hM] at h4
      exact match h4 with
      | ⟨v0, h5, _⟩ => by
        subst h5
        exact ⟨v0, h1, tysOf_get (entryOf_inv hk).2, h2, h3⟩
  have hOne : ∀ {vi fi : Nat} {ft : MirTy},
      partOf es σ mv k [.downcast vi, .field fi ft] = some (n, l) →
      readPlaceV2 tys ls m mv ⟨k, [.downcast vi, .field fi ft]⟩ =
        .ok (t, o, ls1, m1) →
      m1 = m ∧ Tracks tys ls1 (putAt k l σ) (tysOf es) ρ ∧
        ∀ {τ' : List MirTy} {ρ' : List LocalSlot} (m' : MemoryState),
          Grows (tysOf es) τ' → Grows ρ ρ' →
            readPlaceV2 τ' ρ' m' false ⟨n, [.downcast vi, .field fi ft]⟩ =
              .ok (t, o, ρ', m') := by
    intro vi fi ft hp he
    unfold partOf at hp
    dsimp only at hp
    induction hg : (mv && (Nat.beq vi 1 && Nat.beq fi 0)) with
    | false => rw [hg] at hp; injection hp
    | true =>
      rw [hg] at hp
      have g1 := bool_and_left hg
      have g2 := bool_and_right hg
      have e1 := nat_eq_of_beq (bool_and_left g2)
      have e2 := nat_eq_of_beq (bool_and_right g2)
      subst g1
      subst e1
      subst e2
      induction hk : entryOf es σ k with
      | none => rw [hk] at hp; injection hp
      | some q =>
        exact match q, hk with
        | (n', e), hk => by
          rw [hk] at hp
          dsimp only at hp
          induction hM : e.mem with
          | true => rw [hM] at hp; injection hp
          | false =>
            induction hO : AutoV2.asOption e.ty with
            | none => rw [hM, hO] at hp; injection hp
            | some inner =>
              rw [hM, hO] at hp
              injection hp with hp
              injection hp with e3 e4
              subst e3
              subst e4
              exact match hEntry hk hM with
              | ⟨v0, h1, h2, h3, h4⟩ => by
                rw [AutoV2.asOption_eq hO] at h1 h2
                have hR := read_payload_inv h1 h3 he
                refine ⟨hR.1, h.put hR.2.1 ?_, fun m' g1 g2 =>
                  hR.2.2 m' (g1 h2) (g2 h4)⟩
                intro p hp
                rw [(AutoV2.setElem?_some hR.2.1).1] at hp
                injection hp with hp; injection hp
  have hTwo : ∀ {vi fi i : Nat} {pty ft : MirTy},
      partOf es σ mv k [.downcast vi, .field fi pty, .field i ft] =
        some (n, l) →
      readPlaceV2 tys ls m mv
        ⟨k, [.downcast vi, .field fi pty, .field i ft]⟩ =
          .ok (t, o, ls1, m1) →
      m1 = m ∧ Tracks tys ls1 (putAt k l σ) (tysOf es) ρ ∧
        ∀ {τ' : List MirTy} {ρ' : List LocalSlot} (m' : MemoryState),
          Grows (tysOf es) τ' → Grows ρ ρ' →
            readPlaceV2 τ' ρ' m' false
              ⟨n, [.downcast vi, .field fi pty, .field i ft]⟩ =
                .ok (t, o, ρ', m') := by
    intro vi fi i pty ft hp he
    unfold partOf at hp
    dsimp only at hp
    induction hg : (Nat.beq vi 1 && Nat.beq fi 0) with
    | false => rw [hg] at hp; injection hp
    | true =>
      rw [hg] at hp
      have e1 := nat_eq_of_beq (bool_and_left hg)
      have e2 := nat_eq_of_beq (bool_and_right hg)
      subst e1
      subst e2
      induction hts : AutoV2.asTuple pty with
      | none => rw [hts] at hp; injection hp
      | some ts =>
        rw [hts] at hp
        dsimp only at hp
        have e3 := AutoV2.asTuple_eq hts
        subst e3
        have hMove : firstPart es σ mv k = some (n, l) →
            m1 = m ∧ Tracks tys ls1 (putAt k l σ) (tysOf es) ρ ∧
              ∀ {τ' : List MirTy} {ρ' : List LocalSlot} (m' : MemoryState),
                Grows (tysOf es) τ' → Grows ρ ρ' →
                  readPlaceV2 τ' ρ' m' false
                    ⟨n, [.downcast 1, .field 0 (.tuple ts), .field i ft]⟩ =
                      .ok (t, o, ρ', m') := by
          intro hp
          unfold firstPart at hp
          induction mv with
          | false => injection hp
          | true =>
            induction hk : entryOf es σ k with
            | none => rw [hk] at hp; injection hp
            | some q =>
              exact match q, hk with
              | (n', e), hk => by
                rw [hk] at hp
                dsimp only at hp
                induction hM : e.mem with
                | true => rw [hM] at hp; injection hp
                | false =>
                  rw [hM] at hp
                  injection hp with hp
                  injection hp with e4 e5
                  subst e4
                  subst e5
                  exact match hEntry hk hM with
                  | ⟨v0, h1, h2, h3, h4⟩ => by
                    exact match read_item_inv h1 h3 he with
                    | ⟨fs, _, _, _, hf, _⟩ => by
                      exact match fields_inv hf with
                      | ⟨vs, e6, e7⟩ => by
                        subst e6
                        subst e7
                        exact component_ok h h1 h2 h3 h4 hf map_some_get
                          (fun hc => by injection hc) he
        rw [nth_eq] at hp
        induction hs : Trusted.MirSemantics.getElem? σ k with
        | none => rw [hs] at hp; exact hMove hp
        | some l0 =>
          rw [hs] at hp
          induction l0 with
          | part n0 =>
            injection hp with hp
            injection hp with e4 e5
            subst e4
            subst e5
            exact match h.loc hs with
            | ⟨t0, vs, fs, h1, h2, h3, h4, h5⟩ =>
              component_ok h h1 h2 h3 h4 rfl h5 (fun _ => ⟨fs, rfl⟩) he
          | _ => exact hMove hp
  exact match ps, hP, hE with
  | [.downcast _, .field _ _], hp, he => hOne hp he
  | [.downcast _, .field _ _, .field _ _], hp, he => hTwo hp he
  | [], hp, _ => by injection hp
  | .field _ _ :: _, hp, _ => by injection hp
  | .index _ :: _, hp, _ => by injection hp
  | .deref :: _, hp, _ => by injection hp
  | .constantIndex _ _ _ :: _, hp, _ => by injection hp
  | .subslice _ _ _ :: _, hp, _ => by injection hp
  | .unsupported :: _, hp, _ => by injection hp
  | [.downcast _], hp, _ => by injection hp
  | .downcast _ :: .index _ :: _, hp, _ => by injection hp
  | .downcast _ :: .deref :: _, hp, _ => by injection hp
  | .downcast _ :: .constantIndex _ _ _ :: _, hp, _ => by injection hp
  | .downcast _ :: .subslice _ _ _ :: _, hp, _ => by injection hp
  | .downcast _ :: .downcast _ :: _, hp, _ => by injection hp
  | .downcast _ :: .unsupported :: _, hp, _ => by injection hp
  | .downcast _ :: .field _ _ :: .index _ :: _, hp, _ => by injection hp
  | .downcast _ :: .field _ _ :: .deref :: _, hp, _ => by injection hp
  | .downcast _ :: .field _ _ :: .constantIndex _ _ _ :: _, hp, _ => by
    injection hp
  | .downcast _ :: .field _ _ :: .subslice _ _ _ :: _, hp, _ => by injection hp
  | .downcast _ :: .field _ _ :: .downcast _ :: _, hp, _ => by injection hp
  | .downcast _ :: .field _ _ :: .unsupported :: _, hp, _ => by injection hp
  | .downcast _ :: .field _ _ :: .field _ _ :: _ :: _, hp, _ => by injection hp

/-- `partOp` is right. -/
theorem partOp_ok (hT : TableOk vt m es ρ)
    (h : Tracks tys ls σ (tysOf es) ρ) {op op' : Operand} {k : LocalId}
    {l : Loc} (hp : partOp es σ op = some (op', k, l)) {t : MirTy}
    {o : Option Val} {ls1 : List LocalSlot} {m1 : MemoryState}
    (he : evalOperandToSlotV2 tys ls m op = .ok (t, o, ls1, m1)) :
    m1 = m ∧ Tracks tys ls1 (putAt k l σ) (tysOf es) ρ ∧
      ∀ {τ' : List MirTy} {ρ' : List LocalSlot} (m' : MemoryState),
        Grows (tysOf es) τ' → Grows ρ ρ' →
          evalOperandToSlotV2 τ' ρ' m' op' = .ok (t, o, ρ', m') := by
  exact match op, hp, he with
  | .constant _, hp, _ => by injection hp
  | .move ⟨j, ps⟩, hp, he => by
    unfold partOp at hp
    dsimp only at hp
    induction hq : partOf es σ true j ps with
    | none => rw [hq] at hp; injection hp
    | some q =>
      rw [hq] at hp
      exact match q, hq, hp with
      | (n, l'), hq, hp => by
        injection hp with hp
        injection hp with e1 hp
        injection hp with e2 e3
        subst e1
        subst e2
        subst e3
        exact partOf_ok hT h hq he
  | .copy ⟨j, ps⟩, hp, he => by
    unfold partOp at hp
    dsimp only at hp
    induction hq : partOf es σ false j ps with
    | none => rw [hq] at hp; injection hp
    | some q =>
      rw [hq] at hp
      exact match q, hq, hp with
      | (n, l'), hq, hp => by
        injection hp with hp
        injection hp with e1 hp
        injection hp with e2 e3
        subst e1
        subst e2
        subst e3
        exact partOf_ok hT h hq he

/-- The right-hand side that `partRv` finds computes the same value. -/
theorem partRv_ok (hT : TableOk vt m es ρ)
    (h : Tracks tys ls σ (tysOf es) ρ) {d : MirTy} {rv rv' : Rvalue}
    {k : LocalId} {l : Loc} (hp : partRv es σ rv = some (rv', k, l)) {v : Val}
    {ls1 : List LocalSlot} {m1 : MemoryState}
    (he : evalRvalueV2 tys ls m d rv vt = .ok (v, ls1, m1)) :
    m1 = m ∧ Tracks tys ls1 (putAt k l σ) (tysOf es) ρ ∧
      Computes vt m (tysOf es) ρ d rv' false v := by
  have hOp : ∀ {op op' : Operand}, partOp es σ op = some (op', k, l) →
      ∀ {t : MirTy} {o : Option Val} {ls1 : List LocalSlot}
        {m1 : MemoryState},
        evalOperandToSlotV2 tys ls m op = .ok (t, o, ls1, m1) →
        m1 = m ∧ Tracks tys ls1 (putAt k l σ) (tysOf es) ρ ∧
          ∀ {τ' : List MirTy} {ρ' : List LocalSlot} (m' : MemoryState),
            Grows (tysOf es) τ' → Grows ρ ρ' →
              evalOperandToSlotV2 τ' ρ' m' op' = .ok (t, o, ρ', m') :=
    fun hp _ _ _ _ he => partOp_ok hT h hp he
  induction rv with
  | use op =>
    unfold partRv at hp
    dsimp only at hp
    induction hq : partOp es σ op with
    | none => rw [hq] at hp; injection hp
    | some q =>
      rw [hq] at hp
      exact match q, hq, hp with
      | (op', k', l'), hq, hp => by
        injection hp with hp
        injection hp with e1 hp
        injection hp with e2 e3
        subst e1
        subst e2
        subst e3
        revert he
        unfold evalRvalueV2
        dsimp only
        induction hO : evalOperandToSlotV2 tys ls m op with
        | error e => exact fun he => (by injection he)
        | ok r =>
          exact match r, hO with
          | (t, o, l1, mm), hO => by
            have hR := hOp hq hO
            dsimp only
            intro he
            refine ⟨?_, ?_, fun τ' ρ' m' g1 g2 _ => ?_⟩
            · revert he
              induction !MirTy.beq t d with
              | true => exact fun he => (by injection he)
              | false =>
                induction o with
                | none => exact fun he => (by injection he)
                | some v' =>
                  intro he
                  injection he with he
                  injection he with _ he
                  injection he with _ he
                  rw [← he]
                  exact hR.1
            · revert he
              induction !MirTy.beq t d with
              | true => exact fun he => (by injection he)
              | false =>
                induction o with
                | none => exact fun he => (by injection he)
                | some v' =>
                  intro he
                  injection he with he
                  injection he with _ he
                  injection he with he _
                  rw [← he]
                  exact hR.2.1
            · unfold evalRvalueV2
              dsimp only
              rw [hR.2.2 m' g1 g2]
              dsimp only
              revert he
              induction !MirTy.beq t d with
              | true => exact fun he => (by injection he)
              | false =>
                induction o with
                | none => exact fun he => (by injection he)
                | some v' =>
                  intro he
                  injection he with he
                  injection he with he _
                  rw [← he]
                  rfl
  | useRetag op =>
    unfold partRv at hp
    dsimp only at hp
    induction hq : partOp es σ op with
    | none => rw [hq] at hp; injection hp
    | some q =>
      rw [hq] at hp
      exact match q, hq, hp with
      | (op', k', l'), hq, hp => by
        injection hp with hp
        injection hp with e1 hp
        injection hp with e2 e3
        subst e1
        subst e2
        subst e3
        revert he
        unfold evalRvalueV2
        dsimp only
        induction hO : evalOperandToSlotV2 tys ls m op with
        | error e => exact fun he => (by injection he)
        | ok r =>
          exact match r, hO with
          | (t, o, l1, mm), hO => by
            have hR := hOp hq hO
            have hmm := hR.1
            subst hmm
            dsimp only
            intro he
            have hGo : ls1 = l1 ∧ m1 = mm ∧
                ∀ {τ' : List MirTy} {ρ' : List LocalSlot},
                  Grows (tysOf es) τ' → Grows ρ ρ' →
                    evalRvalueV2 τ' ρ' mm d (.useRetag op') vt =
                      .ok (v, ρ', mm) := by
              have hE : ∀ {τ' : List MirTy} {ρ' : List LocalSlot},
                  Grows (tysOf es) τ' → Grows ρ ρ' →
                    evalOperandToSlotV2 τ' ρ' mm op' = .ok (t, o, ρ', mm) :=
                fun g1 g2 => hR.2.2 mm g1 g2
              revert he
              induction hB : !MirTy.beq t d with
              | true => exact fun he => (by injection he)
              | false =>
                induction o with
                | none => exact fun he => (by injection he)
                | some v' =>
                  dsimp only
                  induction hV : !(if !tyHasDynV2 t then refsValidInMem mm t v'
                      else refsValidInMemWithVTables vt mm t v') with
                  | true => exact fun he => (by injection he)
                  | false =>
                    intro he
                    injection he with he
                    injection he with h0 he
                    injection he with h1 h2
                    subst h0
                    refine ⟨h1.symm, h2.symm, fun {τ' ρ'} g1 g2 => ?_⟩
                    unfold evalRvalueV2
                    dsimp only
                    rw [hE g1 g2]
                    dsimp only
                    rw [hB, hV]
                    rfl
            refine ⟨hGo.2.1, ?_, fun τ' ρ' m' g1 g2 hm => ?_⟩
            · rw [hGo.1]
              exact hR.2.1
            · induction hm with
              | inl hm => subst hm; exact hGo.2.2 g1 g2
              | inr hm => injection hm
  | _ => injection hp

end

end Anneal.EquivV2
