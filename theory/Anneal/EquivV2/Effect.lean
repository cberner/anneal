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
public import Anneal.AutoV2.Lists
public import Anneal.EquivV2.Flat
public import Anneal.EquivV2.Nums
public import Anneal.EquivV2.Table

public section

/-!
# Changes of memory (`Anneal.EquivV2.Effect`)

Both bodies must change memory in the same way and in the same order. An `Eff`
describes one change by entries of the shared table, so equal descriptions have
equal results.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- A change of memory. It may make one new value:
- `dealloc n` ends the storage at the address in entry `n`.
- `alloc d c` allocates the constant `c` and makes a reference of type `d`.
- `promote t n` moves the value of entry `n`, or an empty local, into memory.
  The new value is its address.
- `store dst d n` writes entry `n` to a place.
- `core op args d` calls a core operation, whose result is the new value. -/
inductive Eff where
  | dealloc (n : Nat)
  | alloc (d : MirTy) (c : ConstOperand)
  | promote (t : MirTy) (n : Option Nat)
  | store (dst : Place) (d : MirTy) (n : Nat)
  | core (op : CoreCallOp) (args : List Operand) (d : MirTy)

/-- The type of the new value, and whether it is an address. -/
@[expose] def Eff.made : Eff → Option (MirTy × Bool)
  | .dealloc _ | .store _ _ _ => none
  | .alloc d _ | .core _ _ d => some (d, false)
  | .promote t _ => some (t, true)

/-- The slot of an entry, or an empty slot. -/
@[expose] noncomputable def slotOf (ρ : List LocalSlot) :
    Option Nat → Option LocalSlot
  | some i => Trusted.MirSemantics.getElem? ρ i
  | none => some (.immediate none)

/-- The result of an effect: memory, and the slot of the new value. -/
@[expose] noncomputable def Eff.run (vt : List VTableDesc) (m : MemoryState)
    (τ : List MirTy) (ρ : List LocalSlot) :
    Eff → Option (MemoryState × Option LocalSlot)
  | .dealloc n =>
    match Trusted.MirSemantics.getElem? ρ n with
    | some s =>
      match deallocateLocal m s with
      | .ok m' => some (m', none)
      | .error _ => none
    | none => none
  | .alloc d c =>
    match evalOperandToSlotV2 [] [] m (.constant c) with
    | .ok (_, some v, _, m') =>
      match checkValV2 v d with
      | true => some (m', some (.immediate (some v)))
      | false => none
    | _ => none
  | .promote t n =>
    match slotOf ρ n with
    | some s =>
      match promoteLocalToMemory [t] [s] m 0 with
      | .ok (_, mp, _, m') => some (m', some (.indirect mp))
      | .error _ => none
    | none => none
  | .store dst d n =>
    match Trusted.MirSemantics.getElem? ρ n with
    | some (.immediate (some v)) =>
      match resolvePlaceDestV2 τ ρ m dst d with
      | .ok dest =>
        match writePlaceDestV2 ρ m dest d v with
        | .ok (_, m') => some (m', none)
        | .error _ => none
      | .error _ => none
    | _ => none
  | .core op args d =>
    match evalArgOperandsV2 τ ρ m args with
    | .ok (vs, _, _) =>
      match coreRun vt m op vs d with
      | .ok v m' =>
        match checkValV2 v d with
        | true => some (m', some (.immediate (some v)))
        | false => none
      | _ => none
    | .error _ => none

/-- The slot of the new value is of the kind that `Eff.made` says. -/
@[expose] def Fits : Option (MirTy × Bool) → Option LocalSlot → Prop
  | none, none => True
  | some (_, true), some s => ∃ p, s = .indirect p
  | some (d, false), some s => ∃ v, s = .immediate (some v) ∧ checkValV2 v d = true
  | _, _ => False

section
variable {vt : List VTableDesc} {m m' : MemoryState} {τ : List MirTy}
  {ρ : List LocalSlot} {es : List Entry}

theorem run_fits {e : Eff} {s : Option LocalSlot}
    (h : e.run vt m τ ρ = some (m', s)) : Fits e.made s := by
  cases e with
  | dealloc n =>
    unfold Eff.run at h
    dsimp only at h
    cases h1 : Trusted.MirSemantics.getElem? ρ n with
    | none => rw [h1] at h; injection h
    | some sl =>
      rw [h1] at h
      dsimp only at h
      cases h2 : deallocateLocal m sl with
      | error e => rw [h2] at h; injection h
      | ok m2 => rw [h2] at h; injection h with h; cases h; exact trivial
  | alloc d c =>
    unfold Eff.run at h
    dsimp only at h
    cases h1 : evalOperandToSlotV2 [] [] m (.constant c) with
    | error e => rw [h1] at h; injection h
    | ok q =>
      exact match q, h1 with
      | (t, none, l, m2), h1 => by rw [h1] at h; injection h
      | (t, some v, l, m2), h1 => by
        rw [h1] at h
        dsimp only at h
        cases h2 : checkValV2 v d with
        | false => rw [h2] at h; injection h
        | true =>
          rw [h2] at h
          injection h with h
          injection h with _ h
          subst h
          exact ⟨v, rfl, h2⟩
  | promote t n =>
    unfold Eff.run at h
    dsimp only at h
    cases h1 : slotOf ρ n with
    | none => rw [h1] at h; injection h
    | some sl =>
      rw [h1] at h
      dsimp only at h
      cases h2 : promoteLocalToMemory [t] [sl] m 0 with
      | error e => rw [h2] at h; injection h
      | ok q =>
        exact match q, h2 with
        | (_, mp, _, m2), h2 => by
          rw [h2] at h
          injection h with h
          injection h with _ h
          subst h
          exact ⟨mp, rfl⟩
  | store dst d n =>
    unfold Eff.run at h
    dsimp only at h
    cases h1 : Trusted.MirSemantics.getElem? ρ n with
    | none => rw [h1] at h; injection h
    | some sl =>
      rw [h1] at h
      cases sl with
      | immediate o =>
        cases o with
        | none => injection h
        | some v =>
          dsimp only at h
          cases h2 : resolvePlaceDestV2 τ ρ m dst d with
          | error e => rw [h2] at h; injection h
          | ok dest =>
            rw [h2] at h
            dsimp only at h
            cases h3 : writePlaceDestV2 ρ m dest d v with
            | error e => rw [h3] at h; injection h
            | ok q =>
              rw [h3] at h
              exact match q, h with
              | (_, _), h => by injection h with h; cases h; exact trivial
      | _ => injection h
  | core op args d =>
    unfold Eff.run at h
    dsimp only at h
    cases h1 : evalArgOperandsV2 τ ρ m args with
    | error e => rw [h1] at h; injection h
    | ok q =>
      exact match q, h1 with
      | (vs, _, _), h1 => by
        rw [h1] at h
        dsimp only at h
        cases h2 : coreRun vt m op vs d with
        | ok v m2 =>
          rw [h2] at h
          dsimp only at h
          cases h3 : checkValV2 v d with
          | false => rw [h3] at h; injection h
          | true =>
            rw [h3] at h
            injection h with h
            injection h with _ h
            subst h
            exact ⟨v, rfl, h3⟩
        | _ => rw [h2] at h; injection h

/-- Whether a core operation returned the value of the entry and depends on
integers only. -/
@[expose] noncomputable def pureCall (es : List Entry) (e : Entry) : Bool :=
  match e.call with
  | some (op, as) =>
    match arity op with
    | 0 => false
    | n + 1 => (Nat.beq as.length (n + 1) && as.all (isInt es)) &&
        (stableArgs (ownRen es) as &&
          match rnArgs (ownRen es) as with
          | some (as', []) => listEq operandEq as' as
          | _ => false)
  | none => false

/-- What still holds of an entry when memory changed. `out` says whether a
pointer that is `Outside` still is, `load` whether the computation of the value
still gives the same value although it reads memory, and `call` whether the core
operation still returns the value. -/
@[expose] def keepKey (out load call : Bool) (e : Entry) : Entry where
  ty := e.ty
  mem := e.mem
  key :=
    match e.key, load with
    | some (_, false), false => none
    | k, _ => k
  fact :=
    match e.fact, out with
    | .outside, false => .none
    | f, _ => f
  call :=
    match call with
    | true => e.call
    | false => none

/-- The table after any change of memory. -/
@[expose] noncomputable def forget (es : List Entry) : List Entry :=
  es.map (fun e => keepKey false false (pureCall es e) e)

theorem tysOf_map {f : Entry → Entry} (hf : ∀ e, (f e).ty = e.ty) :
    ∀ es : List Entry, tysOf (es.map f) = tysOf es
  | [] => rfl
  | e :: es => by
    have ih := tysOf_map hf es
    change (f e).ty :: tysOf (es.map f) = e.ty :: tysOf es
    rw [hf, ih]

theorem tysOf_forget (es : List Entry) : tysOf (forget es) = tysOf es :=
  tysOf_map (f := fun e => keepKey false false (pureCall es e) e)
    (fun _ => rfl) es

theorem length_forget (es : List Entry) : (forget es).length = es.length :=
  length_map _ es

/-- `pureCall` is right. -/
theorem pureCall_ok (h : TableOk vt m es ρ) {e : Entry} {op : CoreCallOp}
    {as : List Operand} {d : MirTy} {v : Val} (hP : pureCall es e = true)
    (hk : e.call = some (op, as))
    (hC : Calls vt m (tysOf es) ρ d op as v) :
    Calls vt m' (tysOf es) ρ d op as v := by
  unfold pureCall at hP
  rw [hk] at hP
  dsimp only at hP
  cases hA : arity op with
  | zero => rw [hA] at hP; injection hP
  | succ n =>
    rw [hA] at hP
    have h1 := bool_and_left hP
    have h2 := bool_and_right hP
    have hSt := bool_and_left h2
    have hRn := bool_and_right h2
    cases hr : rnArgs (ownRen es) as with
    | none => rw [hr] at hRn; injection hRn
    | some q =>
      exact match q, hr with
      | (_, _ :: _), hr => by rw [hr] at hRn; injection hRn
      | (as', []), hr => by
        rw [hr] at hRn
        have hE := listEq_sound operandEq_sound hRn
        subst hE
        exact match hC with
        | ⟨vs, h3, h4⟩ => by
          have hV := h4 _ _ (Grows.refl _) (Grows.refl _)
          have hI := ints_ok h (bool_and_right h1) hV
          rw [nat_eq_of_beq (bool_and_left h1), ← hA] at hI
          exact ⟨vs, (steady_arity hA hI).same h3, fun τ' ρ' hτ hρ =>
            (args_rn (own_sees h hτ hρ) hr (.inr hSt) hV).2.2⟩

/-- `keepKey` keeps what is true. -/
theorem keep_ok (h : TableOk vt m es ρ) {out : Bool} {load : Entry → Bool}
    (hO : out = true → ∀ {v : Val}, Outside m ρ v → Outside m' ρ v)
    (hL : ∀ {n : Nat} {e : Entry} {rv : Rvalue} {v : Val},
      Trusted.MirSemantics.getElem? es n = some e → load e = true →
        e.key = some (rv, false) →
          Computes vt m (tysOf es) ρ e.ty rv false v →
            Computes vt m' (tysOf es) ρ e.ty rv false v) :
    TableOk vt m'
      (es.map (fun e => keepKey out (load e) (pureCall es e) e)) ρ := by
  have hGet : ∀ {n : Nat} {e' : Entry}, Trusted.MirSemantics.getElem?
      (es.map (fun e => keepKey out (load e) (pureCall es e) e)) n = some e' →
        ∃ e, Trusted.MirSemantics.getElem? es n = some e ∧
          e' = keepKey out (load e) (pureCall es e) e := by
    intro n e' hn
    rw [AutoV2.getElem?_map] at hn
    cases he : Trusted.MirSemantics.getElem? es n with
    | none => rw [he] at hn; injection hn
    | some e => rw [he] at hn; injection hn with hn; exact ⟨e, rfl, hn.symm⟩
  refine ⟨h.len.trans (length_map _ es).symm, fun {n e'} hn => ?_,
    fun {n e' v} hn hF hv => ?_⟩
  · exact match hGet hn with
    | ⟨e, he, hE⟩ => by
      subst hE
      rw [tysOf_map (f := fun e => keepKey out (load e) (pureCall es e) e)
        (fun _ => rfl)]
      exact match h.slot he with
      | ⟨s, h1, h2⟩ => by
        refine ⟨s, h1, ?_⟩
        unfold Entry.Ok at h2
        unfold Entry.Ok
        change match e.mem with | true => _ | false => _
        cases hM : e.mem with
        | true => rw [hM] at h2; exact h2
        | false =>
          rw [hM] at h2
          exact match h2 with
          | ⟨v, h3, h4, h5, h6, h7⟩ => by
            refine ⟨v, h3, h4, ?_, fun {rv st} hK => ?_, fun {op as} hc => ?_⟩
            · unfold keepKey
              dsimp only
              cases hF : e.fact with
              | outside => cases out <;> exact trivial
              | _ => rw [hF] at h5; exact h5
            · unfold keepKey at hK
              dsimp only at hK
              change Computes vt m' (tysOf es) ρ e.ty rv st v
              cases hk : e.key with
              | none => rw [hk] at hK; injection hK
              | some q =>
                exact match q, hk with
                | (rv', true), hk => by
                  rw [hk] at hK
                  injection hK with hK
                  injection hK with h7 h8
                  subst h7
                  subst h8
                  exact fun τ' ρ' m2 hτ hρ _ => h6 hk τ' ρ' m2 hτ hρ (.inr rfl)
                | (rv', false), hk => by
                  rw [hk] at hK
                  cases hl : load e with
                  | false => rw [hl] at hK; injection hK
                  | true =>
                    rw [hl] at hK
                    injection hK with hK
                    injection hK with h7 h8
                    subst h7
                    subst h8
                    exact hL he hl hk (h6 hk)
            · unfold keepKey at hc
              dsimp only at hc
              cases hp : pureCall es e with
              | false => rw [hp] at hc; injection hc
              | true => rw [hp] at hc; exact pureCall_ok h hp hc (h7 hc)
  · exact match hGet hn with
    | ⟨e, he, hE⟩ => by
      subst hE
      unfold keepKey at hF
      dsimp only at hF
      cases hO' : out with
      | false => rw [hO'] at hF; cases hf : e.fact <;> rw [hf] at hF <;> cases hF
      | true =>
        have hf : e.fact = .outside := by
          rw [hO'] at hF
          cases hf : e.fact with
          | outside => rfl
          | _ => rw [hf] at hF; injection hF
        exact hO hO' (h.outside he hf hv)

theorem forget_ok (h : TableOk vt m es ρ) : TableOk vt m' (forget es) ρ :=
  keep_ok h (out := false) (load := fun _ => false) (fun hc => by injection hc)
    (fun _ hc => by injection hc)

/-- The slots of the table after an effect. -/
@[expose] def withSlot (ρ : List LocalSlot) : Option LocalSlot → List LocalSlot
  | some s => ρ ++ [s]
  | none => ρ

end

end Anneal.EquivV2
