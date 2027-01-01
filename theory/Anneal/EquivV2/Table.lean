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
public import Anneal.EquivV2.Beq
public import Anneal.EquivV2.Reads
public import Anneal.EquivV2.Value

public section

/-!
# The table of values that two bodies share (`Anneal.EquivV2.Table`)

While two bodies are compared, every value that either of them computes gets an
entry in one table. An entry remembers how its value was computed, so a body
that repeats the computation finds the same entry. A local is then dead, empty,
or an entry of the table, and two locals with the same entry are equal.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- What is known about a value: nothing, that it is a boolean, that the bits of
an integer are or are not some numbers, or that a pointer is `Outside`. -/
inductive Fact where
  | none
  | bool (b : Bool)
  | is (c : Nat)
  | isNot (cs : List Nat)
  | outside

/-- The allocation that a pointer points into. -/
@[expose] def homeOf : Val → Option AllocId
  | .ptr p | .slicePtr p _ => p.allocId
  | _ => none

/-- The bits of an integer, cut to its width. -/
@[expose] noncomputable def bitsOf (sv : ScalarVal) : Nat :=
  (truncateBits sv.width sv.bits).toNat

/-- `f` is true of `v`. What `.outside` says depends on the other entries, so it
is part of `TableOk`. -/
@[expose] def Fact.Holds (f : Fact) (v : Val) : Prop :=
  match f with
  | .none | .outside => True
  | .bool b => v = .bool b
  | .is c => ∃ sv, v = .scalar sv ∧ bitsOf sv = c
  | .isNot cs => ∃ sv, v = .scalar sv ∧ ∀ c, isIn c cs = true → bitsOf sv ≠ c

/-- An entry of the table: the type of its value, whether it is the address of a
local that was moved into memory, a right-hand side that computes it, whether
that computation reads no memory, what is known about the value, and a core
operation that returns it. -/
structure Entry where
  ty : MirTy
  mem : Bool
  key : Option (Rvalue × Bool)
  fact : Fact
  call : Option (CoreCallOp × List Operand)

/-- The types of the entries. -/
@[expose] def tysOf (es : List Entry) : List MirTy := es.map Entry.ty

/-- `ys` has the elements of `xs` at the same positions. -/
@[expose] def Grows {α : Type} (xs ys : List α) : Prop :=
  ∀ {n : Nat} {x : α}, Trusted.MirSemantics.getElem? xs n = some x →
    Trusted.MirSemantics.getElem? ys n = some x

theorem Grows.refl {α : Type} (xs : List α) : Grows xs xs := fun h => h

theorem Grows.trans {α : Type} {xs ys zs : List α} (h : Grows xs ys)
    (h' : Grows ys zs) : Grows xs zs := fun hx => h' (h hx)

/-- `rv` computes `v` from the entries, and still does when the table grows. If
`st` holds, then it also does with another memory. -/
@[expose] def Computes (vt : List VTableDesc) (m : MemoryState)
    (τ : List MirTy) (ρ : List LocalSlot) (d : MirTy) (rv : Rvalue)
    (st : Bool) (v : Val) : Prop :=
  ∀ (τ' : List MirTy) (ρ' : List LocalSlot) (m' : MemoryState),
    Grows τ τ' → Grows ρ ρ' → (m' = m ∨ st = true) →
      evalRvalueV2 τ' ρ' m' d rv vt = .ok (v, ρ', m')

/-- The core operation `op` returns `v` for the arguments that `as` reads from
the entries, and it leaves memory unchanged. -/
@[expose] def Calls (vt : List VTableDesc) (m : MemoryState) (τ : List MirTy)
    (ρ : List LocalSlot) (d : MirTy) (op : CoreCallOp) (as : List Operand)
    (v : Val) : Prop :=
  ∃ vs, coreRun vt m op vs d = .ok v m ∧
    ∀ (τ' : List MirTy) (ρ' : List LocalSlot), Grows τ τ' → Grows ρ ρ' →
      evalArgOperandsV2 τ' ρ' m as = .ok (vs, ρ', m)

/-- `s` is the slot that entry `e` stands for. -/
@[expose] def Entry.Ok (vt : List VTableDesc) (m : MemoryState)
    (τ : List MirTy) (ρ : List LocalSlot) (e : Entry) (s : LocalSlot) : Prop :=
  match e.mem with
  | true => ∃ p, s = .indirect p
  | false => ∃ v, s = .immediate (some v) ∧ checkValV2 v e.ty = true ∧
      e.fact.Holds v ∧
      (∀ {rv : Rvalue} {st : Bool}, e.key = some (rv, st) →
        Computes vt m τ ρ e.ty rv st v) ∧
      ∀ {op : CoreCallOp} {as : List Operand}, e.call = some (op, as) →
        Calls vt m τ ρ e.ty op as v

/-- `v` does not point into a local that is in `ρ`, or into memory that will be
allocated later. -/
@[expose] def Outside (m : MemoryState) (ρ : List LocalSlot) (v : Val) : Prop :=
  ∀ {a : AllocId}, homeOf v = some a → a < m.nextAllocId ∧
    ∀ {k : Nat} {p : MemPlace},
      Trusted.MirSemantics.getElem? ρ k = some (.indirect p) → p.allocId ≠ a

/-- `ρ` has the slots of all entries. -/
structure TableOk (vt : List VTableDesc) (m : MemoryState) (es : List Entry)
    (ρ : List LocalSlot) : Prop where
  len : ρ.length = es.length
  slot : ∀ {n : Nat} {e : Entry}, Trusted.MirSemantics.getElem? es n = some e →
    ∃ s, Trusted.MirSemantics.getElem? ρ n = some s ∧
      e.Ok vt m (tysOf es) ρ s
  outside : ∀ {n : Nat} {e : Entry} {v : Val},
    Trusted.MirSemantics.getElem? es n = some e → e.fact = .outside →
      Trusted.MirSemantics.getElem? ρ n = some (.immediate (some v)) →
        Outside m ρ v

/-- The first entry from position `n` on that passes a test. -/
@[expose] def firstEntry (p : Entry → Bool) : List Entry → Nat → Option Nat
  | [], _ => none
  | e :: es, n =>
    match p e with
    | true => some n
    | false => firstEntry p es (n + 1)

theorem firstEntry_ok {p : Entry → Bool} : ∀ {es : List Entry} {n r : Nat},
    firstEntry p es n = some r → ∃ i e, r = n + i ∧
      Trusted.MirSemantics.getElem? es i = some e ∧ p e = true
  | [], _, _, h => by injection h
  | e :: es, n, r, h => by
    unfold firstEntry at h
    cases hP : p e with
    | true => rw [hP] at h; injection h with h; exact ⟨0, e, h.symm, rfl, hP⟩
    | false =>
      rw [hP] at h
      exact match firstEntry_ok h with
      | ⟨i, e', h1, h2⟩ =>
        ⟨i + 1, e', h1.trans (Nat.add_right_comm n 1 i), h2⟩

/-- What is known about the slot of a local: nothing, that it is not in memory,
that it is also live, that it is dead, that it is empty, which entry it is, or
that it has what is left of the tuple in the `Option` of an entry after some
components were moved out. -/
inductive Loc where
  | any
  | plain
  | live
  | dead
  | uninit
  | at (n : Nat)
  | part (n : Nat)

/-- The slot of local `k` is where `l` says. -/
@[expose] def Loc.Ok (tys : List MirTy) (ls : List LocalSlot) (τ : List MirTy)
    (ρ : List LocalSlot) (k : LocalId) : Loc → Prop
  | .any => True
  | .plain => ∀ p, Trusted.MirSemantics.getElem? ls k ≠ some (.indirect p)
  | .live => ∃ o, Trusted.MirSemantics.getElem? ls k = some (.immediate o)
  | .dead => Trusted.MirSemantics.getElem? ls k = some .dead
  | .uninit => Trusted.MirSemantics.getElem? ls k = some (.immediate none)
  | .at n => ∃ t s, Trusted.MirSemantics.getElem? tys k = some t ∧
      Trusted.MirSemantics.getElem? τ n = some t ∧
      Trusted.MirSemantics.getElem? ls k = some s ∧
      Trusted.MirSemantics.getElem? ρ n = some s
  | .part n => ∃ t vs fs, Trusted.MirSemantics.getElem? tys k = some t ∧
      Trusted.MirSemantics.getElem? τ n = some t ∧
      Trusted.MirSemantics.getElem? ls k = some (.partialTuple fs) ∧
      Trusted.MirSemantics.getElem? ρ n =
        some (.immediate (some (.optionVal (some (.tuple vs))))) ∧
      ∀ {i : Nat} {v : Val}, Trusted.MirSemantics.getElem? fs i =
        some (some v) → Trusted.MirSemantics.getElem? vs i = some v

/-- Types whose locals hold nothing before they are assigned. A local of a type
without data always holds the only value of that type. -/
@[expose] def startsEmpty : MirTy → Bool
  | .unit | .enum _ => false
  | _ => true

theorem startsEmpty_ok {t : MirTy} (h : startsEmpty t = true) :
    liveUninitSlot t = .immediate none := by
  cases t <;> first | rfl | injection h

/-- Types whose locals hold nothing after a move, and whose values can also be
copied. The model lets a local of a few other types be moved only. -/
@[expose] noncomputable def isMovable (t : MirTy) : Bool :=
  startsEmpty t && isSupportedV2LocalTy t

theorem isMovable_ok {t : MirTy} (h : isMovable t = true) :
    liveUninitSlot t = .immediate none ∧ isSupportedV2LocalTy t = true :=
  ⟨startsEmpty_ok (bool_and_left h), bool_and_right h⟩

/-- `Trusted.MirSemantics.getElem?`, defined with recursors, which the kernel
evaluates in fewer steps than structural recursion. -/
@[expose] noncomputable def nth {α : Type} (xs : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none)
    (fun x _ next k => Nat.rec (motive := fun _ => Option α) (some x)
      (fun k _ => next k) k) xs

theorem nth_eq {α : Type} : ∀ (xs : List α) (k : Nat),
    nth xs k = Trusted.MirSemantics.getElem? xs k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => nth_eq xs k

/-- The entry of local `k`. -/
@[expose] noncomputable def entryOf (es : List Entry) (σ : List Loc)
    (k : LocalId) : Option (Nat × Entry) :=
  match nth σ k with
  | some (.at n) =>
    match nth es n with
    | some e => some (n, e)
    | none => none
  | _ => none

/-- Read the locals of a frame in the table. -/
@[expose] noncomputable def renOf (es : List Entry) (σ : List Loc) : Ren where
  name k := match entryOf es σ k with | some (n, _) => some n | none => none
  tyOf k := match entryOf es σ k with | some (_, e) => some e.ty | none => none
  imm k := match entryOf es σ k with | some (_, e) => !e.mem | none => false
  mayMove k :=
    match entryOf es σ k with
    | some (_, e) => !e.mem && isMovable e.ty
    | none => false
  mem k := match entryOf es σ k with | some (_, e) => e.mem | none => false

/-- `σ` describes all locals of a frame. -/
structure Tracks (tys : List MirTy) (ls : List LocalSlot) (σ : List Loc)
    (τ : List MirTy) (ρ : List LocalSlot) : Prop where
  len : σ.length = ls.length
  loc : ∀ {k : LocalId} {l : Loc}, Trusted.MirSemantics.getElem? σ k = some l →
    l.Ok tys ls τ ρ k

section
variable {vt : List VTableDesc} {m m' : MemoryState} {es es' : List Entry}
  {ρ ρ' : List LocalSlot} {tys τ τ' : List MirTy} {ls ls' : List LocalSlot}
  {σ : List Loc}

theorem Computes.grow {d : MirTy} {rv : Rvalue} {st : Bool} {v : Val}
    (h : Computes vt m τ ρ d rv st v) (hT : Grows τ τ') (hR : Grows ρ ρ') :
    Computes vt m τ' ρ' d rv st v :=
  fun τ' ρ' m' h1 h2 hm => h τ' ρ' m' (hT.trans h1) (hR.trans h2) hm

theorem Calls.grow {d : MirTy} {op : CoreCallOp} {as : List Operand} {v : Val}
    (h : Calls vt m τ ρ d op as v) (hT : Grows τ τ') (hR : Grows ρ ρ') :
    Calls vt m τ' ρ' d op as v :=
  match h with
  | ⟨vs, h1, h2⟩ =>
    ⟨vs, h1, fun τ' ρ' h3 h4 => h2 τ' ρ' (hT.trans h3) (hR.trans h4)⟩

theorem Entry.Ok.grow {e : Entry} {s : LocalSlot} (h : e.Ok vt m τ ρ s)
    (hT : Grows τ τ') (hR : Grows ρ ρ') : e.Ok vt m τ' ρ' s := by
  unfold Entry.Ok at h
  unfold Entry.Ok
  cases hM : e.mem with
  | true => rw [hM] at h; exact h
  | false =>
    rw [hM] at h
    exact match h with
    | ⟨v, h1, h2, h3, h4, h5⟩ =>
      ⟨v, h1, h2, h3, fun hk => (h4 hk).grow hT hR,
        fun hk => (h5 hk).grow hT hR⟩

theorem Loc.Ok.grow {k : LocalId} {l : Loc} (h : l.Ok tys ls τ ρ k)
    (hT : Grows τ τ') (hR : Grows ρ ρ') : l.Ok tys ls τ' ρ' k := by
  cases l with
  | «at» n =>
    exact match h with
    | ⟨t, s, h1, h2, h3, h4⟩ => ⟨t, s, h1, hT h2, h3, hR h4⟩
  | part n =>
    exact match h with
    | ⟨t, vs, fs, h1, h2, h3, h4, h5⟩ =>
      ⟨t, vs, fs, h1, hT h2, h3, hR h4, h5⟩
  | _ => exact h

theorem Tracks.grow (h : Tracks tys ls σ τ ρ) (hT : Grows τ τ')
    (hR : Grows ρ ρ') : Tracks tys ls σ τ' ρ' :=
  ⟨h.len, fun hk => (h.loc hk).grow hT hR⟩

theorem getElem?_append {α : Type} (x : α) : ∀ (xs : List α),
    Grows xs (xs ++ [x]) ∧
      Trusted.MirSemantics.getElem? (xs ++ [x]) xs.length = some x ∧
      ∀ {n : Nat} {y : α},
        Trusted.MirSemantics.getElem? (xs ++ [x]) n = some y →
          Trusted.MirSemantics.getElem? xs n = some y ∨
            n = xs.length ∧ y = x
  | [] => ⟨fun h => (by injection h), rfl, fun {n y} h => by
      cases n with
      | zero => injection h with h; exact .inr ⟨rfl, h.symm⟩
      | succ n => injection h⟩
  | a :: as => by
    have ih := getElem?_append x as
    refine ⟨fun {n y} h => ?_, ih.2.1, fun {n y} h => ?_⟩
    · cases n with
      | zero => exact h
      | succ n => exact ih.1 (n := n) h
    · cases n with
      | zero => exact .inl h
      | succ n =>
        exact match ih.2.2 (n := n) h with
        | .inl h => .inl h
        | .inr ⟨h1, h2⟩ => .inr ⟨congrArg Nat.succ h1, h2⟩

theorem tysOf_append (e : Entry) : ∀ es : List Entry,
    tysOf (es ++ [e]) = tysOf es ++ [e.ty]
  | [] => rfl
  | a :: as => congrArg (List.cons a.ty) (tysOf_append e as)

theorem tysOf_get {n : Nat} {e : Entry}
    (h : Trusted.MirSemantics.getElem? es n = some e) :
    Trusted.MirSemantics.getElem? (tysOf es) n = some e.ty := by
  unfold tysOf
  rw [AutoV2.getElem?_map, h]
  rfl

theorem tysOf_inv {n : Nat} {t : MirTy}
    (h : Trusted.MirSemantics.getElem? (tysOf es) n = some t) :
    ∃ e, Trusted.MirSemantics.getElem? es n = some e ∧ e.ty = t := by
  unfold tysOf at h
  rw [AutoV2.getElem?_map] at h
  cases he : Trusted.MirSemantics.getElem? es n with
  | none => rw [he] at h; injection h
  | some e =>
    rw [he] at h
    injection h with h
    exact ⟨e, rfl, h⟩

theorem length_append_one {α : Type} (x : α) : ∀ xs : List α,
    (xs ++ [x]).length = xs.length + 1
  | [] => rfl
  | _ :: as => congrArg Nat.succ (length_append_one x as)

theorem length_map {α β : Type} (f : α → β) : ∀ xs : List α,
    (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (length_map f xs)

/-- Add an entry. -/
theorem TableOk.push (h : TableOk vt m es ρ) {e : Entry} {s : LocalSlot}
    (he : e.Ok vt m (tysOf es) ρ s) (hF : e.fact ≠ .outside)
    (hs : ∀ p, s = .indirect p → ∀ {n : Nat} {e' : Entry} {v : Val},
      Trusted.MirSemantics.getElem? es n = some e' → e'.fact = .outside →
        Trusted.MirSemantics.getElem? ρ n = some (.immediate (some v)) →
          homeOf v ≠ some p.allocId) :
    TableOk vt m (es ++ [e]) (ρ ++ [s]) := by
  have hE := getElem?_append e es
  have hR := getElem?_append s ρ
  have hT : Grows (tysOf es) (tysOf (es ++ [e])) := by
    rw [tysOf_append]
    exact (getElem?_append e.ty (tysOf es)).1
  refine ⟨?_, fun {n e'} hn => ?_, fun {n e' v} hn hO hv => ?_⟩
  · rw [length_append_one, length_append_one, h.len]
  · exact match hE.2.2 hn with
    | .inl hn => by
      exact match h.slot hn with
      | ⟨s', h1, h2⟩ => ⟨s', hR.1 h1, h2.grow hT hR.1⟩
    | .inr ⟨h1, h2⟩ => by
      subst h1
      subst h2
      refine ⟨s, ?_, he.grow hT hR.1⟩
      rw [← h.len]
      exact hR.2.1
  · exact match hE.2.2 hn with
    | .inr ⟨_, h2⟩ => by subst h2; exact absurd hO hF
    | .inl hn => by
      exact match h.slot hn with
      | ⟨s', h1, _⟩ => by
        rw [hR.1 h1] at hv
        injection hv with hv
        subst hv
        refine fun ha => ?_
        have hOld := h.outside hn hO h1 ha
        refine ⟨hOld.1, fun {k p} hk hc => ?_⟩
        exact match hR.2.2 hk with
        | .inl hk => hOld.2 hk hc
        | .inr ⟨_, h2⟩ => by
          subst hc
          exact hs p h2.symm hn hO h1 ha

/-- Add an entry that is not in memory. -/
theorem TableOk.pushValue (h : TableOk vt m es ρ) {e : Entry} {v : Val}
    (he : e.Ok vt m (tysOf es) ρ (.immediate (some v)))
    (hF : e.fact ≠ .outside) :
    TableOk vt m (es ++ [e]) (ρ ++ [.immediate (some v)]) :=
  h.push he hF fun _ hc => by injection hc

/-- An entry that is not in memory has a value. -/
theorem TableOk.value (h : TableOk vt m es ρ) {n : Nat} {e : Entry}
    (he : Trusted.MirSemantics.getElem? es n = some e) (hM : e.mem = false) :
    ∃ v, Trusted.MirSemantics.getElem? ρ n = some (.immediate (some v)) ∧
      ∀ {rv : Rvalue} {st : Bool}, e.key = some (rv, st) →
        Computes vt m (tysOf es) ρ e.ty rv st v := by
  exact match h.slot he with
  | ⟨s, h1, h2⟩ => by
    unfold Entry.Ok at h2
    rw [hM] at h2
    exact match h2 with
    | ⟨v, h3, _, _, h4, _⟩ => ⟨v, h3 ▸ h1, h4⟩

theorem entryOf_inv {k : LocalId} {n : Nat} {e : Entry}
    (h : entryOf es σ k = some (n, e)) :
    Trusted.MirSemantics.getElem? σ k = some (.at n) ∧
      Trusted.MirSemantics.getElem? es n = some e := by
  unfold entryOf at h
  rw [nth_eq] at h
  cases hk : Trusted.MirSemantics.getElem? σ k with
  | none => rw [hk] at h; injection h
  | some l =>
    rw [hk] at h
    cases l with
    | «at» n' =>
      dsimp only at h
      rw [nth_eq] at h
      cases he : Trusted.MirSemantics.getElem? es n' with
      | none => rw [he] at h; injection h
      | some e' =>
        rw [he] at h
        injection h with h
        injection h with h1 h2
        subst h1
        subst h2
        exact ⟨rfl, he⟩
    | _ => injection h

/-- What the table says about a local is true of its slot. -/
theorem Tracks.entry (h : Tracks tys ls σ (tysOf es) ρ)
    (hT : TableOk vt m es ρ) {k : LocalId} {n : Nat} {e : Entry}
    (hk : entryOf es σ k = some (n, e)) :
    ∃ s, Trusted.MirSemantics.getElem? tys k = some e.ty ∧
      Trusted.MirSemantics.getElem? ls k = some s ∧
      Trusted.MirSemantics.getElem? ρ n = some s ∧
      e.Ok vt m (tysOf es) ρ s := by
  have hi := entryOf_inv hk
  exact match h.loc hi.1, hT.slot hi.2 with
  | ⟨t, s, h1, h2, h3, h4⟩, ⟨s', h5, h6⟩ => by
    rw [tysOf_get hi.2] at h2
    injection h2 with h2
    subst h2
    rw [h4] at h5
    injection h5 with h5
    subst h5
    exact ⟨s, h1, h3, h4, h6⟩

theorem Tracks.sees (h : Tracks tys ls σ (tysOf es) ρ)
    (hT : TableOk vt m es ρ) (hτ : Grows (tysOf es) τ') (hρ : Grows ρ ρ') :
    Sees (renOf es σ) tys ls τ' ρ' where
  ty {k n t} hn ht := by
    unfold renOf at hn
    dsimp only at hn
    cases hk : entryOf es σ k with
    | none => rw [hk] at hn; injection hn
    | some q =>
      exact match q, hk with
      | (n', e), hk => by
        rw [hk] at hn
        injection hn with hn
        subst hn
        exact match h.entry hT hk with
        | ⟨s, h1, _, _, _⟩ => by
          rw [h1] at ht
          injection ht with ht
          subst ht
          exact hτ (tysOf_get (entryOf_inv hk).2)
  slot {k n s} hn hs := by
    unfold renOf at hn
    dsimp only at hn
    cases hk : entryOf es σ k with
    | none => rw [hk] at hn; injection hn
    | some q =>
      exact match q, hk with
      | (n', e), hk => by
        rw [hk] at hn
        injection hn with hn
        subst hn
        exact match h.entry hT hk with
        | ⟨s', _, h2, h3, _⟩ => by
          rw [h2] at hs
          injection hs with hs
          subst hs
          exact hρ h3
  tyOf {k t} ht := by
    unfold renOf at ht
    dsimp only at ht
    cases hk : entryOf es σ k with
    | none => rw [hk] at ht; injection ht
    | some q =>
      exact match q, hk with
      | (n', e), hk => by
        rw [hk] at ht
        injection ht with ht
        subst ht
        exact match h.entry hT hk with
        | ⟨_, h1, _, _, _⟩ => h1
  imm {k} hi := by
    unfold renOf at hi
    dsimp only at hi
    cases hk : entryOf es σ k with
    | none => rw [hk] at hi; injection hi
    | some q =>
      exact match q, hk with
      | (n', e), hk => by
        rw [hk] at hi
        have hM := bool_not_true_eq_false hi
        exact match h.entry hT hk with
        | ⟨s, _, h2, _, h4⟩ => by
          unfold Entry.Ok at h4
          rw [hM] at h4
          exact match h4 with
          | ⟨v, hv, _⟩ => by subst hv; exact not_mem h2
  move {k} hi := by
    unfold renOf at hi
    unfold renOf
    dsimp only at hi
    dsimp only
    cases hk : entryOf es σ k with
    | none => rw [hk] at hi; injection hi
    | some q =>
      exact match q, hk with
      | (n', e), hk => by
        rw [hk] at hi
        exact match h.entry hT hk with
        | ⟨_, h1, _, _, _⟩ =>
          ⟨bool_and_left hi, e.ty, h1, isMovable_ok (bool_and_right hi)⟩
  mem {k} hi := by
    unfold renOf at hi
    dsimp only at hi
    cases hk : entryOf es σ k with
    | none => rw [hk] at hi; injection hi
    | some q =>
      exact match q, hk with
      | (n', e), hk => by
        rw [hk] at hi
        exact match h.entry hT hk with
        | ⟨s, _, h2, _, h4⟩ => by
          unfold Entry.Ok at h4
          rw [show e.mem = true from hi] at h4
          exact match h4 with
          | ⟨p, hp⟩ => by subst hp; exact ⟨p, h2⟩

/-- Put `x` at position `k`. -/
@[expose] noncomputable def putAt {α : Type} (k : Nat) (x : α) (xs : List α) :
    List α :=
  List.rec (motive := fun _ => Nat → List α) (fun _ => [])
    (fun y ys next k => Nat.rec (motive := fun _ => List α) (x :: ys)
      (fun k _ => y :: next k) k) xs k

theorem putAt_length {α : Type} (x : α) : ∀ (k : Nat) (xs : List α),
    (putAt k x xs).length = xs.length
  | 0, [] | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | k + 1, _ :: xs => congrArg Nat.succ (putAt_length x k xs)

theorem putAt_get {α : Type} {x y : α} : ∀ {k n : Nat} {xs : List α},
    Trusted.MirSemantics.getElem? (putAt k x xs) n = some y →
      (n = k ∧ y = x) ∨
        (n ≠ k ∧ Trusted.MirSemantics.getElem? xs n = some y)
  | 0, _, [], h | _ + 1, _, [], h => by injection h
  | 0, 0, _ :: _, h => by injection h with h; exact .inl ⟨rfl, h.symm⟩
  | 0, n + 1, _ :: _, h => .inr ⟨fun hc => (by injection hc), h⟩
  | k + 1, 0, _ :: _, h => .inr ⟨fun hc => (by injection hc), h⟩
  | k + 1, n + 1, _ :: xs, h => by
    exact match putAt_get (k := k) (n := n) (xs := xs) h with
    | .inl ⟨h1, h2⟩ => .inl ⟨congrArg Nat.succ h1, h2⟩
    | .inr ⟨h1, h2⟩ => .inr ⟨fun hc => h1 (Nat.succ.inj hc), h2⟩

theorem Loc.Ok.other {j : LocalId} {l : Loc} (h : l.Ok tys ls τ ρ j)
    (hj : Trusted.MirSemantics.getElem? ls' j =
      Trusted.MirSemantics.getElem? ls j) : l.Ok tys ls' τ ρ j := by
  cases l with
  | any => exact trivial
  | plain => exact fun p hp => h p (hj.symm.trans hp)
  | live => exact match h with | ⟨o, ho⟩ => ⟨o, hj.trans ho⟩
  | dead => exact hj.trans h
  | uninit => exact hj.trans h
  | «at» n =>
    exact match h with
    | ⟨t, s, h1, h2, h3, h4⟩ => ⟨t, s, h1, h2, hj.trans h3, h4⟩
  | part n =>
    exact match h with
    | ⟨t, vs, fs, h1, h2, h3, h4, h5⟩ =>
      ⟨t, vs, fs, h1, h2, hj.trans h3, h4, h5⟩

/-- Change the slot of a local. -/
theorem Tracks.put (h : Tracks tys ls σ τ ρ) {k : LocalId} {s : LocalSlot}
    {l : Loc} (hSet : Trusted.MirSemantics.setElem? ls k s = some ls')
    (hl : l.Ok tys ls' τ ρ k) : Tracks tys ls' (putAt k l σ) τ ρ := by
  have hs := AutoV2.setElem?_some hSet
  refine ⟨(putAt_length l k σ).trans (h.len.trans hs.2.2.symm),
    fun {j l'} hj => ?_⟩
  exact match putAt_get hj with
  | .inl ⟨h1, h2⟩ => by subst h1; subst h2; exact hl
  | .inr ⟨h1, h2⟩ => (h.loc h2).other (hs.2.1 j h1)

/-- The locals `js` hold nothing any more. -/
@[expose] noncomputable def takeOut (js : List LocalId) (σ : List Loc) :
    List Loc :=
  match js with
  | [] => σ
  | j :: js => putAt j .uninit (takeOut js σ)

theorem takeOut_length : ∀ (js : List LocalId) (σ : List Loc),
    (takeOut js σ).length = σ.length
  | [], _ => rfl
  | j :: js, σ => (putAt_length _ j _).trans (takeOut_length js σ)

theorem takeOut_get {k : LocalId} {l : Loc} : ∀ {js : List LocalId},
    Trusted.MirSemantics.getElem? (takeOut js σ) k = some l →
      (isIn k js = true ∧ l = .uninit) ∨
        (isIn k js = false ∧ Trusted.MirSemantics.getElem? σ k = some l)
  | [], h => .inr ⟨rfl, h⟩
  | j :: js, h => by
    rw [isIn_cons]
    exact match putAt_get h with
    | .inl ⟨h1, h2⟩ => by
      subst h1
      rw [nat_beq_refl]
      exact .inl ⟨rfl, h2⟩
    | .inr ⟨h1, h2⟩ => by
      have hb : Nat.beq k j = false := by
        cases hb : Nat.beq k j with
        | true => exact absurd (nat_eq_of_beq hb) h1
        | false => rfl
      rw [hb]
      exact takeOut_get h2

/-- Values were moved out of locals. -/
theorem Tracks.moved (h : Tracks tys ls σ τ ρ) {js : List LocalId}
    (hM : Moved js ls ls') : Tracks tys ls' (takeOut js σ) τ ρ := by
  refine ⟨(takeOut_length js σ).trans (h.len.trans hM.len.symm),
    fun {k l} hk => ?_⟩
  exact match takeOut_get hk with
  | .inl ⟨h1, h2⟩ => by subst h2; exact hM.out h1
  | .inr ⟨h1, h2⟩ => (h.loc h2).other (hM.same h1)

end

end Anneal.EquivV2
