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
public import Anneal.AutoV2.Operand
public import Anneal.EquivV2.Alloc
public import Anneal.EquivV2.Flat
public import Anneal.EquivV2.Keys
public import Anneal.EquivV2.Loads
public import Anneal.EquivV2.Operand
public import Anneal.EquivV2.Direct.Rel

public section

/-!
# Operands without references to locals (`Anneal.EquivV2.Direct.Operand`)

`genOp` reads a local where the original reads through a reference to it. Both
operands have the same value (`op_sim`), if both can be read.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- The place that a reference to a local or to a constant stands for. -/
@[expose] noncomputable def genPlace (cs : List Cls) (pl : Place) : Place :=
  match pl.projection with
  | [] => pl
  | p :: ps =>
    match p with
    | .deref =>
      match nth cs pl.localId with
      | some (.ref k) => ⟨k, ps⟩
      | some .val | some (.con _) => ⟨pl.localId, ps⟩
      | some .same | some .own | none => pl
    | _ => pl

/-- An operand of the other body. -/
@[expose] noncomputable def genOp (cs : List Cls) : Operand → Operand
  | .copy pl => .copy (genPlace cs pl)
  | .move pl => .move pl
  | .constant c => .constant c

/-- Projections into a value: fields, or the payload of `Some`. -/
@[expose] def inValue : List ProjectionElem → Bool
  | .field _ _ :: ps => noIndex ps
  | [.downcast 1, .field 0 _] => true
  | _ => false

/-- What can be read through a reference to a local of type `t`: the local, or
one of its fields. -/
@[expose] noncomputable def okLent (t : MirTy) (ps : List ProjectionElem) :
    Bool :=
  match ps with
  | [] => true
  | [.field i f] =>
    match t with
    | .struct_ l fs =>
      match projectMemoryLayoutV2 (.struct_ l fs) [.field i f] with
      | .ok _ => true
      | .error _ => false
    | _ => false
  | _ => false

/-- Whether an operand and `genOp` of it have the same value. -/
@[expose] noncomputable def okOp (cs : List Cls) (tys : List MirTy) :
    Operand → Bool
  | .constant c => constOk c
  | .move pl =>
    match pl.projection, nth cs pl.localId, nth tys pl.localId with
    | [], some .same, some t => startsEmpty t
    | _, _, _ => false
  | .copy pl =>
    match nth cs pl.localId, nth tys pl.localId with
    | some .same, some t =>
      match pl.projection with
      | [] => true
      | .deref :: ps =>
        match pointee t with
        | some pt => readsPointee pt ps
        | none => false
      | p :: ps => inValue (p :: ps)
    | some .own, some _ => pl.projection.isEmpty
    | some (.ref _), some t | some .val, some t =>
      match pl.projection, pointee t with
      | .deref :: ps, some pt => okLent pt ps
      | _, _ => false
    | some (.con u), some t =>
      match pl.projection, pointee t with
      | [.deref], some pt => MirTy.beq pt u
      | _, _ => false
    | _, _ => false

/-- The classes fit the types of the locals. -/
structure ClsOk (cs : List Cls) (tys : List MirTy) : Prop where
  own : ∀ {k : LocalId} {t : MirTy},
    Trusted.MirSemantics.getElem? cs k = some .own →
    Trusted.MirSemantics.getElem? tys k = some t →
      isCellTy t = true ∧ ∀ lay, layoutOfTyV2 t = some lay → 0 < lay.size
  ref : ∀ {r k : LocalId},
    Trusted.MirSemantics.getElem? cs r = some (.ref k) → ∃ mu t,
      Trusted.MirSemantics.getElem? tys r = some (.ref mu t) ∧
      Trusted.MirSemantics.getElem? tys k = some t ∧
      Trusted.MirSemantics.getElem? cs k = some .own
  val : ∀ {r : LocalId} {mu : Mutability} {t : MirTy},
    Trusted.MirSemantics.getElem? cs r = some .val →
    Trusted.MirSemantics.getElem? tys r = some (.ref mu t) →
      isCellTy t = true
  con : ∀ {r : LocalId} {u : MirTy},
    Trusted.MirSemantics.getElem? cs r = some (.con u) → isCellTy u = true ∧
      ∃ mu t, Trusted.MirSemantics.getElem? tys r = some (.ref mu t)

/-- Whether `a` is the memory of one of the locals. -/
@[expose] def InMem (ls : List LocalSlot) (a : AllocId) : Prop :=
  ∃ k p, Trusted.MirSemantics.getElem? ls k = some (.indirect p) ∧
    p.allocId = a

/-- Two frames of which only the first one takes references to its locals. The
memory of the callers of the first one is in `Rest`. -/
structure Rel (Rest : AllocId → Prop) (cs : List Cls) (tys tys' : List MirTy)
    (ls ls' : List LocalSlot) (m m' : MemoryState) : Prop where
  slots : Slots Rest m m' cs tys tys' ls ls'
  mems : Mems (fun a => InMem ls a ∨ Rest a) m m'
  known : ∀ {a : AllocId}, Rest a → m'.nextAllocId ≤ a ∧ look m a ≠ none

/-- Memory that only the first side has stays, unless the frame `ls` has it. -/
@[expose] def Stays (ls : List LocalSlot) (m m' m₁ : MemoryState) : Prop :=
  ∀ {a : AllocId} {al : Allocation}, look m a = some al →
    m'.nextAllocId ≤ a → ¬ InMem ls a → look m₁ a = some al

section
variable {Rest : AllocId → Prop} {m m' m₁ m₁' : MemoryState} {cs : List Cls}
  {tys tys' : List MirTy} {ls ls' ls₁ ls₁' : List LocalSlot} {k n : LocalId}
  {t t' : MirTy} {o o' : Option Val} {ps : List ProjectionElem} {v : Val}

/-- Memory of a frame after the slot of a local changed that is not in
memory. -/
theorem InMem.other {a : AllocId} {s : LocalSlot} (h : InMem ls a)
    (hl : SetAt ls k s ls₁)
    (hk : ∀ p, Trusted.MirSemantics.getElem? ls k ≠ some (.indirect p)) :
    InMem ls₁ a :=
  match h with
  | ⟨j, p, h1, h2⟩ =>
    ⟨j, p, (hl.other fun hE => hk p (hE ▸ h1)).trans h1, h2⟩

/-- Reading without a move changes nothing. -/
theorem read_keeps (hN : noIndex ps = true)
    (h : readPlaceV2 tys ls m false ⟨k, ps⟩ = .ok (t, o, ls₁, m₁)) :
    ls₁ = ls ∧ m₁ = m := by
  have hS : Sees (.self (fun _ => none) (fun _ => false) (fun _ => false))
      tys ls tys ls :=
    Sees.self (fun h => by injection h) (fun h => by injection h)
      (fun h => by injection h)
  have hP : rnPlace (.self (fun _ => none) (fun _ => false) (fun _ => false))
      ⟨k, ps⟩ = some ⟨k, ps⟩ := by
    unfold rnPlace
    dsimp only
    rw [rnProjs_noIndex _ hN]
    rfl
  have hR := readPlace_rn hS hP h
  rw [h] at hR
  injection hR with hR
  injection hR with _ hR
  injection hR with _ hR
  injection hR with h1 h2
  exact ⟨h1, h2⟩

/-- Reading a part of a value does not look at memory. -/
theorem read_value {sl : LocalSlot}
    (hs : Trusted.MirSemantics.getElem? ls k = some sl)
    (hI : ∀ p, sl ≠ .indirect p) (hV : inValue ps = true)
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs' : Trusted.MirSemantics.getElem? ls' n = some sl)
    (ht' : Trusted.MirSemantics.getElem? tys' n = some t) :
    readPlaceV2 tys' ls' m' false ⟨n, ps⟩ =
      relist ls' m' (readPlaceV2 tys ls m false ⟨k, ps⟩) := by
  have hProj : ∀ {v : Val} {qs : List ProjectionElem},
      (match projectValFieldV2 t v qs with
        | .error k =>
          match readUnionPartV2 t v qs k with
          | .error k' => Except.error k'
          | .ok (fty, o) => .ok (fty, o, ls', m')
        | .ok (fty, fv) => .ok (fty, some fv, ls', m')) =
      relist ls' m' (match projectValFieldV2 t v qs with
        | .error k =>
          match readUnionPartV2 t v qs k with
          | .error k' => .error k'
          | .ok (fty, o) => .ok (fty, o, ls, m)
        | .ok (fty, fv) => .ok (fty, some fv, ls, m)) := by
    intro v qs
    induction projectValFieldV2 t v qs with
    | error k =>
      dsimp only
      induction readUnionPartV2 t v qs k with
      | error _ => rfl
      | ok q => exact match q with | (_, _) => rfl
    | ok q => exact match q with | (_, _) => rfl
  exact match ps, hV with
  | .field i f :: ps, hV => by
    have hN : noIndex (.field i f :: ps) = true := hV
    unfold readPlaceV2
    rw [hs, ht, hs', ht']
    dsimp only
    induction sl with
    | dead => rfl
    | indirect p => exact absurd rfl (hI p)
    | movedEnumDiscr v =>
      dsimp only
      rw [resolve_noIndex tys ls m hN, resolve_noIndex tys' ls' m' hN]
      rfl
    | immediate o =>
      dsimp only
      rw [resolve_noIndex tys ls m hN, resolve_noIndex tys' ls' m' hN]
      induction o with
      | none => rfl
      | some v => exact hProj
    | partialTuple fs =>
      dsimp only
      rw [resolve_noIndex tys ls m hN, resolve_noIndex tys' ls' m' hN]
      dsimp only
      induction !ps.isEmpty with
      | true => rfl
      | false =>
        cases t with
        | tuple ts =>
          change (match Trusted.MirSemantics.getElem? ts i,
              Trusted.MirSemantics.getElem? fs i with
            | some elemTy, some (some elemVal) =>
              if !MirTy.beq elemTy f then Except.error FaultKind.unsupported
              else .ok (elemTy, some elemVal, ls', m')
            | some _, some none => .error .undefined
            | _, _ => .error .unsupported) =
            relist ls' m' (match Trusted.MirSemantics.getElem? ts i,
              Trusted.MirSemantics.getElem? fs i with
            | some elemTy, some (some elemVal) =>
              if !MirTy.beq elemTy f then Except.error FaultKind.unsupported
              else .ok (elemTy, some elemVal, ls, m)
            | some _, some none => .error .undefined
            | _, _ => .error .unsupported)
          induction Trusted.MirSemantics.getElem? ts i with
          | none => rfl
          | some e =>
            induction Trusted.MirSemantics.getElem? fs i with
            | none => rfl
            | some u =>
              induction u with
              | none => rfl
              | some u => dsimp only; induction !MirTy.beq e f <;> rfl
        | _ => rfl
  | [.downcast 1, .field 0 f], _ => by
    have hN : noIndex [.downcast 1, .field 0 f] = true := rfl
    have hItem : optionTupleFieldV2 1 [.field 0 f] = none := by
      cases f <;> rfl
    unfold readPlaceV2
    rw [hs, ht, hs', ht']
    dsimp only
    rw [hItem]
    induction sl with
    | dead => rfl
    | indirect p => exact absurd rfl (hI p)
    | movedEnumDiscr v =>
      dsimp only
      rw [resolve_noIndex tys ls m hN, resolve_noIndex tys' ls' m' hN]
      rfl
    | partialTuple fs =>
      dsimp only
      rw [resolve_noIndex tys ls m hN, resolve_noIndex tys' ls' m' hN]
      rfl
    | immediate o =>
      dsimp only
      rw [resolve_noIndex tys ls m hN, resolve_noIndex tys' ls' m' hN]
      induction o with
      | none => rfl
      | some v => exact hProj

/-- A reference that is read through is a pointer. -/
theorem deref_slot {mu : Mutability} {sl : LocalSlot}
    (ht : Trusted.MirSemantics.getElem? tys k = some (.ref mu t))
    (hs : Trusted.MirSemantics.getElem? ls k = some sl)
    (hI : ∀ p, sl ≠ .indirect p) (hU : isUnsizedTy t = false)
    (hN : noIndex ps = true)
    {q : MirTy × Option Val × List LocalSlot × MemoryState}
    (h : readPlaceV2 tys ls m false ⟨k, .deref :: ps⟩ = .ok q) :
    ∃ p, sl = .immediate (some (.ptr p)) := by
  cases ps with
  | nil =>
    unfold readPlaceV2 at h
    rw [ht, hs] at h
    induction sl with
    | dead => injection h
    | indirect p => exact absurd rfl (hI p)
    | immediate o =>
      induction o with
      | some w =>
        cases w with
        | ptr p => exact ⟨p, rfl⟩
        | _ =>
          dsimp only at h
          rw [hU] at h
          induction hL : layoutOfTyV2 t with
          | none => rw [hL] at h; injection h
          | some lay => rw [hL] at h; injection h
      | none =>
        dsimp only at h
        rw [hU] at h
        induction hL : layoutOfTyV2 t with
        | none => rw [hL] at h; injection h
        | some lay => rw [hL] at h; injection h
    | _ =>
      dsimp only at h
      rw [hU] at h
      induction hL : layoutOfTyV2 t with
      | none => rw [hL] at h; injection h
      | some lay => rw [hL] at h; injection h
  | cons p qs =>
    have h : readDerefProjectedV2 ls m true t sl (p :: qs) = .ok q := by
      unfold readPlaceV2 at h
      rw [ht, hs] at h
      induction sl with
      | dead => injection h
      | indirect p => exact absurd rfl (hI p)
      | _ =>
        dsimp only at h
        rw [resolve_noIndex tys ls m hN] at h
        exact h
    unfold readDerefProjectedV2 at h
    rw [hU] at h
    induction hL : layoutOfTyV2 t with
    | none => rw [hL] at h; injection h
    | some lay =>
      rw [hL] at h
      induction sl with
      | indirect p => exact absurd rfl (hI p)
      | immediate o =>
        induction o with
        | none => injection h
        | some w =>
          cases w with
          | ptr p => exact ⟨p, rfl⟩
          | _ => injection h
      | _ => injection h

/-- What is read through a reference exists. -/
theorem deref_lives {mu : Mutability} {p : PtrVal}
    (ht : Trusted.MirSemantics.getElem? tys k = some (.ref mu t))
    (hs : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (.ptr p))))
    (hK : readsPointee t ps = true)
    {q : MirTy × Option Val × List LocalSlot × MemoryState}
    (h : readPlaceV2 tys ls m false ⟨k, .deref :: ps⟩ = .ok q)
    {a : AllocId} (ha : p.allocId = some a) : ∃ al, look m a = some al := by
  induction hF : look m a with
  | some al => exact ⟨al, rfl⟩
  | none =>
    unfold readsPointee at hK
    have hN := bool_and_left (bool_and_left hK)
    have hU := bool_not_true_eq_false (bool_and_right (bool_and_left hK))
    have hK := bool_and_right hK
    have hF : findAllocation a m.allocations = none := hF
    cases ps with
    | nil =>
      have hL : loadIndirectV2 m t ⟨a, p.offsetBytes.toNat⟩ =
          match layoutOfTyV2 t with
          | none => .error .unsupported
          | some lay =>
            .error (spanFaultV2 none p.offsetBytes.toNat lay.size) := by
        unfold loadIndirectV2 readBytes
        induction layoutOfTyV2 t with
        | none => rfl
        | some lay => dsimp only; rw [hF]
      unfold readPlaceV2 at h
      rw [ht, hs] at h
      dsimp only at h
      rw [hU, ha] at h
      dsimp only at h
      rw [hL] at h
      induction hY : layoutOfTyV2 t with
      | none => rw [hY] at h; injection h
      | some lay => rw [hY] at h; injection h
    | cons e es =>
      have h : readDerefProjectedV2 ls m true t (.immediate (some (.ptr p)))
          (e :: es) = .ok q := by
        unfold readPlaceV2 at h
        rw [ht, hs] at h
        dsimp only at h
        rw [resolve_noIndex tys ls m hN] at h
        exact h
      unfold readDerefProjectedV2 at h
      rw [hU] at h
      induction hP : projectMemoryLayoutV2 t (e :: es) with
      | error k => rw [hP] at hK; injection hK
      | ok r =>
        rw [hP] at h
        induction hY : layoutOfTyV2 t with
        | none => rw [hY] at h; injection h
        | some lay =>
          rw [hY] at h
          dsimp only at h
          induction hZ : layoutOfTyV2 r.1 with
          | none => rw [hZ] at h; injection h
          | some fl =>
            rw [hZ, ha] at h
            dsimp only at h
            rw [hF] at h
            injection h

/-- A frame in which one local is the same as in another frame. -/
theorem sees_one {sl : LocalSlot}
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some sl)
    (ht' : Trusted.MirSemantics.getElem? tys' n = some t)
    (hs' : Trusted.MirSemantics.getElem? ls' n = some sl) :
    Sees ⟨fun j => match Nat.beq j k with | true => some n | false => none,
      fun _ => none, fun _ => false, fun _ => false, fun _ => false⟩
      tys ls tys' ls' where
  ty {j i u} hn hu := by
    dsimp only at hn
    induction hb : Nat.beq j k with
    | false => rw [hb] at hn; injection hn
    | true =>
      rw [hb] at hn
      injection hn with hn
      subst hn
      rw [nat_eq_of_beq hb, ht] at hu
      exact ht'.trans hu
  slot {j i u} hn hu := by
    dsimp only at hn
    induction hb : Nat.beq j k with
    | false => rw [hb] at hn; injection hn
    | true =>
      rw [hb] at hn
      injection hn with hn
      subst hn
      rw [nat_eq_of_beq hb, hs] at hu
      exact hs'.trans hu
  tyOf h := by injection h
  imm h := by injection h
  move h := by injection h
  mem h := by injection h

/-- Reading a local that is the same in another frame. -/
theorem read_same {sl : LocalSlot}
    (ht : Trusted.MirSemantics.getElem? tys k = some t)
    (hs : Trusted.MirSemantics.getElem? ls k = some sl)
    (ht' : Trusted.MirSemantics.getElem? tys' n = some t)
    (hs' : Trusted.MirSemantics.getElem? ls' n = some sl)
    (hN : noIndex ps = true)
    {q : MirTy × Option Val × List LocalSlot × MemoryState}
    (h : readPlaceV2 tys ls m false ⟨k, ps⟩ = .ok q) :
    readPlaceV2 tys' ls' m false ⟨n, ps⟩ =
      relist ls' m (readPlaceV2 tys ls m false ⟨k, ps⟩) := by
  refine readPlace_rn (sees_one ht hs ht' hs') ?_ h
  unfold rnPlace
  dsimp only
  rw [nat_beq_refl, rnProjs_noIndex _ hN]

theorem okLent_inv (h : okLent t ps = true) : ps = [] ∨ ∃ i f l fs q,
    ps = [.field i f] ∧ t = .struct_ l fs ∧
      projectMemoryLayoutV2 (.struct_ l fs) [.field i f] = .ok q := by
  exact match ps, h with
  | [], _ => .inl rfl
  | [.field i f], h => by
    cases t with
    | struct_ l fs =>
      unfold okLent at h
      dsimp only at h
      induction hP : projectMemoryLayoutV2 (.struct_ l fs) [.field i f] with
      | error k => rw [hP] at h; injection h
      | ok q => exact .inr ⟨i, f, l, fs, q, rfl, rfl, hP⟩
    | _ => injection h
  | [.deref], h => nomatch h
  | [.constantIndex _ _ _], h => nomatch h
  | [.subslice _ _ _], h => nomatch h
  | [.downcast _], h => nomatch h
  | [.index _], h => nomatch h
  | [.unsupported], h => nomatch h
  | .field _ _ :: _ :: _, h => nomatch h
  | .deref :: _ :: _, h => nomatch h
  | .constantIndex _ _ _ :: _ :: _, h => nomatch h
  | .subslice _ _ _ :: _ :: _, h => nomatch h
  | .downcast _ :: _ :: _, h => nomatch h
  | .index _ :: _ :: _, h => nomatch h
  | .unsupported :: _ :: _, h => nomatch h

theorem okLent_noIndex (h : okLent t ps = true) : noIndex ps = true := by
  exact match okLent_inv h with
  | .inl h => by subst h; rfl
  | .inr ⟨_, _, _, _, _, h, _⟩ => by subst h; rfl

/-- What a reference to the memory of a local reads. -/
theorem deref_read {a : AllocId} {mu : Mutability} (hc : isCellTy t = true)
    (ht : Trusted.MirSemantics.getElem? tys k = some (.ref mu t))
    (hs : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (refTo a)))) :
    readPlaceV2 tys ls m false ⟨k, [.deref]⟩ =
      match layoutOfTyV2 t with
      | none => .error .unsupported
      | some _ =>
        match loadIndirectV2 m t ⟨a, 0⟩ with
        | .error k => .error k
        | .ok o => .ok (t, o, ls, m) := by
  have hU := isUnsized_of_cell hc
  unfold readPlaceV2
  rw [ht, hs]
  dsimp only
  change (if isUnsizedTy t then _ else _) = _
  rw [hU]
  induction layoutOfTyV2 t with
  | none => rfl
  | some lay =>
    dsimp only [refTo]
    change (match loadIndirectV2 m t ⟨a, 0⟩ with
      | .error k => _
      | .ok o => _) = _
    induction loadIndirectV2 m t ⟨a, 0⟩ with
    | error k => rfl
    | ok o =>
      cases t with
      | ref mu' pt => injection hc
      | _ => induction o <;> rfl

theorem derefField_read {a : AllocId} {mu : Mutability}
    (ht : Trusted.MirSemantics.getElem? tys k = some (.ref mu t))
    (hs : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (refTo a)))) {i : Nat} {f : MirTy} :
    readPlaceV2 tys ls m false ⟨k, [.deref, .field i f]⟩ =
      readDerefProjectedV2 ls m true t (.immediate (some (refTo a)))
        [.field i f] := by
  unfold readPlaceV2
  rw [ht, hs]
  rfl

/-- Reading through a reference to a local gives the same as reading the
local. -/
theorem lent_read {a : AllocId} {mu : Mutability} (hc : isCellTy t = true)
    (ht : Trusted.MirSemantics.getElem? tys k = some (.ref mu t))
    (hs : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (refTo a)))) (hH : Holds m a t (some v))
    (ht' : Trusted.MirSemantics.getElem? tys' n = some t)
    (hs' : Trusted.MirSemantics.getElem? ls' n = some (.immediate (some v)))
    (hL : okLent t ps = true) {t₁ t₂ : MirTy}
    (h : readPlaceV2 tys ls m false ⟨k, .deref :: ps⟩ = .ok (t₁, o, ls₁, m₁))
    (h' : readPlaceV2 tys' ls' m' false ⟨n, ps⟩ =
      .ok (t₂, o', ls₁', m₁')) : t₂ = t₁ ∧ o' = o := by
  exact match okLent_inv hL with
  | .inl hE => by
    subst hE
    rw [deref_read hc ht hs, hH.load] at h
    rw [readPlace_imm m' false hs', ht'] at h'
    have h' := (ok_check h').2
    injection h' with h'
    injection h' with h1 h'
    injection h' with h2 _
    induction hLay : layoutOfTyV2 t with
    | none => rw [hLay] at h; injection h
    | some lay =>
      rw [hLay] at h
      injection h with h
      injection h with h3 h
      injection h with h4 _
      exact ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  | .inr ⟨i, f, l, fs, q, hE, hT, hP⟩ => by
    subst hE
    subst hT
    rw [derefField_read ht hs] at h
    exact match hH.field hP h with
    | ⟨_, _, u, h1, h2⟩ => by
      subst h1
      have hG := projectVal_one (.inl ⟨i, f, rfl⟩) h2
      unfold readPlaceV2 at h'
      rw [ht', hs'] at h'
      dsimp only at h'
      rw [resolve_noIndex tys' ls' m' (ps := [.field i f]) rfl] at h'
      dsimp only at h'
      rw [hG] at h'
      injection h' with h'
      injection h' with h3 h'
      injection h' with h4 _
      exact ⟨h3.symm, h4.symm⟩

/-- A local without a value, and its fields, have no value to read. -/
theorem none_read {a : AllocId} {mu : Mutability} (hc : isCellTy t = true)
    (ht : Trusted.MirSemantics.getElem? tys k = some (.ref mu t))
    (hs : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (refTo a))))
    (ht' : Trusted.MirSemantics.getElem? tys' n = some t)
    (hs' : Trusted.MirSemantics.getElem? ls' n = some (.immediate none))
    (hL : okLent t ps = true) {t₁ t₂ : MirTy}
    (h : readPlaceV2 tys ls m false ⟨k, .deref :: ps⟩ = .ok (t₁, o, ls₁, m₁))
    (h' : readPlaceV2 tys' ls' m' false ⟨n, ps⟩ =
      .ok (t₂, o', ls₁', m₁')) :
    t₂ = t₁ ∧ ∀ v, o' = some v → o = some v := by
  exact match okLent_inv hL with
  | .inl hE => by
    subst hE
    rw [deref_read hc ht hs] at h
    rw [readPlace_imm m' false hs', ht'] at h'
    have h' := (ok_check h').2
    injection h' with h'
    injection h' with h1 h'
    injection h' with h2 _
    induction hLay : layoutOfTyV2 t with
    | none => rw [hLay] at h; injection h
    | some lay =>
      rw [hLay] at h
      dsimp only at h
      induction hR : loadIndirectV2 m t ⟨a, 0⟩ with
      | error e => rw [hR] at h; injection h
      | ok u =>
        rw [hR] at h
        injection h with h
        injection h with h3 _
        exact ⟨h1.symm.trans h3, fun v hv => by
          rw [← h2] at hv
          injection hv⟩
  | .inr ⟨i, f, l, fs, q, hE, hT, hP⟩ => by
    subst hE
    subst hT
    unfold readPlaceV2 at h'
    rw [ht', hs'] at h'
    dsimp only at h'
    rw [resolve_noIndex tys' ls' m' (ps := [.field i f]) rfl] at h'
    injection h'

/-- Nothing can be read through a reference to memory that was freed. -/
theorem freed_read {a : AllocId} {mu : Mutability} (hc : isCellTy t = true)
    (hSz : ∀ lay, layoutOfTyV2 t = some lay → 0 < lay.size)
    (ht : Trusted.MirSemantics.getElem? tys k = some (.ref mu t))
    (hs : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (refTo a)))) (hF : Freed m a)
    (hL : okLent t ps = true) {q : MirTy × Option Val × List LocalSlot ×
      MemoryState} :
    readPlaceV2 tys ls m false ⟨k, .deref :: ps⟩ ≠ .ok q := by
  intro h
  exact match hF with
  | ⟨al, h1, h2⟩ => by
    exact match okLent_inv hL with
    | .inl hE => by
      subst hE
      rw [deref_read hc ht hs] at h
      induction hLay : layoutOfTyV2 t with
      | none => rw [hLay] at h; injection h
      | some lay =>
        rw [hLay] at h
        have hP := hSz lay hLay
        have hE : loadIndirectV2 m t ⟨a, 0⟩ = .error .undefined := by
          unfold loadIndirectV2
          rw [hLay]
          dsimp only
          unfold readBytes
          rw [show findAllocation a m.allocations = some al from h1]
          dsimp only
          induction h0 : Nat.beq lay.size 0 with
          | true =>
            rw [nat_eq_of_beq h0] at hP
            exact absurd hP (Nat.lt_irrefl _)
          | false => rw [h2]; rfl
        rw [hE] at h
        injection h
    | .inr ⟨i, f, l, fs, q, hE, hT, hP⟩ => by
      subst hE
      subst hT
      rw [derefField_read ht hs] at h
      unfold readDerefProjectedV2 at h
      rw [show isUnsizedTy (.struct_ l fs) = false from rfl, hP] at h
      induction hLay : layoutOfTyV2 (.struct_ l fs) with
      | none => rw [hLay] at h; injection h
      | some lay =>
        rw [hLay] at h
        dsimp only [refTo] at h
        induction hLf : layoutOfTyV2 q.1 with
        | none => rw [hLf] at h; injection h
        | some fl =>
          rw [hLf, show findAllocation a m.allocations = some al from h1]
            at h
          dsimp only at h
          rw [h2] at h
          have h := (ok_check (ok_check h).2).1
          induction hA : isAligned al (0 : UInt64).toNat lay.alignLog2 with
          | true => rw [hA] at h; injection h
          | false => rw [hA] at h; injection h

/-- What `okOp` says about a place that a reference to a constant leads to. -/
theorem conRead_inv {u : MirTy} (h : (match ps, pointee t with
      | [.deref], some pt => MirTy.beq pt u
      | _, _ => false) = true) : ps = [.deref] ∧ ∃ mu, t = .ref mu u := by
  exact match ps, h with
  | [], h => nomatch h
  | [.deref], h => by
    induction hp : pointee t with
    | none => rw [hp] at h; injection h
    | some pt =>
      rw [hp] at h
      have hE := AutoV2.mirTy_beq_sound _ _ h
      subst hE
      exact ⟨rfl, pointee_inv hp⟩
  | .deref :: _ :: _, h => nomatch h
  | .field _ _ :: _, h => nomatch h
  | .constantIndex _ _ _ :: _, h => nomatch h
  | .subslice _ _ _ :: _, h => nomatch h
  | .downcast _ :: _, h => nomatch h
  | .index _ :: _, h => nomatch h
  | .unsupported :: _, h => nomatch h

theorem load_const {a : AllocId} {al : Allocation} {n : Nat} {u : Option Val}
    (ha : look m a = some al) (hV : ValueAt al n t v)
    (h : loadIndirectV2 m t ⟨a, n⟩ = .ok u) : u = some v := by
  exact match hV with
  | ⟨lay, h1, h2⟩ => by
    unfold loadIndirectV2 at h
    rw [h1] at h
    dsimp only at h
    induction hB : readBytes m ⟨a, n⟩ lay.size lay.alignLog2 with
    | error k => rw [hB] at h; injection h
    | ok bs =>
      rw [hB, readBytes_inv ha hB] at h
      dsimp only at h
      rw [h2] at h
      injection h with h
      exact h.symm

/-- Reading through a reference to a constant gives the constant. -/
theorem const_read {mu : Mutability} {w : Val} (hc : isCellTy t = true)
    (ht : Trusted.MirSemantics.getElem? tys k = some (.ref mu t))
    (hs : Trusted.MirSemantics.getElem? ls k = some (.immediate (some w)))
    (hH : ConstRef m m' t w v) {t₁ : MirTy}
    (h : readPlaceV2 tys ls m false ⟨k, [.deref]⟩ = .ok (t₁, o, ls₁, m₁)) :
    t₁ = t ∧ o = some v := by
  have hU := isUnsized_of_cell hc
  exact match deref_slot ht hs (fun _ hE => by injection hE) hU rfl h, hH with
  | ⟨q, hq⟩, ⟨a, al, p, h1, h2, _, h4, _, h6⟩ => by
    injection hq with hq
    injection hq with hq
    subst hq
    have hP : p = q := by
      exact match h1 with
      | .inl h1 => by injection h1 with h1; exact h1.symm
      | .inr ⟨_, _, _, h1⟩ => by injection h1
    subst hP
    unfold readPlaceV2 at h
    rw [ht, hs] at h
    dsimp only at h
    rw [hU, h2] at h
    induction hL : layoutOfTyV2 t with
    | none => rw [hL] at h; injection h
    | some lay =>
      rw [hL] at h
      dsimp only at h
      induction hR : loadIndirectV2 m t ⟨a, p.offsetBytes.toNat⟩ with
      | error e => rw [hR] at h; injection h
      | ok u =>
        rw [hR, load_const h4 h6 hR] at h
        have h : (.ok (t, some v, ls, m) : Except FaultKind (MirTy ×
            Option Val × List LocalSlot × MemoryState)) =
              .ok (t₁, o, ls₁, m₁) := by
          cases t with
          | ref mu' pt => injection hc
          | _ => exact h
        injection h with h
        injection h with e1 h
        injection h with e2 _
        exact ⟨e1.symm, e2.symm⟩

/-- One local and the memory change. The memory of the callers stays. -/
theorem Rel.update (h : Rel Rest cs tys tys' ls ls' m m') {c : Cls}
    {s₁ s₁' : LocalSlot} (hc : Trusted.MirSemantics.getElem? cs k = some c)
    (hl : SetAt ls k s₁ ls₁) (hl' : SetAt ls' k s₁' ls₁')
    (hM : Mems (fun a => InMem ls₁ a ∨ Rest a) m₁ m₁')
    (hN : m₁'.nextAllocId = m'.nextAllocId)
    (hLook : ∀ {a : AllocId} {al : Allocation}, look m a = some al →
      m'.nextAllocId ≤ a →
      (∀ p, Trusted.MirSemantics.getElem? ls k = some (.indirect p) →
        a ≠ p.allocId) → look m₁ a = some al)
    (hOld : ∀ {p : MemPlace},
      Trusted.MirSemantics.getElem? ls k = some (.indirect p) →
        s₁ = .indirect p ∨ Freed m₁ p.allocId)
    (hNew : ∀ {t t' : MirTy}, Trusted.MirSemantics.getElem? tys k = some t →
      Trusted.MirSemantics.getElem? tys' k = some t' →
        SlotRel Rest m₁ m₁' ls₁ c t t' s₁ s₁')
    (hInj : ∀ {p : MemPlace}, s₁ = .indirect p →
      Trusted.MirSemantics.getElem? ls k = some (.indirect p) ∨
        (∀ {j : LocalId} {q : MemPlace},
          Trusted.MirSemantics.getElem? ls j = some (.indirect q) →
            q.allocId ≠ p.allocId) ∧ ¬ Rest p.allocId)
    (hImm : ∀ p, s₁' ≠ .indirect p) :
    Rel Rest cs tys tys' ls₁ ls₁' m₁ m₁' ∧ Stays ls m m' m₁ := by
  have hKeep : ∀ {a : AllocId}, Rest a → look m₁ a = look m a := by
    intro a ha
    induction hA : look m a with
    | none => exact absurd hA (h.known ha).2
    | some al =>
      exact hLook hA (h.known ha).1
        (fun p hp hE => h.slots.apart hp (hE ▸ ha))
  exact ⟨⟨h.slots.update hc hl hl' hN hLook hOld hNew hInj hImm, hM,
    fun ha => ⟨hN ▸ (h.known ha).1, by rw [hKeep ha]; exact (h.known ha).2⟩⟩,
    fun hA hLo hI => hLook hA hLo fun p hp hE => hI ⟨_, p, hp, hE.symm⟩⟩

/-- Both sides give a local of the class `same` the same slot. -/
theorem Rel.set_same (h : Rel Rest cs tys tys' ls ls' m m')
    (hc : Trusted.MirSemantics.getElem? cs k = some .same) {s₁ : LocalSlot}
    (hs : ∀ p, s₁ ≠ .indirect p) (hl : SetAt ls k s₁ ls₁)
    (hl' : SetAt ls' k s₁ ls₁') : Rel Rest cs tys tys' ls₁ ls₁' m m' := by
  have hNot : ∀ {p : MemPlace},
      Trusted.MirSemantics.getElem? ls k ≠ some (.indirect p) := by
    intro p hp
    have hE := getElem_inj hc (h.slots.own_of hp)
    injection hE
  refine (h.update hc hl hl' (h.mems.mono fun _ _ _ ha => ?_) rfl
    (fun ha _ _ => ha) (fun hp => absurd hp hNot) (fun ht ht' => ?_)
    (fun hp => absurd hp (hs _)) hs).1
  · exact match ha with
    | .inr ha => .inr ha
    | .inl ⟨j, p, h1, h2⟩ => by
      refine .inl ⟨j, p, (hl.other fun hE => ?_).trans h1, h2⟩
      subst hE
      exact hNot h1
  · exact match h.slots.slot hc with
    | ⟨t, t', s, s', h1, h2, _, _, h5⟩ => by
      have hE := getElem_inj h1 ht
      subst hE
      have hE := getElem_inj h2 ht'
      subst hE
      exact ⟨h5.1, rfl⟩

theorem inValue_noIndex (h : inValue ps = true) : noIndex ps = true := by
  exact match ps, h with
  | .field _ _ :: _, h => h
  | [.downcast 1, .field 0 _], _ => rfl

/-- Both sides read through the same reference. -/
theorem deref_same {Own : AllocId → Prop} (hM : Mems Own m m')
    {mu : Mutability} {s : LocalSlot}
    (h1 : Trusted.MirSemantics.getElem? tys k = some (.ref mu t))
    (h2 : Trusted.MirSemantics.getElem? tys' k = some (.ref mu t))
    (h3 : Trusted.MirSemantics.getElem? ls k = some s)
    (h4 : Trusted.MirSemantics.getElem? ls' k = some s)
    (hI : ∀ p, s ≠ .indirect p) (hK : readsPointee t ps = true)
    {t₁ t₂ : MirTy}
    (h : readPlaceV2 tys ls m false ⟨k, .deref :: ps⟩ = .ok (t₁, o, ls₁, m₁))
    (h' : readPlaceV2 tys' ls' m' false ⟨k, .deref :: ps⟩ =
      .ok (t₂, o', ls₁', m₁')) : t₂ = t₁ ∧ o' = o := by
  have hN : noIndex (.deref :: ps) = true := bool_and_left (bool_and_left hK)
  have hU := bool_not_true_eq_false (bool_and_right (bool_and_left hK))
  exact match deref_slot (ps := ps) h1 h3 hI hU hN h with
  | ⟨p, hp⟩ => by
    subst hp
    have hL : ∀ {a}, homeOf (.ptr p) = some a → look m a = look m' a := by
      intro a ha
      exact match deref_lives h2 h4 hK h' ha with
      | ⟨al, hal⟩ => (hM.look_old hal).trans hal.symm
    have hE := readPlace_local h2 h4 hK hL
    rw [read_same h1 h3 h2 h4 hN h, h, h'] at hE
    injection hE with hE
    injection hE with e1 hE
    injection hE with e2 _
    exact ⟨e1.symm, e2.symm⟩

/-- An operand and `genOp` of it have the same type. If `genOp` of it has a
value, then the operand has the same value. -/
theorem op_sim (hC : ClsOk cs tys) (hR : Rel Rest cs tys tys' ls ls' m m')
    {op : Operand} (hO : okOp cs tys op = true)
    (h : evalOperandToSlotV2 tys ls m op = .ok (t, o, ls₁, m₁))
    (h' : evalOperandToSlotV2 tys' ls' m' (genOp cs op) =
      .ok (t', o', ls₁', m₁')) :
    t' = t ∧ (∀ v, o' = some v → o = some v) ∧ m₁ = m ∧ m₁' = m' ∧
      Rel Rest cs tys tys' ls₁ ls₁' m m' := by
  induction op with
  | constant c =>
    have hE := const_relist tys tys' ls ls' m m' hO
    have hE' := const_relist tys tys ls ls m m hO
    rw [h] at hE hE'
    rw [show evalOperandToSlotV2 tys' ls' m' (.constant c) = _ from h'] at hE
    injection hE with hE
    injection hE with h1 hE
    injection hE with h2 hE
    injection hE with h3 h4
    injection hE' with hE'
    injection hE' with _ hE'
    injection hE' with _ hE'
    injection hE' with h5 h6
    subst h3
    subst h5
    exact ⟨h1, fun _ hv => h2.symm.trans hv, h6, h4, hR⟩
  | move pl =>
    exact match pl, hO, h, h' with
    | ⟨_, _ :: _⟩, hO, _, _ => by injection hO
    | ⟨k, []⟩, hO, h, h' => by
      unfold okOp at hO
      dsimp only at hO
      rw [nth_eq, nth_eq] at hO
      induction hc : Trusted.MirSemantics.getElem? cs k with
      | none => rw [hc] at hO; injection hO
      | some c =>
        rw [hc] at hO
        induction c with
        | same =>
          exact match hR.slots.slot hc with
          | ⟨t, t', s, s', h1, h2, h3, h4, h5, h6⟩ => by
            subst h5
            subst h6
            rw [h1] at hO
            have hU := startsEmpty_ok hO
            have hN : ∀ p, Trusted.MirSemantics.getElem? ls k ≠
                some (.indirect p) := fun p hp =>
              hR.slots.noMem k p (h4.trans (h3.symm.trans hp))
            have h : readPlaceV2 tys ls m true ⟨k, []⟩ = _ := h
            have h' : readPlaceV2 tys' ls' m' true ⟨k, []⟩ = _ := h'
            exact match read_open hN h with
            | ⟨u, hu⟩ => by
              have hE := getElem_inj h3 hu
              subst hE
              rw [readPlace_imm m true h3, h1] at h
              rw [readPlace_imm m' true h4, h2] at h'
              dsimp only at h h'
              rw [hU] at h h'
              have h := (ok_check h).2
              have h' := (ok_check h').2
              induction hS : Trusted.MirSemantics.setElem? ls k
                  (.immediate none) with
              | none => rw [hS] at h; injection h
              | some l1 =>
                induction hS' : Trusted.MirSemantics.setElem? ls' k
                    (.immediate none) with
                | none => rw [hS'] at h'; injection h'
                | some l1' =>
                  rw [hS] at h
                  rw [hS'] at h'
                  injection h with h
                  injection h with e1 h
                  injection h with e2 h
                  injection h with e3 e4
                  injection h' with h'
                  injection h' with f1 h'
                  injection h' with f2 h'
                  injection h' with f3 f4
                  subst e3
                  subst f3
                  exact ⟨f1.symm.trans e1,
                    fun _ hv => (e2.symm.trans f2).trans hv, e4.symm, f4.symm,
                    hR.set_same hc (fun _ hc => by injection hc) (setAt_of hS)
                      (setAt_of hS')⟩
        | _ => injection hO
  | copy pl =>
    exact match pl, hO, h, h' with
    | ⟨k, ps⟩, hO, h, h' => by
      have h : readPlaceV2 tys ls m false ⟨k, ps⟩ = _ := h
      have h' : readPlaceV2 tys' ls' m' false (genPlace cs ⟨k, ps⟩) = _ := h'
      have hWeak : t' = t ∧ o' = o →
          t' = t ∧ ∀ v, o' = some v → o = some v :=
        fun hE => ⟨hE.1, fun _ hv => hE.2.symm.trans hv⟩
      -- Both sides read a value from the slot.
      have hImm : ∀ {t₀ : MirTy} {s : LocalSlot}, ps = [] →
          genPlace cs ⟨k, ps⟩ = ⟨k, ps⟩ → (∀ p, s ≠ .indirect p) →
          Trusted.MirSemantics.getElem? tys k = some t₀ →
          Trusted.MirSemantics.getElem? tys' k = some t₀ →
          Trusted.MirSemantics.getElem? ls k = some s →
          Trusted.MirSemantics.getElem? ls' k = some s →
          t' = t ∧ ∀ v, o' = some v → o = some v := by
        intro t₀ s hE hG hI h1 h2 h3 h4
        rw [hG] at h'
        subst hE
        exact match read_open (fun p hp => hI p (getElem_inj h3 hp)) h with
        | ⟨u, hu⟩ => by
          have hE := getElem_inj h3 hu
          subst hE
          rw [readPlace_imm m false h3, h1] at h
          rw [readPlace_imm m' false h4, h2] at h'
          have h := (ok_check h).2
          have h' := (ok_check h').2
          injection h with h
          injection h with e1 h
          injection h with e2 _
          injection h' with h'
          injection h' with f1 h'
          injection h' with f2 _
          exact hWeak ⟨f1.symm.trans e1, f2.symm.trans e2⟩
      have hKeep : noIndex ps = true →
          noIndex (genPlace cs ⟨k, ps⟩).projection = true →
          (t' = t ∧ ∀ v, o' = some v → o = some v) →
          t' = t ∧ (∀ v, o' = some v → o = some v) ∧ m₁ = m ∧ m₁' = m' ∧
            Rel Rest cs tys tys' ls₁ ls₁' m m' := by
        intro hN hN' hE
        have h1 := read_keeps hN h
        have h2 := read_keeps hN' h'
        exact ⟨hE.1, hE.2, h1.2, h2.2, by rw [h1.1, h2.1]; exact hR⟩
      unfold okOp at hO
      dsimp only at hO
      rw [nth_eq, nth_eq] at hO
      induction hc : Trusted.MirSemantics.getElem? cs k with
      | none => rw [hc] at hO; injection hO
      | some c =>
        rw [hc] at hO
        exact match hR.slots.slot hc with
        | ⟨t₀, t₀', s, s', h1, h2, h3, h4, hS⟩ => by
          rw [h1] at hO
          induction c with
          | same =>
            have hG : genPlace cs ⟨k, ps⟩ = ⟨k, ps⟩ := by
              unfold genPlace
              dsimp only
              rw [nth_eq, hc]
              cases ps with
              | nil => rfl
              | cons p ps => induction p <;> rfl
            have h5 := hS.1
            subst h5
            have h6 := hS.2
            subst h6
            have hI : ∀ p, s' ≠ .indirect p := by
              intro p hp
              subst hp
              exact hR.slots.noMem k p h4
            dsimp only at hO
            cases ps with
            | nil =>
              exact hKeep rfl (by rw [hG]; rfl)
                (hImm rfl hG hI h1 h2 h3 h4)
            | cons p ps =>
              -- A part of a value, which is not in memory.
              have hPart : inValue (p :: ps) = true →
                  t' = t ∧ ∀ v, o' = some v → o = some v := by
                intro hV
                rw [hG] at h'
                rw [read_value h3 hI hV h1 h4 h2 (m := m), h] at h'
                injection h' with h'
                injection h' with e1 h'
                injection h' with e2 _
                exact hWeak ⟨e1.symm, e2.symm⟩
              have hPartN : inValue (p :: ps) = true →
                  noIndex (p :: ps) = true := inValue_noIndex
              induction p with
              | deref =>
                induction hp : pointee t₀' with
                | none => rw [hp] at hO; injection hO
                | some pt =>
                  rw [hp] at hO
                  have hN : noIndex (.deref :: ps) = true :=
                    bool_and_left (bool_and_left hO)
                  refine hKeep hN (by rw [hG]; exact hN) ?_
                  rw [hG] at h'
                  exact match pointee_inv hp with
                  | ⟨mu, hE⟩ => by
                    subst hE
                    exact hWeak (deref_same hR.mems h1 h2 h3 h4 hI hO h h')
              | _ =>
                exact hKeep (hPartN hO) (by rw [hG]; exact hPartN hO)
                  (hPart hO)
          | own =>
            cases ps with
            | cons p ps => injection hO
            | nil =>
              have hG : genPlace cs ⟨k, []⟩ = ⟨k, []⟩ := rfl
              refine hKeep rfl rfl ?_
              have h5 := hS.1
              subst h5
              exact match hS.2 with
              | .inl ⟨h6, hI, _⟩ => by
                subst h6
                exact hImm rfl hG hI h1 h2 h3 h4
              | .inr ⟨a, w, h6, _, h7, _, hH⟩ => by
                subst h6
                subst h7
                rw [hG, readPlace_imm m' false h4, h2] at h'
                have h' := (ok_check h').2
                injection h' with h'
                injection h' with f1 h'
                injection h' with f2 _
                unfold readPlaceV2 at h
                rw [h1, h3] at h
                have h := (ok_check h).2
                dsimp only at h
                induction hL : loadIndirectV2 m t₀' ⟨a, 0⟩ with
                | error e => rw [hL] at h; injection h
                | ok u =>
                  rw [hL] at h
                  injection h with h
                  injection h with e1 h
                  injection h with e2 _
                  refine ⟨f1.symm.trans e1, fun v hv => ?_⟩
                  rw [← f2] at hv
                  subst hv
                  rw [hH.load] at hL
                  injection hL with hL
                  exact e2.symm.trans hL.symm
          | ref k' =>
            exact match hC.ref hc with
            | ⟨mu, u, h5, h6, h7⟩ => by
              have hE := getElem_inj h1 h5
              subst hE
              cases ps with
              | nil => injection hO
              | cons p ps =>
                induction p with
                | deref =>
                  have hO : okLent u ps = true := hO
                  have hG : genPlace cs ⟨k, .deref :: ps⟩ = ⟨k', ps⟩ := by
                    unfold genPlace
                    dsimp only
                    rw [nth_eq, hc]
                  have hN := okLent_noIndex hO
                  refine hKeep hN (by rw [hG]; exact hN) ?_
                  rw [hG] at h'
                  have hCell := (hC.own h7 h6)
                  exact match deref_slot h1 h3 hS.1
                      (isUnsized_of_cell hCell.1) hN h with
                  | ⟨w, hw⟩ => by
                    subst hw
                    exact match hS.2 _ rfl with
                    | ⟨a, hA, hLo, hB⟩ => by
                      rw [hA] at h3
                      exact match hB with
                      | .inr hF =>
                        absurd h (freed_read hCell.1 hCell.2 h1 h3 hF hO)
                      | .inl hB => by
                        exact match hR.slots.slot h7 with
                        | ⟨u₁, u₂, r, r', g1, g2, g3, g4, g5, g6⟩ => by
                          have hE := getElem_inj g3 hB
                          subst hE
                          have hE := getElem_inj g1 h6
                          subst hE
                          subst g5
                          exact match g6 with
                          | .inl ⟨_, g7, _⟩ => absurd rfl (g7 _)
                          | .inr ⟨a', u, g7, _, g8, _, hH⟩ => by
                            injection g7 with g7
                            injection g7 with g7 _
                            subst g7
                            subst g8
                            induction u with
                            | none =>
                              exact none_read hCell.1 h1 h3 g2 g4 hO h h'
                            | some u =>
                              exact hWeak
                                (lent_read hCell.1 h1 h3 hH g2 g4 hO h h')
                | _ => injection hO
          | val =>
            exact match hS with
            | ⟨⟨mu, h5⟩, h6, h7⟩ => by
              subst h5
              cases ps with
              | nil => injection hO
              | cons p ps =>
                induction p with
                | deref =>
                  have hO : okLent t₀' ps = true := hO
                  have hG : genPlace cs ⟨k, .deref :: ps⟩ = ⟨k, ps⟩ := by
                    unfold genPlace
                    dsimp only
                    rw [nth_eq, hc]
                  have hN := okLent_noIndex hO
                  refine hKeep hN (by rw [hG]; exact hN) ?_
                  rw [hG] at h'
                  have hCell := hC.val hc h1
                  exact match deref_slot h1 h3 h6 (isUnsized_of_cell hCell) hN
                      h with
                  | ⟨w, hw⟩ => by
                    subst hw
                    exact match h7 _ rfl with
                    | ⟨a, v, k1, k2, _, _, _, hH⟩ => by
                      rw [k1] at h3
                      subst k2
                      exact hWeak (lent_read hCell h1 h3 hH h2 h4 hO h h')
                | _ => injection hO
          | con u =>
            exact match conRead_inv hO, hS with
            | ⟨hP, mu, hE⟩, ⟨e1, hI, hV⟩ => by
              subst hP
              subst hE
              subst e1
              have hG : genPlace cs ⟨k, [.deref]⟩ = ⟨k, []⟩ := by
                unfold genPlace
                dsimp only
                rw [nth_eq, hc]
              refine hKeep rfl (by rw [hG]; rfl) ?_
              rw [hG] at h'
              have hCell := (hC.con hc).1
              exact match deref_slot h1 h3 hI (isUnsized_of_cell hCell) rfl h
                with
              | ⟨w, hw⟩ => by
                subst hw
                exact match hV _ rfl with
                | ⟨v, k1, k2⟩ => by
                  subst k1
                  have hV := const_read hCell h1 h3 k2 h
                  rw [readPlace_imm m' false h4, h2] at h'
                  have h' := (ok_check h').2
                  injection h' with h'
                  injection h' with f1 h'
                  injection h' with f2 _
                  exact hWeak ⟨f1.symm.trans hV.1.symm,
                    f2.symm.trans hV.2.symm⟩

/-- `okOp` accepts no projection to an entry of an array. -/
theorem genPlace_noIndex {pl : Place} (hO : okOp cs tys (.copy pl) = true) :
    noIndex (genPlace cs pl).projection = true := by
  exact match pl, hO with
  | ⟨_, []⟩, _ => rfl
  | ⟨k, p :: ps⟩, hO => by
    unfold okOp at hO
    dsimp only at hO
    rw [nth_eq, nth_eq] at hO
    induction hc : Trusted.MirSemantics.getElem? cs k with
    | none => rw [hc] at hO; injection hO
    | some c =>
      induction ht : Trusted.MirSemantics.getElem? tys k with
      | none => rw [hc, ht] at hO; induction c <;> injection hO
      | some t =>
        rw [hc, ht] at hO
        induction p with
        | deref =>
          unfold genPlace
          dsimp only
          rw [nth_eq, hc]
          induction c with
          | own => injection hO
          | con u =>
            have hE := (conRead_inv (ps := .deref :: ps) hO).1
            injection hE with _ hE
            subst hE
            rfl
          | same =>
            dsimp only at hO
            induction hp : pointee t with
            | none => rw [hp] at hO; injection hO
            | some pt =>
              rw [hp] at hO
              exact bool_and_left (bool_and_left hO)
          | _ =>
            dsimp only at hO
            induction hp : pointee t with
            | none => rw [hp] at hO; injection hO
            | some pt => rw [hp] at hO; exact okLent_noIndex hO
        | _ =>
          induction c with
          | same => exact inValue_noIndex hO
          | _ => injection hO

/-- `genOp` of an operand that `okOp` accepts empties no local that only one
side has. -/
theorem genOp_keeps {op : Operand} (hO : okOp cs tys op = true)
    (hI : ∀ (j : LocalId) (p : MemPlace),
      Trusted.MirSemantics.getElem? ls' j ≠ some (.indirect p))
    (h : evalOperandToSlotV2 tys' ls' m' (genOp cs op) =
      .ok (t', o', ls₁', m₁')) {j : LocalId} {c : Cls}
    (hc : Trusted.MirSemantics.getElem? cs j = some c) (hne : c ≠ .same) :
    Trusted.MirSemantics.getElem? ls₁' j =
      Trusted.MirSemantics.getElem? ls' j := by
  induction op with
  | constant c =>
    have hE := const_relist tys' tys' ls' ls' m' m' hO
    rw [show evalOperandToSlotV2 tys' ls' m' (.constant c) = _ from h] at hE
    injection hE with hE
    injection hE with _ hE
    injection hE with _ hE
    injection hE with hE _
    rw [hE]
  | move pl =>
    exact match pl, hO, h with
    | ⟨_, _ :: _⟩, hO, _ => by injection hO
    | ⟨k, []⟩, hO, h => by
      have hk : Trusted.MirSemantics.getElem? cs k = some .same := by
        unfold okOp at hO
        dsimp only at hO
        rw [nth_eq] at hO
        induction hk : Trusted.MirSemantics.getElem? cs k with
        | none => rw [hk] at hO; injection hO
        | some d =>
          rw [hk] at hO
          induction d with
          | same => rfl
          | _ => injection hO
      have h : readPlaceV2 tys' ls' m' true ⟨k, []⟩ = _ := h
      exact match read_open (hI k) h with
      | ⟨u, hu⟩ => by
        rw [readPlace_imm m' true hu] at h
        induction ht : Trusted.MirSemantics.getElem? tys' k with
        | none => rw [ht] at h; injection h
        | some t₀ =>
          rw [ht] at h
          have h := (ok_check h).2
          induction hS : Trusted.MirSemantics.setElem? ls' k
              (liveUninitSlot t₀) with
          | none => rw [hS] at h; injection h
          | some l =>
            rw [hS] at h
            injection h with h
            injection h with _ h
            injection h with _ h
            injection h with h _
            subst h
            refine (setAt_of hS).other fun hE => hne ?_
            subst hE
            exact getElem_inj hc hk
  | copy pl =>
    have h : readPlaceV2 tys' ls' m' false ⟨(genPlace cs pl).localId,
      (genPlace cs pl).projection⟩ = _ := h
    rw [(read_keeps (genPlace_noIndex hO) h).1]

end

end Anneal.EquivV2.Direct
