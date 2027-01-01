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
public import Anneal.EquivV2.Binary
public import Anneal.EquivV2.Inv
public import Anneal.EquivV2.Keys
public import Anneal.EquivV2.Loads
public import Anneal.EquivV2.Normal
public import Anneal.EquivV2.Value

public section

/-!
# Loads get their own entries (`Anneal.EquivV2.Flat`)

An operator may read an operand through a pointer, or use a value that was read
before. `flat` reads such operands first, so both ways are the same
computation. It also reads through the first pointer if a pointer was borrowed
again, as a call of a method on `self` does.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The entry from which the reference in entry `x` was borrowed again as a
whole. -/
@[expose] noncomputable def derefStep (es : List Entry) (x : Nat) :
    Option Nat :=
  match valueAt es x with
  | some e =>
    match borrows e with
    | some (z, []) =>
      match pointee e.ty, refAt es z with
      | some pt, some pt' =>
        match MirTy.beq pt pt' with
        | true => some z
        | false => none
      | _, _ => none
    | _ => none
  | none => none

/-- The entry of the same value that the reference in entry `x` goes back to,
through at most 8 borrows. -/
@[expose] noncomputable def derefBase (es : List Entry) (x : Nat) : Nat :=
  follow (derefStep es) 8 x

/-- The type of what the projections `ps` select in a value of type `pt`. -/
@[expose] noncomputable def leafTy (pt : MirTy) (ps : List ProjectionElem) :
    Option MirTy :=
  match ps with
  | [] => some pt
  | _ :: _ =>
    match projectMemoryLayoutV2 pt ps with
    | .ok (t, _) => some t
    | .error _ => none

/-- Whether a type is an integer or a boolean. -/
@[expose] def isWord : MirTy → Bool
  | .int _ _ | .bool => true
  | _ => false

/-- The type of `(*x).ps` if it is an integer or a boolean. -/
@[expose] noncomputable def loadTy (es : List Entry) (x : Nat)
    (ps : List ProjectionElem) : Option MirTy :=
  match refAt es x with
  | some pt =>
    match readsPointee pt ps, leafTy pt ps with
    | true, some t =>
      match isWord t with
      | true => some t
      | false => none
    | _, _ => none
  | none => none

/-- The pointer, the projections and the type of an operand that is read through
a pointer and is an integer or a boolean. -/
@[expose] noncomputable def loadOf (es : List Entry) (a : Operand) :
    Option (Nat × List ProjectionElem × MirTy) :=
  match readsOp a with
  | some (x, ps) =>
    match loadTy es x ps with
    | some t => some (x, ps, t)
    | none => none
  | none => none

/-- The integer or boolean constant that an operand is a copy of. -/
@[expose] noncomputable def litOf (es : List Entry) :
    Operand → Option ConstOperand
  | .copy pl =>
    match pl.projection, valueAt es pl.localId with
    | [], some e =>
      match e.key with
      | some (.use (.constant c), _) =>
        match constOk c && isWord c.ty with
        | true => some c
        | false => none
      | _ => none
    | _, _ => none
  | _ => none

/-- Give an operand that is read through a pointer an entry, and write a copy of
a constant as the constant. -/
@[expose] noncomputable def flatOp (es : List Entry) (a : Operand) :
    List Entry × Operand :=
  match loadOf es a with
  | some (x, ps, t) =>
    let r := intern es t (.use (.copy ⟨derefBase es x, .deref :: ps⟩)) false
    (r.1, .copy ⟨r.2, []⟩)
  | none =>
    match litOf es a with
    | some c => (es, .constant c)
    | none => (es, a)

/-- Whether `flatOp` changes an operand. -/
@[expose] noncomputable def isFlat (es : List Entry) (a : Operand) : Bool :=
  !((loadOf es a).isSome || (litOf es a).isSome)

/-- Give the operands of an operator entries, from left to right. -/
@[expose] noncomputable def flatBinary (es : List Entry) (op : BinOp)
    (a b : Operand) : List Entry × Rvalue :=
  let l := flatOp es a
  match isPrim l.1 l.2 with
  | true =>
    let r := flatOp l.1 b
    (r.1, .binaryOp op l.2 r.2)
  | false => (l.1, .binaryOp op l.2 b)

/-- Whether a reference can be borrowed with the mutability `mu`. -/
@[expose] def lends (mu : Mutability) : MirTy → Bool
  | .ref mu' _ =>
    match mu, mu' with
    | .mut, .shared => false
    | _, _ => true
  | _ => false

/-- A borrow of a field of what the reference in entry `x` points to, through
the pointer that this one was borrowed from. -/
@[expose] noncomputable def flatRef (es : List Entry) (mu : Mutability)
    (x : Nat) (ps : List ProjectionElem) : Option Rvalue :=
  match noIndex ps && (refAt es x).isSome, nth es (derefBase es x) with
  | true, some e =>
    match lends mu e.ty with
    | true => some (.ref mu ⟨derefBase es x, .deref :: ps⟩)
    | false => none
  | _, _ => none

/-- `flatRef` for a borrow through a pointer. -/
@[expose] noncomputable def flatBorrow (es : List Entry) :
    Rvalue → Option Rvalue
  | .ref mu pl =>
    match pl.projection with
    | .deref :: .field i t :: ps => flatRef es mu pl.localId (.field i t :: ps)
    | _ => none
  | _ => none

/-- Give the loads in a right-hand side entries, if there are any, and read
through the pointer that other pointers were borrowed from. -/
@[expose] noncomputable def flat (es : List Entry) (rv : Rvalue) :
    Option (List Entry × Rvalue) :=
  match reads rv with
  | some (x, ps) =>
    match refAt es x, noIndex ps with
    | some _, true =>
      some (es, .use (.copy ⟨derefBase es x, .deref :: ps⟩))
    | _, _ => none
  | none =>
    match rv with
    | .binaryOp op a b =>
      match !isOffset op && !(isFlat es a && isFlat es b) with
      | true => some (flatBinary es op a b)
      | false => none
    | rv =>
      match flatBorrow es rv with
      | some rv' => some (es, rv')
      | none => none

/-- The entries under their own names. -/
@[expose] noncomputable def ownRen (es : List Entry) : Ren :=
  .self (fun n => match nth es n with | some e => some e.ty | none => none)
    (fun n => match nth es n with | some e => !e.mem | none => false)
    (fun n => match nth es n with | some e => e.mem | none => false)

/-- Whether a right-hand side does not depend on memory. -/
@[expose] noncomputable def settled (es : List Entry) (d : MirTy)
    (rv : Rvalue) : Bool :=
  stableRvalue (ownRen es) rv &&
    match rnRvalue (ownRen es) d rv with
    | some (rv', []) => rvalueEq rv' rv
    | _ => false

/-- The entry for the value of a right-hand side. -/
@[expose] noncomputable def valueEntry (es : List Entry) (d : MirTy)
    (rv : Rvalue) (st : Bool) : List Entry × Nat :=
  match flat es rv with
  | some (es', rv') => plainEntry es' d rv' (settled es' d rv')
  | none => plainEntry es d rv st

section
variable {vt : List VTableDesc} {m : MemoryState} {τ τ' : List MirTy}
  {ρ ρ' : List LocalSlot} {es : List Entry} {x z : LocalId} {pt t : MirTy}
  {ps : List ProjectionElem} {mu mu' : Mutability} {w : Val}

/-- `derefBase` is right. -/
theorem derefBase_ok (h : TableOk vt m es ρ) {x : Nat} {mu : Mutability}
    {pt : MirTy} {w : Val}
    (ht : Trusted.MirSemantics.getElem? (tysOf es) x = some (.ref mu pt))
    (hs : Trusted.MirSemantics.getElem? ρ x = some (.immediate (some w))) :
    ∃ mu', Trusted.MirSemantics.getElem? (tysOf es) (derefBase es x) =
        some (.ref mu' pt) ∧
      Trusted.MirSemantics.getElem? ρ (derefBase es x) =
        some (.immediate (some w)) := by
  refine follow_ok (P := fun x => ∃ mu',
    Trusted.MirSemantics.getElem? (tysOf es) x = some (.ref mu' pt) ∧
      Trusted.MirSemantics.getElem? ρ x = some (.immediate (some w)))
    (fun {x z} hStep hx => ?_) 8 ⟨mu, ht, hs⟩
  exact match hx with
  | ⟨mu', ht, hs⟩ => by
    unfold derefStep at hStep
    induction he : valueAt es x with
    | none => rw [he] at hStep; injection hStep
    | some e =>
      rw [he] at hStep
      dsimp only at hStep
      induction hb : borrows e with
      | none => rw [hb] at hStep; injection hStep
      | some q =>
        exact match q, hb with
        | (y, _ :: _), hb => by rw [hb] at hStep; injection hStep
        | (y, []), hb => by
          rw [hb] at hStep
          dsimp only at hStep
          induction hp : pointee e.ty with
          | none => rw [hp] at hStep; injection hStep
          | some pt1 =>
            induction hz : refAt es y with
            | none => rw [hp, hz] at hStep; injection hStep
            | some pt2 =>
              rw [hp, hz] at hStep
              dsimp only at hStep
              induction hB : MirTy.beq pt1 pt2 with
              | false => rw [hB] at hStep; injection hStep
              | true =>
                rw [hB] at hStep
                injection hStep with hStep
                subst hStep
                have hP := AutoV2.mirTy_beq_sound _ _ hB
                subst hP
                exact match valueAt_inv he, borrows_inv hb, pointee_inv hp,
                    refAt_inv hz with
                | ⟨h1, h2⟩, ⟨mk, st, h3⟩, ⟨mu1, h4⟩, ⟨ez, mu2, h5, h6, h7⟩ => by
                  rw [tysOf_get h1, h4] at ht
                  injection ht with ht
                  injection ht with _ ht
                  subst ht
                  exact match h.value h1 h2, h.value h5 h6 with
                  | ⟨v, h8, h9⟩, ⟨u, h10, _⟩ => by
                    rw [hs] at h8
                    injection h8 with h8
                    injection h8 with h8
                    injection h8 with h8
                    subst h8
                    have hE := reborrow_value h10
                      (h9 h3 _ _ m (Grows.refl _) (Grows.refl _) (.inl rfl))
                    subst hE
                    have hT := tysOf_get h5
                    rw [h7] at hT
                    exact ⟨mu2, hT, h10⟩

/-- Reading through a pointer depends only on the pointer, on the type of what
it refers to, and on memory. -/
theorem readPlace_base
    (ht : Trusted.MirSemantics.getElem? τ x = some (.ref mu pt))
    (hs : Trusted.MirSemantics.getElem? ρ x = some (.immediate (some w)))
    (ht' : Trusted.MirSemantics.getElem? τ' z = some (.ref mu' pt))
    (hs' : Trusted.MirSemantics.getElem? ρ' z = some (.immediate (some w)))
    (hN : noIndex ps = true) :
    readPlaceV2 τ' ρ' m false ⟨z, .deref :: ps⟩ =
      relist ρ' m (readPlaceV2 τ ρ m false ⟨x, .deref :: ps⟩) := by
  cases ps with
  | cons p qs =>
    unfold readPlaceV2
    dsimp only
    rw [ht, hs, ht', hs']
    dsimp only
    rw [resolve_noIndex τ ρ m hN, resolve_noIndex τ' ρ' m hN]
    exact readDerefProjected_relist ρ ρ' m true pt (.immediate (some w))
      (p :: qs)
  | nil =>
    unfold readPlaceV2
    dsimp only
    rw [ht, hs, ht', hs']
    dsimp only
    induction isUnsizedTy pt with
    | true => rfl
    | false =>
      induction layoutOfTyV2 pt with
      | none => rfl
      | some lay =>
        cases w with
        | ptr p =>
          dsimp only
          induction p.allocId with
          | none =>
            dsimp only
            induction (Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
                !Nat.beq (Nat.mod p.offsetBytes.toNat
                  (Nat.pow 2 lay.alignLog2)) 0) with
            | true => rfl
            | false => induction decodeValV2 profileV2TargetEndian pt [] <;> rfl
          | some a =>
            dsimp only
            induction loadIndirectV2 m pt ⟨a, p.offsetBytes.toNat⟩ with
            | error k => rfl
            | ok o =>
              cases pt with
              | ref m2 p2 =>
                induction o with
                | none => rfl
                | some v =>
                  dsimp only
                  induction !refsValidInMem m (.ref m2 p2) v <;> rfl
              | _ => rfl
        | _ => rfl

/-- Exchange the mutability in the result of `placeAddrV2`. -/
@[expose] def lend (mu : Mutability) :
    Except FaultKind
        (MirTy × Mutability × PtrVal × List LocalSlot × MemoryState) →
      Except FaultKind
        (MirTy × Mutability × PtrVal × List LocalSlot × MemoryState)
  | .ok (t, _, p, l, m) => .ok (t, mu, p, l, m)
  | .error k => .error k

/-- An address behind a pointer depends only on the pointer, on the type of what
it refers to, and on memory. -/
theorem placeAddr_base
    (ht : Trusted.MirSemantics.getElem? τ x = some (.ref mu pt))
    (hs : Trusted.MirSemantics.getElem? ρ x = some (.immediate (some w)))
    (ht' : Trusted.MirSemantics.getElem? τ' z = some (.ref mu' pt))
    (hs' : Trusted.MirSemantics.getElem? ρ' z = some (.immediate (some w)))
    (rest : List ProjectionElem) :
    placeAddrV2 τ' ρ' m true z (.deref :: rest) =
      lend mu' (relistA ρ' m (placeAddrV2 τ ρ m true x (.deref :: rest))) := by
  unfold placeAddrV2
  rw [ht, hs, ht', hs']
  dsimp only
  cases w with
  | slicePtr p len =>
    cases pt with
    | slice elem =>
      dsimp only
      induction sliceElemAddrV2 m elem p len.toNat rest with
      | error k => rfl
      | ok q => exact match q with | (_, _, _) => rfl
    | _ => rfl
  | ptr p =>
    dsimp only
    induction isUnsizedTy pt with
    | true => rfl
    | false =>
      induction layoutOfTyV2 pt with
      | none => rfl
      | some ptLay =>
        induction projectMemoryLayoutV2 pt rest with
        | error k =>
          dsimp only
          induction p.allocId with
          | none => rfl
          | some aid =>
            dsimp only
            induction projectMemoryPlaceV2 m aid p.offsetBytes.toNat pt []
                rest with
            | error k' => rfl
            | ok q =>
              exact match q with
              | (leafTy, off) => by
                dsimp only
                induction findAllocation aid m.allocations with
                | none => rfl
                | some a =>
                  dsimp only
                  induction (!a.live ||
                      !isInBounds a p.offsetBytes.toNat ptLay.size ||
                      !isAligned a p.offsetBytes.toNat ptLay.alignLog2) <;> rfl
        | ok q =>
          exact match q with
          | (leafTy, subOff) => by
            dsimp only
            induction p.allocId with
            | none => rfl
            | some aid =>
              dsimp only
              induction findAllocation aid m.allocations with
              | none => rfl
              | some a =>
                dsimp only
                induction (!a.live ||
                    !isInBounds a p.offsetBytes.toNat ptLay.size ||
                    !isAligned a p.offsetBytes.toNat ptLay.alignLog2) <;> rfl
  | _ => rfl

theorem underAligned_base (rest : List ProjectionElem) :
    pathIsUnderAlignedV2 (.ref mu' pt) (.deref :: rest) =
      pathIsUnderAlignedV2 (.ref mu pt) (.deref :: rest) := by
  unfold pathIsUnderAlignedV2 underAlignedPlaceAlignV2 placeEffectiveAlignV2
  cases pt <;> rfl

theorem downcastMut_base (rest : List ProjectionElem) :
    projsDowncastMutUnsafeV2 (.ref mu' pt) (.deref :: rest) =
      projsDowncastMutUnsafeV2 (.ref mu pt) (.deref :: rest) := rfl

/-- A borrow of a field behind a pointer depends only on the pointer, if it may
be borrowed in this way. -/
theorem ref_base {vt : List VTableDesc}
    (ht : Trusted.MirSemantics.getElem? τ x = some (.ref mu pt))
    (hs : Trusted.MirSemantics.getElem? ρ x = some (.immediate (some w)))
    (ht' : Trusted.MirSemantics.getElem? τ' z = some (.ref mu' pt))
    (hs' : Trusted.MirSemantics.getElem? ρ' z = some (.immediate (some w)))
    {nu : Mutability} (hL : lends nu (.ref mu' pt) = true) {i : Nat}
    {f d : MirTy} (hN : noIndex (.field i f :: ps) = true) {v : Val}
    {l : List LocalSlot} {mm : MemoryState}
    (he : evalRvalueV2 τ ρ m d (.ref nu ⟨x, .deref :: .field i f :: ps⟩) vt =
      .ok (v, l, mm)) :
    evalRvalueV2 τ' ρ' m d (.ref nu ⟨z, .deref :: .field i f :: ps⟩) vt =
      .ok (v, ρ', m) := by
  have he' : evalRefRvalueV2 τ ρ m d nu ⟨x, .deref :: .field i f :: ps⟩ vt =
    .ok (v, l, mm) := he
  change evalRefRvalueV2 τ' ρ' m d nu ⟨z, .deref :: .field i f :: ps⟩ vt = _
  have hN' : noIndex (.deref :: .field i f :: ps) = true := hN
  rw [evalRef_general (fun h => by cases h) (fun h => by cases h),
    resolve_noIndex _ _ _ hN'] at he'
  rw [evalRef_general (fun h => by cases h) (fun h => by cases h),
    resolve_noIndex _ _ _ hN']
  dsimp only at he'
  dsimp only
  have hD : ∀ t : MirTy, (some t).getD MirTy.unsupported = t := fun _ => rfl
  rw [ht, hD] at he'
  rw [ht', hD]
  have hU := ok_check he'
  have hS : ∀ t : MirTy, isReslice (.deref :: .field i f :: ps) t = false :=
    fun _ => rfl
  have hM := hU.2
  rw [hS] at hM
  have hM := ok_check hM
  have hR := hM.2
  have hSelf := placeAddr_base (m := m) ht hs ht hs (.field i f :: ps)
  have hA := placeAddr_base (m := m) ht hs ht' hs' (.field i f :: ps)
  rw [underAligned_base (mu := mu), hU.1, hS, downcastMut_base (mu := mu), hA,
    hM.1]
  induction hQ : placeAddrV2 τ ρ m true x (.deref :: .field i f :: ps) with
  | error k => rw [hQ] at hR; injection hR
  | ok q =>
    rw [hQ] at hR hSelf
    exact match q, hR, hSelf with
    | (leaf, src, p, l1, m2), hR, hSelf => by
      injection hSelf with hSelf
      injection hSelf with _ hSelf
      injection hSelf with _ hSelf
      injection hSelf with _ hSelf
      injection hSelf with _ hSelf
      subst hSelf
      dsimp only at hR
      have h1 := ok_check hR
      have h2 := ok_check h1.2
      have hL' : (Mutability.beq mu' .shared && Mutability.beq nu .mut) =
          false := by
        induction nu <;> induction mu' <;> first | rfl | injection hL
      unfold relistA lend
      dsimp only
      rw [hL', h2.1]
      have h3 := h2.2
      induction hV : refValidInMem m2 nu leaf (.ptr p) with
      | error k => rw [hV] at h3; injection h3
      | ok u =>
        rw [hV] at h3
        injection h3 with h3
        injection h3 with h3 _
        subst h3
        rfl

/-- What a load returns. -/
theorem load_inv {o : Option Val} {l : List LocalSlot} {mm : MemoryState}
    (ht : Trusted.MirSemantics.getElem? τ x = some (.ref mu pt))
    (hs : Trusted.MirSemantics.getElem? ρ x = some (.immediate (some w)))
    (hK : readsPointee pt ps = true)
    (h : readPlaceV2 τ ρ m false ⟨x, .deref :: ps⟩ = .ok (t, o, l, mm)) :
    l = ρ ∧ mm = m ∧ leafTy pt ps = some t ∧
      ∃ bs, decodeValV2 profileV2TargetEndian t bs = .ok o := by
  unfold readsPointee at hK
  have hN := bool_and_left (bool_and_left hK)
  have hU := bool_not_true_eq_false (bool_and_right (bool_and_left hK))
  have hK := bool_and_right hK
  have hBytes : ∀ {t : MirTy} {o : Option Val}
      {r : Except FaultKind (List AllocByte)},
      (match r with
        | .error k => Except.error k
        | .ok bytes => decodeValV2 profileV2TargetEndian t bytes) = .ok o →
        ∃ bs, decodeValV2 profileV2TargetEndian t bs = .ok o := by
    intro t o r h
    induction r with
    | error k => injection h
    | ok bs => exact ⟨bs, h⟩
  have hLoad : ∀ {a : AllocId} {n : Nat} {t : MirTy} {o : Option Val},
      loadIndirectV2 m t ⟨a, n⟩ = .ok o →
        ∃ bs, decodeValV2 profileV2TargetEndian t bs = .ok o := by
    intro a n t o h
    unfold loadIndirectV2 at h
    induction hL : layoutOfTyV2 t with
    | none => rw [hL] at h; injection h
    | some lay =>
      rw [hL] at h
      exact hBytes (r := readBytes m ⟨a, n⟩ lay.size lay.alignLog2) h
  have hLeaf : ∀ {a : AllocId} {n : Nat} {t b : MirTy} {o : Option Val}
      {qs : List ProjectionElem}, loadPlaceLeafAtV2 m b qs t ⟨a, n⟩ = .ok o →
        ∃ bs, decodeValV2 profileV2TargetEndian t bs = .ok o := by
    intro a n t b o qs h
    unfold loadPlaceLeafAtV2 at h
    induction hA : underAlignedPlaceAlignV2 b qs with
    | none => rw [hA] at h; exact hLoad h
    | some al =>
      rw [hA] at h
      dsimp only at h
      unfold loadIndirectAtV2 at h
      induction hL : layoutOfTyV2 t with
      | none => rw [hL] at h; injection h
      | some lay =>
        rw [hL] at h
        exact hBytes (r := readBytes m ⟨a, n⟩ lay.size al) h
  -- The last step of each evaluator.
  have hEnd : ∀ {r : Except FaultKind (Option Val)} {t' : MirTy},
      (∀ {o'}, r = .ok o' →
        ∃ bs, decodeValV2 profileV2TargetEndian t' bs = .ok o') →
      (match r with
        | .error k => Except.error k
        | .ok o' => .ok (t', o', ρ, m)) = .ok (t, o, l, mm) →
        l = ρ ∧ mm = m ∧ t' = t ∧
          ∃ bs, decodeValV2 profileV2TargetEndian t bs = .ok o := by
    intro r t' hr h
    induction r with
    | error k => injection h
    | ok o' =>
      injection h with h
      injection h with h1 h
      injection h with h2 h
      injection h with h3 h4
      subst h1
      subst h2
      exact ⟨h3.symm, h4.symm, rfl, hr rfl⟩
  cases ps with
  | cons p qs =>
    induction hP : projectMemoryLayoutV2 pt (p :: qs) with
    | error k => rw [hP] at hK; injection hK
    | ok q =>
      exact match q, hP with
      | (leaf, off), hP => by
        have hR : readPlaceV2 τ ρ m false ⟨x, .deref :: p :: qs⟩ =
            readDerefProjectedV2 ρ m true pt (.immediate (some w))
              (p :: qs) := by
          unfold readPlaceV2
          dsimp only
          rw [ht, hs]
          dsimp only
          rw [resolve_noIndex τ ρ m hN]
          rfl
        rw [hR] at h
        unfold leafTy
        rw [hP]
        dsimp only
        have hTy : ∀ {A B C : Prop}, A ∧ B ∧ leaf = t ∧ C →
            A ∧ B ∧ some leaf = some t ∧ C := fun h =>
          ⟨h.1, h.2.1, congrArg some h.2.2.1, h.2.2.2⟩
        unfold readDerefProjectedV2 at h
        rw [hU] at h
        induction hL : layoutOfTyV2 pt with
        | none => rw [hL] at h; injection h
        | some ptLay =>
          rw [hL] at h
          cases w with
          | ptr v =>
            dsimp only at h
            rw [hP] at h
            dsimp only at h
            induction hF : layoutOfTyV2 leaf with
            | none => rw [hF] at h; injection h
            | some leafLay =>
              rw [hF] at h
              dsimp only at h
              induction hv : v.allocId with
              | none =>
                rw [hv] at h
                exact hTy (hEnd (r := decodeValV2 profileV2TargetEndian leaf [])
                  (fun h => ⟨_, h⟩) (ok_check h).2)
              | some a =>
                rw [hv] at h
                dsimp only at h
                induction hA : findAllocation a m.allocations with
                | none => rw [hA] at h; injection h
                | some al =>
                  rw [hA] at h
                  exact hTy (hEnd (r := loadPlaceLeafAtV2 m
                    (.rawPtr .shared pt) (.deref :: p :: qs) leaf
                    ⟨a, v.offsetBytes.toNat + off⟩) hLeaf (ok_check h).2)
          | _ => injection h
  | nil =>
    have hTy : ∀ {A B C : Prop}, A ∧ B ∧ pt = t ∧ C →
        A ∧ B ∧ leafTy pt [] = some t ∧ C := fun h =>
      ⟨h.1, h.2.1, congrArg some h.2.2.1, h.2.2.2⟩
    unfold readPlaceV2 at h
    dsimp only at h
    rw [ht, hs] at h
    dsimp only at h
    rw [hU] at h
    induction hL : layoutOfTyV2 pt with
    | none => rw [hL] at h; injection h
    | some lay =>
      rw [hL] at h
      cases w with
      | ptr v =>
        dsimp only at h
        induction hv : v.allocId with
        | none =>
          rw [hv] at h
          have h : (if (Nat.beq v.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
              !Nat.beq (Nat.mod v.offsetBytes.toNat
                (Nat.pow 2 lay.alignLog2)) 0) = true then
              Except.error FaultKind.undefined
            else match decodeValV2 profileV2TargetEndian pt [] with
              | .error k => .error k
              | .ok o => .ok (pt, o, ρ, m)) = .ok (t, o, l, mm) := h
          exact hTy (hEnd (r := decodeValV2 profileV2TargetEndian pt [])
            (fun h => ⟨_, h⟩) (ok_check h).2)
        | some a =>
          rw [hv] at h
          refine hTy (hEnd (r := loadIndirectV2 m pt ⟨a, v.offsetBytes.toNat⟩)
            hLoad ?_)
          dsimp only at h
          cases pt with
          | ref m2 p2 => injection hK
          | _ => exact h
      | _ => injection h

/-- An integer or a boolean in memory has its type. -/
theorem decode_prim {bs : List AllocByte} {v : Val}
    (hT : (∃ w s, t = .int w s) ∨ t = .bool)
    (h : decodeValV2 profileV2TargetEndian t bs = .ok (some v)) :
    checkValV2 v t = true := by
  exact match hT with
  | .inr ht => by subst ht; exact AutoV2.decode_flag rfl h
  | .inl ⟨w, s, ht⟩ => by
    subst ht
    have hI := AutoV2.decode_int_init h
    exact match AutoV2.decode_int_ok w s hI.1 hI.2 with
    | ⟨sv, h1, h2⟩ => by
      rw [h] at h1
      injection h1 with h1
      injection h1 with h1
      subst h1
      exact h2

theorem isWord_inv (h : isWord t = true) : (∃ w s, t = .int w s) ∨ t = .bool := by
  cases t with
  | int w s => exact .inl ⟨w, s, rfl⟩
  | bool => exact .inr rfl
  | _ => injection h

theorem loadTy_inv (h : loadTy es x ps = some t) : ∃ e mu pt,
    Trusted.MirSemantics.getElem? es x = some e ∧ e.mem = false ∧
      e.ty = .ref mu pt ∧ readsPointee pt ps = true ∧ leafTy pt ps = some t ∧
        isWord t = true := by
  unfold loadTy at h
  induction hx : refAt es x with
  | none => rw [hx] at h; injection h
  | some pt =>
    rw [hx] at h
    dsimp only at h
    induction hR : readsPointee pt ps with
    | false => rw [hR] at h; injection h
    | true =>
      induction hL : leafTy pt ps with
      | none => rw [hR, hL] at h; injection h
      | some t' =>
        rw [hR, hL] at h
        dsimp only at h
        induction hW : isWord t' with
        | false => rw [hW] at h; injection h
        | true =>
          rw [hW] at h
          injection h with h
          subst h
          exact match refAt_inv hx with
          | ⟨e, mu, h1, h2, h3⟩ => ⟨e, mu, pt, h1, h2, h3, hR, hL, hW⟩

theorem loadOf_inv {a : Operand} (h : loadOf es a = some (x, ps, t)) :
    a = .copy ⟨x, .deref :: ps⟩ ∧ loadTy es x ps = some t := by
  unfold loadOf at h
  induction hr : readsOp a with
  | none => rw [hr] at h; injection h
  | some q =>
    exact match q, hr with
    | (y, qs), hr => by
      rw [hr] at h
      dsimp only at h
      induction hT : loadTy es y qs with
      | none => rw [hT] at h; injection h
      | some t' =>
        rw [hT] at h
        injection h with h
        injection h with h1 h
        injection h with h2 h3
        subst h1
        subst h2
        subst h3
        exact ⟨readsOp_inv hr, hT⟩

theorem word_prim (h : isWord t = true) :
    isPrimitiveReadableTy t = true ∧
      unsupportedLocalReadV2 false t = false := by
  cases t with
  | int w s => exact ⟨rfl, rfl⟩
  | bool => exact ⟨rfl, rfl⟩
  | _ => injection h

/-- Two operands evaluate to the same integer or boolean. -/
@[expose] def SameRead (m : MemoryState) (τ : List MirTy) (ρ : List LocalSlot)
    (a a' : Operand) : Prop :=
  ∃ t v, isPrimitiveReadableTy t = true ∧
    evalOperandToSlotV2 τ ρ m a = .ok (t, some v, ρ, m) ∧
      evalOperandToSlotV2 τ ρ m a' = .ok (t, some v, ρ, m)

/-- An operand that `flatOp` gives an entry either is an integer or a boolean,
or does not evaluate to a value. -/
theorem load_prim (h : TableOk vt m es ρ) {a : Operand}
    (ha : (loadOf es a).isSome = true) {o : Option Val} {l : List LocalSlot}
    {mm : MemoryState}
    (hE : evalOperandToSlotV2 (tysOf es) ρ m a = .ok (t, o, l, mm)) :
    isPrimitiveReadableTy t = true := by
  induction hL : loadOf es a with
  | none => rw [hL] at ha; injection ha
  | some q =>
    exact match q, hL with
    | (x, ps, t'), hL => by
      exact match loadOf_inv hL with
      | ⟨h1, h2⟩ => by
        subst h1
        exact match loadTy_inv h2 with
        | ⟨e, mu, pt, h3, h4, h5, h6, h7, h8⟩ => by
          exact match h.value h3 h4 with
          | ⟨w, h9, _⟩ => by
            have hT := tysOf_get h3
            rw [h5] at hT
            have hI := (load_inv hT h9 h6 hE).2.2.1
            rw [h7] at hI
            injection hI with hI
            subst hI
            exact (word_prim h8).1

/-- `litOf` finds the value of the operand. -/
theorem litOf_ok (h : TableOk vt m es ρ) {a : Operand} {c : ConstOperand}
    (hL : litOf es a = some c) (hτ : Grows (tysOf es) τ') (hρ : Grows ρ ρ') :
    SameRead m τ' ρ' a (.constant c) := by
  induction a with
  | copy pl =>
    exact match pl, hL with
    | ⟨_, _ :: _⟩, hL => nomatch hL
    | ⟨n, []⟩, hL => by
      unfold litOf at hL
      dsimp only at hL
      induction hn : valueAt es n with
      | none => rw [hn] at hL; injection hL
      | some e =>
        rw [hn] at hL
        dsimp only at hL
        have hV := valueAt_inv hn
        induction hK : e.key with
        | none => rw [hK] at hL; injection hL
        | some q =>
          exact match q, hK with
          | (rv, st), hK => by
            rw [hK] at hL
            induction rv with
            | use op =>
              induction op with
              | constant c' =>
                dsimp only at hL
                induction hG : constOk c' && isWord c'.ty with
                | false => rw [hG] at hL; injection hL
                | true =>
                  rw [hG] at hL
                  injection hL with hL
                  subst hL
                  exact match h.value hV.1 hV.2 with
                  | ⟨w, h3, h4⟩ => by
                    have hE := use_inv (.inl rfl)
                      (h4 hK τ' ρ' m hτ hρ (.inl rfl))
                    have hTy := const_ty τ' ρ' m (bool_and_left hG) hE
                    have hW := word_prim (bool_and_right hG)
                    rw [← hTy] at hW
                    refine ⟨e.ty, w, hW.1, ?_, hE⟩
                    change readPlaceV2 τ' ρ' m false ⟨n, []⟩ = _
                    rw [readPlace_imm m false (hρ h3), hτ (tysOf_get hV.1)]
                    dsimp only
                    rw [hW.2]
                    rfl
              | _ => injection hL
            | _ => injection hL
  | _ => injection hL

/-- `flatOp` keeps the value of an operand. -/
theorem flatOp_ok (h : TableOk vt m es ρ) (a : Operand)
    (hE : (loadOf es a).isSome = true → ∃ t v l mm,
      evalOperandToSlotV2 (tysOf es) ρ m a = .ok (t, some v, l, mm)) :
    ∃ ρ₁, TableOk vt m (flatOp es a).1 ρ₁ ∧
      Grows (tysOf es) (tysOf (flatOp es a).1) ∧ Grows ρ ρ₁ ∧
      ((flatOp es a).2 = a ∨ ∀ (τ' : List MirTy) (ρ' : List LocalSlot),
        Grows (tysOf (flatOp es a).1) τ' → Grows ρ₁ ρ' →
          SameRead m τ' ρ' a (flatOp es a).2) := by
  unfold flatOp
  induction hL : loadOf es a with
  | none =>
    dsimp only
    induction hC : litOf es a with
    | none => exact ⟨ρ, h, Grows.refl _, Grows.refl _, .inl rfl⟩
    | some c =>
      exact ⟨ρ, h, Grows.refl _, Grows.refl _, .inr fun _ _ hτ hρ =>
        litOf_ok h hC hτ hρ⟩
  | some q =>
    exact match q, hL with
    | (x, ps, t), hL => by
      exact match loadOf_inv hL, hE (by rw [hL]; rfl) with
      | ⟨h0, hT⟩, ⟨t', v, l, mm, h5⟩ => by
        subst h0
        exact match loadTy_inv hT with
        | ⟨e, mu, pt, h1, h1', h1'', h2, h3, h4⟩ => by
          exact match h.value h1 h1' with
          | ⟨w, h6, _⟩ => by
            have hTy := tysOf_get h1
            rw [h1''] at hTy
            have h5 : readPlaceV2 (tysOf es) ρ m false ⟨x, .deref :: ps⟩ =
              .ok (t', some v, l, mm) := h5
            have hI := load_inv hTy h6 h2 h5
            rw [hI.1, hI.2.1] at h5
            have h9 := hI.2.2.1
            rw [h3] at h9
            injection h9 with h9
            subst h9
            have hN : noIndex ps = true :=
              bool_and_left (bool_and_left (show (noIndex ps &&
                !isUnsizedTy pt && _) = true from h2))
            exact match hI.2.2.2, derefBase_ok h hTy h6 with
            | ⟨bs, hD⟩, ⟨mu', h10, h11⟩ => by
              have hC : Computes vt m (tysOf es) ρ t
                  (.use (.copy ⟨derefBase es x, .deref :: ps⟩)) false v := by
                intro τ' ρ' m' hτ hρ hm
                have hm : m' = m := match hm with
                  | .inl hm => hm
                  | .inr hc => nomatch hc
                subst hm
                have hR := readPlace_base (m := m') hTy h6 (hτ h10)
                  (hρ h11) hN
                rw [h5] at hR
                have hR : evalOperandToSlotV2 τ' ρ' m'
                  (.copy ⟨derefBase es x, .deref :: ps⟩) =
                    .ok (t, some v, ρ', m') := hR
                unfold evalRvalueV2
                dsimp only
                rw [hR]
                change (if !MirTy.beq t t then
                  Except.error FaultKind.unsupported else _) = _
                rw [AutoV2.mirTy_beq_refl]
                rfl
              exact match intern_ok h hC (decode_prim (isWord_inv h4) hD) with
              | ⟨ρ₁, hA⟩ => by
                refine ⟨ρ₁, hA.ok, hA.tys, hA.slots, .inr fun τ' ρ' hτ hρ =>
                  ⟨t, v, (word_prim h4).1, ?_, ?_⟩⟩
                · have hR := readPlace_base (m := m) hTy h6
                    (hτ (hA.tys hTy)) (hρ (hA.slots h6)) hN
                  rw [h5] at hR
                  exact hR
                · change readPlaceV2 τ' ρ' m false ⟨_, []⟩ = _
                  rw [readPlace_imm m false (hρ hA.slot), hτ hA.ty]
                  dsimp only
                  rw [(word_prim h4).2]
                  rfl

/-- Reading an integer or a boolean. -/
theorem prim_ok {a : Operand} {v : Val} (hP : isPrimitiveReadableTy t = true)
    (h : evalOperandToSlotV2 τ ρ m a = .ok (t, some v, ρ, m)) :
    evalPrimitiveOperandV2 τ ρ m a = .ok (v, ρ, m) := by
  rw [prim_of h, hP]
  rfl

/-- The first operand of an operator has a value if the operator has one. -/
theorem left_value (h : TableOk vt m es ρ) {op : BinOp} (hop : op ≠ .offset)
    {a b : Operand} {d : MirTy} {r : Val × List LocalSlot × MemoryState}
    (ha : (loadOf es a).isSome = true)
    (he : evalRvalueV2 (tysOf es) ρ m d (.binaryOp op a b) vt = .ok r) :
    ∃ t v l mm, evalOperandToSlotV2 (tysOf es) ρ m a =
      .ok (t, some v, l, mm) := by
  rw [evalRvalue_binary hop] at he
  induction hE : evalOperandToSlotV2 (tysOf es) ρ m a with
  | error k =>
    have hP : evalPrimitiveOperandV2 (tysOf es) ρ m a = .error k := by
      unfold evalPrimitiveOperandV2
      rw [hE]
    rw [hP] at he
    induction k with
    | undefined => injection he
    | unsupported =>
      dsimp only at he
      exact match floatBin_error (op := op) (b := b) (d := d) hE,
          fnPtrBin_error (op := op) (b := b) (d := d) hE with
      | ⟨k1, h3⟩, ⟨k2, h4⟩ => by
        rw [h3, h4] at he
        induction k1 <;> injection he
  | ok q =>
    exact match q, hE with
    | (t, some v, l, mm), hE => ⟨t, v, l, mm, rfl⟩
    | (t, none, l, mm), hE => by
      have hT := load_prim h ha hE
      have hP : evalPrimitiveOperandV2 (tysOf es) ρ m a =
          .error .undefined := by
        unfold evalPrimitiveOperandV2
        rw [hE]
        dsimp only
        rw [hT]
        rfl
      rw [hP] at he
      injection he

/-- The second operand of an operator has a value if the operator has one. -/
theorem right_value (h : TableOk vt m es ρ) {op : BinOp} (hop : op ≠ .offset)
    {a b : Operand} {d : MirTy} {r : Val × List LocalSlot × MemoryState}
    (ha : isPrim es a = true)
    (he : evalRvalueV2 (tysOf es) ρ m d (.binaryOp op a b) vt = .ok r) :
    ∃ t v l mm, evalOperandToSlotV2 (tysOf es) ρ m b =
      .ok (t, some v, l, mm) := by
  rw [evalRvalue_binary hop] at he
  exact match prim_read h ha m (Grows.refl _) (Grows.refl _) with
  | .inr (.inr h1) => by rw [h1] at he; injection he
  | .inr (.inl ⟨k, h1, h2⟩) => by
    rw [h2] at he
    induction k with
    | undefined => injection he
    | unsupported =>
      dsimp only at he
      exact match floatBin_error (op := op) (b := b) (d := d) h1,
          fnPtrBin_error (op := op) (b := b) (d := d) h1 with
      | ⟨k1, h3⟩, ⟨k2, h4⟩ => by
        rw [h3, h4] at he
        induction k1 <;> injection he
  | .inl ⟨x, h1⟩ => by
    rw [h1] at he
    dsimp only at he
    induction hB : evalPrimitiveOperandV2 (tysOf es) ρ m b with
    | error k => rw [hB] at he; injection he
    | ok q =>
      exact match q, hB with
      | (y, l, mm), hB => match prim_inv hB with
        | ⟨t, h2⟩ => ⟨t, y, l, mm, h2⟩

/-- Operands that read the same give the same results. -/
theorem same_left {op : BinOp} (hop : op ≠ .offset) {a a' b : Operand}
    {d : MirTy} (hA : SameRead m τ ρ a a') :
    evalRvalueV2 τ ρ m d (.binaryOp op a' b) vt =
      evalRvalueV2 τ ρ m d (.binaryOp op a b) vt := by
  exact match hA with
  | ⟨t, v, hP, h1, h2⟩ => by
    rw [evalRvalue_binary hop, evalRvalue_binary hop, prim_ok hP h1,
      prim_ok hP h2]

theorem same_right (h : TableOk vt m es ρ) {op : BinOp} (hop : op ≠ .offset)
    {a b b' : Operand} {d : MirTy} (ha : isPrim es a = true)
    (hτ : Grows (tysOf es) τ') (hρ : Grows ρ ρ')
    (hB : SameRead m τ' ρ' b b') {r : Val × List LocalSlot × MemoryState}
    (he : evalRvalueV2 τ' ρ' m d (.binaryOp op a b) vt = .ok r) :
    evalRvalueV2 τ' ρ' m d (.binaryOp op a b') vt = .ok r := by
  rw [evalRvalue_binary hop] at he
  rw [evalRvalue_binary hop]
  exact match prim_read h ha m hτ hρ with
  | .inr (.inr h1) => by rw [h1] at he; injection he
  | .inr (.inl ⟨k, h1, h2⟩) => by
    rw [h2] at he
    induction k with
    | undefined => injection he
    | unsupported =>
      dsimp only at he
      exact match floatBin_error (op := op) (b := b) (d := d) h1,
          fnPtrBin_error (op := op) (b := b) (d := d) h1 with
      | ⟨k1, h3⟩, ⟨k2, h4⟩ => by
        rw [h3, h4] at he
        induction k1 <;> injection he
  | .inl ⟨x, h1⟩ => by
    exact match hB with
    | ⟨t, v, hP, h2, h3⟩ => by
      rw [h1] at he
      rw [h1]
      dsimp only at he
      dsimp only
      rw [prim_ok hP h2] at he
      rw [prim_ok hP h3]
      exact he

/-- `flatBinary` computes the same as the operator. -/
theorem flatBinary_ok (h : TableOk vt m es ρ) {op : BinOp}
    (hop : op ≠ .offset) {a b : Operand} {d : MirTy} {st : Bool} {v : Val}
    (hC : Computes vt m (tysOf es) ρ d (.binaryOp op a b) st v) :
    ∃ ρ₁, TableOk vt m (flatBinary es op a b).1 ρ₁ ∧
      Grows (tysOf es) (tysOf (flatBinary es op a b).1) ∧ Grows ρ ρ₁ ∧
      Computes vt m (tysOf (flatBinary es op a b).1) ρ₁ d
        (flatBinary es op a b).2 false v := by
  have hOnly : ∀ {m' : MemoryState}, m' = m ∨ false = true → m' = m :=
    fun hm => match hm with
      | .inl hm => hm
      | .inr hc => nomatch hc
  exact match flatOp_ok h a (fun ha => left_value h hop ha
      (hC _ _ m (Grows.refl _) (Grows.refl _) (.inl rfl))) with
  | ⟨ρ₁, hT₁, hτ₁, hρ₁, hA⟩ => by
    have hC₁ : Computes vt m (tysOf (flatOp es a).1) ρ₁ d
        (.binaryOp op (flatOp es a).2 b) false v := by
      intro τ' ρ' m' hτ hρ hm
      have hm := hOnly hm
      subst hm
      have he := hC τ' ρ' m' (Grows.trans hτ₁ hτ) (Grows.trans hρ₁ hρ)
        (.inl rfl)
      induction hA with
      | inl hA => rw [hA]; exact he
      | inr hA => rw [same_left hop (hA τ' ρ' hτ hρ)]; exact he
    unfold flatBinary
    dsimp only
    induction hP : isPrim (flatOp es a).1 (flatOp es a).2 with
    | false => exact ⟨ρ₁, hT₁, hτ₁, hρ₁, hC₁⟩
    | true =>
      dsimp only
      exact match flatOp_ok hT₁ b (fun _ => right_value hT₁ hop hP
          (hC₁ _ _ m (Grows.refl _) (Grows.refl _) (.inl rfl))) with
      | ⟨ρ₂, hT₂, hτ₂, hρ₂, hB⟩ => by
        refine ⟨ρ₂, hT₂, Grows.trans hτ₁ hτ₂, Grows.trans hρ₁ hρ₂,
          fun τ' ρ' m' hτ hρ hm => ?_⟩
        have hm := hOnly hm
        subst hm
        have he := hC₁ τ' ρ' m' (Grows.trans hτ₂ hτ) (Grows.trans hρ₂ hρ)
          (.inl rfl)
        induction hB with
        | inl hB => rw [hB]; exact he
        | inr hB =>
          exact same_right hT₁ hop hP (Grows.trans hτ₂ hτ)
            (Grows.trans hρ₂ hρ) (hB τ' ρ' hτ hρ) he

/-- `flatRef` borrows the same as the borrow through the given pointer. -/
theorem flatRef_ok (h : TableOk vt m es ρ) {nu : Mutability} {i : Nat}
    {f : MirTy} {rv' : Rvalue} {d : MirTy} {st : Bool} {v : Val}
    (hC : Computes vt m (tysOf es) ρ d
      (.ref nu ⟨x, .deref :: .field i f :: ps⟩) st v)
    (hF : flatRef es nu x (.field i f :: ps) = some rv') :
    Computes vt m (tysOf es) ρ d rv' false v := by
  unfold flatRef at hF
  induction hG : noIndex (.field i f :: ps) && (refAt es x).isSome with
  | false => rw [hG] at hF; injection hF
  | true =>
    induction hz : nth es (derefBase es x) with
    | none => rw [hG, hz] at hF; injection hF
    | some e =>
      rw [hG, hz] at hF
      dsimp only at hF
      induction hL : lends nu e.ty with
      | false => rw [hL] at hF; injection hF
      | true =>
        rw [hL] at hF
        injection hF with hF
        subst hF
        induction hx : refAt es x with
        | none => rw [hx] at hG; injection bool_and_right hG
        | some pt =>
          exact match refAt_inv hx with
          | ⟨e1, mu, h3, h4, h5⟩ => match h.value h3 h4 with
            | ⟨w, h6, _⟩ => by
              have hTy := tysOf_get h3
              rw [h5] at hTy
              exact match derefBase_ok h hTy h6 with
              | ⟨mu', h7, h8⟩ => by
                have hE := tysOf_get ((nth_eq _ _).symm.trans hz)
                rw [h7] at hE
                injection hE with hE
                rw [← hE] at hL
                intro τ' ρ' m' hτ hρ hm
                have hm : m' = m := match hm with
                  | .inl hm => hm
                  | .inr hc => nomatch hc
                subst hm
                exact ref_base (hτ hTy) (hρ h6) (hτ h7) (hρ h8) hL
                  (bool_and_left hG) (hC τ' ρ' m' hτ hρ (.inl rfl))

/-- `flatBorrow` borrows the same as the right-hand side. -/
theorem flatBorrow_ok (h : TableOk vt m es ρ) {rv rv' : Rvalue} {d : MirTy}
    {st : Bool} {v : Val} (hC : Computes vt m (tysOf es) ρ d rv st v)
    (hF : flatBorrow es rv = some rv') :
    Computes vt m (tysOf es) ρ d rv' false v := by
  induction rv with
  | ref nu pl =>
    exact match pl, hC, hF with
    | ⟨x, .deref :: .field i f :: ps⟩, hC, hF => flatRef_ok h hC hF
    | ⟨x, []⟩, _, hF => nomatch hF
    | ⟨x, [.deref]⟩, _, hF => nomatch hF
    | ⟨x, .field _ _ :: _⟩, _, hF => nomatch hF
  | _ => injection hF

/-- `flat` computes the same as the right-hand side. -/
theorem flat_ok (h : TableOk vt m es ρ) {rv rv' : Rvalue} {es' : List Entry}
    {d : MirTy} {st : Bool} {v : Val}
    (hC : Computes vt m (tysOf es) ρ d rv st v)
    (hF : flat es rv = some (es', rv')) :
    ∃ ρ₁, TableOk vt m es' ρ₁ ∧ Grows (tysOf es) (tysOf es') ∧ Grows ρ ρ₁ ∧
      Computes vt m (tysOf es') ρ₁ d rv' false v := by
  unfold flat at hF
  induction hr : reads rv with
  | none =>
    rw [hr] at hF
    induction rv with
    | binaryOp op a b =>
      dsimp only at hF
      induction hG : !isOffset op && !(isFlat es a && isFlat es b) with
      | false => rw [hG] at hF; injection hF
      | true =>
        rw [hG] at hF
        injection hF with hF
        have hB := flatBinary_ok h (isOffset_ne
          (bool_not_true_eq_false (bool_and_left hG))) hC
        rw [hF] at hB
        exact hB
    | ref nu pl =>
      dsimp only at hF
      induction hB : flatBorrow es (.ref nu pl) with
      | none => rw [hB] at hF; injection hF
      | some rv1 =>
        rw [hB] at hF
        injection hF with hF
        injection hF with h1 h2
        subst h1
        subst h2
        exact ⟨ρ, h, Grows.refl _, Grows.refl _, flatBorrow_ok h hC hB⟩
    | _ => injection hF
  | some q =>
    exact match q, hr with
    | (x, ps), hr => by
      have hE := reads_inv hr
      subst hE
      rw [hr] at hF
      dsimp only at hF
      induction hx : refAt es x with
      | none => rw [hx] at hF; injection hF
      | some pt =>
        induction hN : noIndex ps with
        | false => rw [hx, hN] at hF; injection hF
        | true =>
          rw [hx, hN] at hF
          injection hF with hF
          injection hF with h1 h2
          subst h1
          subst h2
          exact match refAt_inv hx with
          | ⟨e, mu, h3, h4, h5⟩ => by
            exact match h.value h3 h4 with
            | ⟨w, h6, _⟩ => by
              have hTy := tysOf_get h3
              rw [h5] at hTy
              exact match derefBase_ok h hTy h6 with
              | ⟨mu', h7, h8⟩ => by
                refine ⟨ρ, h, Grows.refl _, Grows.refl _,
                  fun τ' ρ' m' hτ hρ hm => ?_⟩
                have hm : m' = m := match hm with
                  | .inl hm => hm
                  | .inr hc => nomatch hc
                subst hm
                have he := hC τ' ρ' m' hτ hρ (.inl rfl)
                have hR := readPlace_base (m := m') (hτ hTy) (hρ h6)
                  (hτ h7) (hρ h8) hN
                have hO : ∀ y : LocalId, evalOperandToSlotV2 τ' ρ' m'
                    (.copy ⟨y, .deref :: ps⟩) =
                      readPlaceV2 τ' ρ' m' false ⟨y, .deref :: ps⟩ :=
                  fun _ => rfl
                revert he
                unfold evalRvalueV2
                dsimp only
                rw [hO, hO, hR]
                induction readPlaceV2 τ' ρ' m' false ⟨x, .deref :: ps⟩ with
                | error k => exact fun he => (by injection he)
                | ok q =>
                  exact match q with
                  | (t, o, l, mm) => by
                    unfold relist
                    dsimp only
                    induction !MirTy.beq t d with
                    | true => exact fun he => (by injection he)
                    | false =>
                      induction o with
                      | none => exact fun he => (by injection he)
                      | some u =>
                        intro he
                        injection he with he
                        injection he with he _
                        subst he
                        rfl

/-- `ownRen` keeps every value. -/
theorem own_sees (h : TableOk vt m es ρ) (hτ : Grows (tysOf es) τ')
    (hρ : Grows ρ ρ') : Sees (ownRen es) (tysOf es) ρ τ' ρ' where
  ty := fun hn ht => by injection hn with hn; subst hn; exact hτ ht
  slot := fun hn hs => by injection hn with hn; subst hn; exact hρ hs
  tyOf := fun {j t} ht => by
    have ht : (match nth es j with
      | some e => some e.ty
      | none => none) = some t := ht
    induction he : Trusted.MirSemantics.getElem? es j with
    | none => rw [nth_eq, he] at ht; injection ht
    | some e =>
      rw [nth_eq, he] at ht
      injection ht with ht
      subst ht
      exact tysOf_get he
  imm := fun {j} hi => by
    have hi : (match nth es j with
      | some e => !e.mem
      | none => false) = true := hi
    induction he : Trusted.MirSemantics.getElem? es j with
    | none => rw [nth_eq, he] at hi; injection hi
    | some e =>
      rw [nth_eq, he] at hi
      exact match h.value he (bool_not_true_eq_false hi) with
      | ⟨_, hw, _⟩ => not_mem hw
  move := fun hm => nomatch hm
  mem := fun {j} hi => by
    have hi : (match nth es j with
      | some e => e.mem
      | none => false) = true := hi
    induction he : Trusted.MirSemantics.getElem? es j with
    | none => rw [nth_eq, he] at hi; injection hi
    | some e =>
      rw [nth_eq, he] at hi
      exact match h.slot he with
      | ⟨s, h1, h2⟩ => by
        unfold Entry.Ok at h2
        rw [show e.mem = true from hi] at h2
        exact match h2 with
        | ⟨p, hp⟩ => ⟨p, hp ▸ h1⟩

/-- `settled` is right. -/
theorem settled_ok (h : TableOk vt m es ρ) {rv : Rvalue} {d : MirTy} {v : Val}
    (hC : Computes vt m (tysOf es) ρ d rv false v) :
    Computes vt m (tysOf es) ρ d rv (settled es d rv) v := by
  induction hS : settled es d rv with
  | false => exact hC
  | true =>
    unfold settled at hS
    have hSt := bool_and_left hS
    have hRn := bool_and_right hS
    induction hr : rnRvalue (ownRen es) d rv with
    | none => rw [hr] at hRn; injection hRn
    | some q =>
      exact match q, hr with
      | (_, _ :: _), hr => by rw [hr] at hRn; injection hRn
      | (rv', []), hr => by
        rw [hr] at hRn
        have hE := rvalueEq_sound hRn
        subst hE
        intro τ' ρ' m' hτ hρ _
        exact (rvalue_rn (own_sees h hτ hρ) hr (.inr hSt)
          (hC _ _ m (Grows.refl _) (Grows.refl _) (.inl rfl))).2.2

/-- `valueEntry` finds or adds the entry for a computed value. -/
theorem valueEntry_ok (h : TableOk vt m es ρ) {d : MirTy} {rv : Rvalue}
    {st : Bool} {v : Val} (hC : Computes vt m (tysOf es) ρ d rv st v)
    (hv : checkValV2 v d = true) :
    ∃ ρ₁, Added vt m es ρ (valueEntry es d rv st).1 ρ₁
      (valueEntry es d rv st).2 d v := by
  unfold valueEntry
  induction hF : flat es rv with
  | none => exact plainEntry_ok h hC hv
  | some q =>
    exact match q, hF with
    | (es', rv'), hF => by
      exact match flat_ok h hC hF with
      | ⟨ρ₁, hT, hτ, hρ, hC₁⟩ => by
        exact match plainEntry_ok hT (settled_ok hT hC₁) hv with
        | ⟨ρ₂, hA⟩ => ⟨ρ₂, hA.ok, Grows.trans hτ hA.tys,
            Grows.trans hρ hA.slots, hA.ty, hA.slot⟩

end

end Anneal.EquivV2
