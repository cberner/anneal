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
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Apart
public import Anneal.AutoV2.Table
public import Anneal.AutoV2.Tagged
public import Anneal.AutoV2.Ints
public import Anneal.AutoV2.Cell

public section

/-!
# Abstract frames (`Anneal.AutoV2.Frame`)

The checker describes each local by an `AS`: whether its storage is live,
whether it lives in memory, and an `AV` for its value. An `AV` says little
beyond the declared type. It records an interval for an unsigned integer, the
variant of an enum, what a boolean says about another local, and which local a
reference points to. A `Rel` records what the bounds check of a slice computes.

`FrameOk` relates an abstract frame to the locals and memory of the semantics.
`FrameOk.step` is the single preservation lemma: it covers assignment, moves,
storage markers, and borrowing a local, each of which changes one slot and at
most one allocation that belongs to the frame.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- What is known about a value that the bounds check of a slice computes. -/
inductive Rel where
  /-- The length of the slice that local `k` refers to. -/
  | len (k : LocalId)
  /-- An index into the slice that local `k` refers to. -/
  | idx (k : LocalId)
  /-- A boolean. If it is true, then local `i` holds an index into the slice
  that local `k` refers to. -/
  | below (i k : LocalId)
  /-- A raw pointer to the slice that local `k` refers to. -/
  | raw (k : LocalId)

/-- What is known about an initialized value of a declared type. -/
inductive AV where
  /-- A valid value of the type. -/
  | any
  /-- A valid value whose last slice is shared and off limits for the frame. -/
  | apart
  /-- A shared reference to `n` unsigned integers that the frame may not write,
  each between `lo` and `hi`. -/
  | table (lo hi n : Nat)
  /-- A valid reference. Leaf `j` of its pointee is an enum with variant `i`. -/
  | tag (j i : Nat)
  /-- An unsigned integer between `lo` and `hi`. -/
  | range (lo hi : Nat)
  /-- The boolean `b`. -/
  | bool (b : Bool)
  /-- A boolean that bounds the unsigned integer in local `k`: between `tlo`
  and `thi` when true, between `flo` and `fhi` when false. -/
  | test (k : LocalId) (tlo thi flo fhi : Nat)
  /-- An enum value of variant `i`. -/
  | variant (i : Nat)
  /-- The discriminant of the `Option` in local `k`. -/
  | discr (k : LocalId)
  /-- The discriminant of leaf `j` of the pointee of the reference in local `k`,
  an enum with `n` variants. -/
  | discrAt (k : LocalId) (j n : Nat)
  /-- A reference to local `k`, which lives in memory. -/
  | own (k : LocalId)
  /-- A slice reference to all `n` elements of the array in local `k`. -/
  | ownSlice (k : LocalId) (n : Nat)
  /-- A pair whose components are known separately. -/
  | pair (a b : AV)
  /-- A value of the bounds check of a slice. -/
  | rel (r : Rel)

/-- What is known about the slot of a local. -/
inductive AS where
  /-- Storage is dead. -/
  | dead
  /-- Storage is live and not in memory. It may hold a value. -/
  | raw
  /-- Not in memory; nothing else is known. -/
  | junk
  /-- Holds a value and is not in memory. -/
  | val (a : AV)
  /-- Lives in memory and holds a value. -/
  | cell (a : AV)
  /-- Holds a value, in memory or not. A loop that borrows a local in its body
  reaches its header with both. -/
  | either (a : AV)
  /-- An `Option` that held a pair. A component is left where the flag says so,
  and the others were moved out. -/
  | part (a b : Bool)

/-- Variant index of an enum value. -/
@[expose] def variantOf : Val → Option Nat
  | .optionVal none => some 0
  | .optionVal (some _) => some 1
  | .adtVal i _ => some i
  | _ => none

/-- Local `k` holds a reference to a slice of `n` integers. -/
@[expose] def HoldsSlice (tys : List MirTy) (ls : List LocalSlot)
    (k : LocalId) (n : Nat) : Prop :=
  ∃ mu w s p len, Trusted.MirSemantics.getElem? tys k =
      some (.ref mu (.slice (.int w s))) ∧
    Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (.slicePtr p len))) ∧ len.toNat = n

/-- `v`, of declared type `ty`, is described by `r`. -/
@[expose] def RelOk (tys : List MirTy) (ls : List LocalSlot) (ty : MirTy)
    (v : Val) : Rel → Prop
  | .len k => ∃ bits, ty = .int .isize false ∧
      v = .scalar ⟨.isize, false, bits⟩ ∧ checkValV2 v ty = true ∧
      HoldsSlice tys ls k bits.toNat
  | .idx k => ∃ bits n, ty = .int .isize false ∧
      v = .scalar ⟨.isize, false, bits⟩ ∧ checkValV2 v ty = true ∧
      HoldsSlice tys ls k n ∧ bits.toNat < n
  | .below i k => ∃ b bits n, ty = .bool ∧ v = .bool b ∧
      Trusted.MirSemantics.getElem? tys i = some (.int .isize false) ∧
      Trusted.MirSemantics.getElem? ls i =
        some (.immediate (some (.scalar ⟨.isize, false, bits⟩))) ∧
      HoldsSlice tys ls k n ∧ (b = true → bits.toNat < n)
  | .raw k => ∃ mu w s p len, ty = .rawPtr .shared (.slice (.int w s)) ∧
      v = .slicePtr p len ∧ checkValV2 v ty = true ∧
      Trusted.MirSemantics.getElem? tys k =
        some (.ref mu (.slice (.int w s))) ∧
      Trusted.MirSemantics.getElem? ls k =
        some (.immediate (some (.slicePtr p len)))

/-- `v`, of declared type `ty`, is described by `a`. Locals have types `tys`
and slots `ls`; references point into the snapshot `B`. -/
@[expose] def AVOk (W : WriteSet) (B : MemoryState) (tys : List MirTy)
    (ls : List LocalSlot) : MirTy → AV → Val → Prop
  | ty, .any, v => ValOk B W ty v
  | ty, .apart, v => ValOk B W ty v ∧ Apart W ty v
  | ty, .table lo hi n, v => ValOk B W ty v ∧ Table W B lo hi ty v n
  | ty, .tag j i, v => ValOk B W ty v ∧ Tagged B j i ty v
  | ty, .range lo hi, v => ∃ w bits, ty = .int w false ∧
      v = .scalar ⟨w, false, bits⟩ ∧ checkValV2 v ty = true ∧
      lo ≤ bits.toNat ∧ bits.toNat ≤ hi
  | ty, .bool b, v => ty = .bool ∧ v = .bool b
  | ty, .test k tlo thi flo fhi, v => ty = .bool ∧ ∃ b w bits,
      v = .bool b ∧
      Trusted.MirSemantics.getElem? tys k = some (.int w false) ∧
      Trusted.MirSemantics.getElem? ls k =
        some (.immediate (some (.scalar ⟨w, false, bits⟩))) ∧
      (b = true → tlo ≤ bits.toNat ∧ bits.toNat ≤ thi) ∧
      (b = false → flo ≤ bits.toNat ∧ bits.toNat ≤ fhi)
  | ty, .variant i, v => ValOk B W ty v ∧ variantOf v = some i
  | ty, .discr k, v => ty = .int .isize true ∧ ∃ t o i,
      Trusted.MirSemantics.getElem? tys k = some (.option t) ∧
      Trusted.MirSemantics.getElem? ls k =
        some (.immediate (some (.optionVal o))) ∧
      variantOf (.optionVal o) = some i ∧
      v = .scalar ⟨.isize, true, BitVec.ofNat 128 i⟩
  | ty, .discrAt k j n, v => ty = .int .isize true ∧ ∃ tk r i,
      Trusted.MirSemantics.getElem? tys k = some tk ∧
      Trusted.MirSemantics.getElem? ls k = some (.immediate (some r)) ∧
      ValOk B W tk r ∧ Tagged B j i tk r ∧ i < n ∧ i < 256 ∧
      v = .scalar ⟨.isize, true, BitVec.ofNat 128 i⟩
  | ty, .own k, v => ∃ mu pt aid, ty = .ref mu pt ∧ isBorrowable pt = true ∧
      Trusted.MirSemantics.getElem? tys k = some pt ∧
      Trusted.MirSemantics.getElem? ls k = some (.indirect ⟨aid, 0⟩) ∧
      v = .ptr ⟨some aid, 0, .isize⟩
  | ty, .ownSlice k n, v => ∃ mu e aid, ty = .ref mu (.slice e) ∧
      isBorrowable (.array e n) = true ∧
      Trusted.MirSemantics.getElem? tys k = some (.array e n) ∧
      Trusted.MirSemantics.getElem? ls k = some (.indirect ⟨aid, 0⟩) ∧
      v = .slicePtr ⟨some aid, 0, .isize⟩ (UInt64.ofNat n)
  | ty, .pair a b, v => ∃ t1 t2 v1 v2, ty = .tuple [t1, t2] ∧
      v = .tuple [v1, v2] ∧ AVOk W B tys ls t1 a v1 ∧ AVOk W B tys ls t2 b v2
  | ty, .rel r, v => RelOk tys ls ty v r

/-- The description does not refer to another local. -/
@[expose] def AV.isSimple : AV → Bool
  | .any | .apart | .table _ _ _ | .tag _ _ | .range _ _ | .bool _
  | .variant _ => true
  | _ => false

/-- Forget what `r` says about local `j`. -/
@[expose] noncomputable def Rel.forget (j : LocalId) : Rel → Option AV
  | .len k => if Nat.beq k j then some .any else some (.rel (.len k))
  | .idx k => if Nat.beq k j then some .any else some (.rel (.idx k))
  | .below i k =>
    if Nat.beq i j || Nat.beq k j then some .any
    else some (.rel (.below i k))
  | .raw k => if Nat.beq k j then none else some (.rel (.raw k))

/-- Forget what `a` says about local `k`. `none` means that the value refers to
the memory of `k`, so nothing may be claimed once that memory changes hands. -/
@[expose] noncomputable def AV.forget (k : LocalId) : AV → Option AV
  | .test j tlo thi flo fhi =>
    if Nat.beq j k then some .any else some (.test j tlo thi flo fhi)
  | .discr j => if Nat.beq j k then some .any else some (.discr j)
  | .discrAt j e n =>
    if Nat.beq j k then some .any else some (.discrAt j e n)
  | .own j => if Nat.beq j k then none else some (.own j)
  | .ownSlice j n => if Nat.beq j k then none else some (.ownSlice j n)
  | .pair a b =>
    match a.forget k with
    | none => none
    | some a' =>
      match b.forget k with
      | none => none
      | some b' => some (.pair a' b')
  | .rel r => r.forget k
  | .any => some .any
  | .apart => some .apart
  | .table lo hi n => some (.table lo hi n)
  | .tag j i => some (.tag j i)
  | .range lo hi => some (.range lo hi)
  | .bool b => some (.bool b)
  | .variant i => some (.variant i)

/-- Forget what a slot says about local `k`. Every case returns a constructor,
so that the kernel does not evaluate chains of `forget` again and again. -/
@[expose] noncomputable def AS.forget (k : LocalId) : AS → AS
  | .val a =>
    match a.forget k with
    | some a' => .val a'
    | none => .raw
  | .dead => .dead
  | .raw => .raw
  | .junk => .junk
  | .cell a => .cell a
  | .either a => .either a
  | .part a b => .part a b

theorem AS.forget_val (k : LocalId) (a : AV) :
    AS.forget k (.val a) =
      match a.forget k with
      | some a' => .val a'
      | none => .raw := rfl

/-- Replace entry `k`. -/
@[expose] def setAt : Nat → AS → List AS → List AS
  | _, _, [] => []
  | 0, s, _ :: xs => s :: xs
  | k + 1, s, x :: xs => x :: setAt k s xs

/-- Set the slot of local `k`, and forget what other slots say about it. -/
@[expose] noncomputable def setSlot (k : LocalId) (s : AS) (st : List AS) :
    List AS :=
  setAt k s (st.map (AS.forget k))

theorem getElem?_setAt_same :
    ∀ {xs : List AS} {k : Nat} {old : AS} (s : AS),
      Trusted.MirSemantics.getElem? xs k = some old →
      Trusted.MirSemantics.getElem? (setAt k s xs) k = some s
  | [], _, _, _, h => by injection h
  | _ :: _, 0, _, _, _ => rfl
  | _ :: xs, k + 1, _, s, h => getElem?_setAt_same (xs := xs) (k := k) s h

theorem getElem?_setAt_other (s : AS) :
    ∀ (xs : List AS) {k j : Nat}, j ≠ k →
      Trusted.MirSemantics.getElem? (setAt k s xs) j =
        Trusted.MirSemantics.getElem? xs j
  | [], 0, _, _ => rfl
  | [], _ + 1, _, _ => rfl
  | _ :: _, 0, 0, h => absurd rfl h
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: xs, k + 1, j + 1, h =>
    getElem?_setAt_other s xs (k := k) (j := j)
      (fun he => h (congrArg Nat.succ he))

/-- Entry `j ≠ k` after `setSlot k`. -/
theorem getElem?_setSlot_other {k j : LocalId} (s : AS) (st : List AS)
    (h : j ≠ k) :
    Trusted.MirSemantics.getElem? (setSlot k s st) j =
      (Trusted.MirSemantics.getElem? st j).map (AS.forget k) := by
  unfold setSlot
  rw [getElem?_setAt_other s _ h, getElem?_map]

theorem getElem?_setSlot_same {k : LocalId} {s old : AS} {st : List AS}
    (h : Trusted.MirSemantics.getElem? st k = some old) :
    Trusted.MirSemantics.getElem? (setSlot k s st) k = some s := by
  unfold setSlot
  refine getElem?_setAt_same (old := AS.forget k old) s ?_
  rw [getElem?_map, h]
  rfl

/-! ## Slots and frames -/

/-- What a component of a pair holds: a valid value, if it is `left`. -/
@[expose] def PartOk (W : WriteSet) (B : MemoryState) (ty : MirTy)
    (left : Bool) (o : Option Val) : Prop :=
  left = true → ∃ v, o = some v ∧ ValOk B W ty v

/-- Slot `sl` of a local of type `ty` is described by `s`. -/
@[expose] def SlotOk (W : WriteSet) (B : MemoryState) (tys : List MirTy)
    (ls : List LocalSlot) (m : MemoryState) (ty : MirTy) :
    AS → LocalSlot → Prop
  | .dead, sl => sl = .dead
  | .raw, sl => ∃ o, sl = .immediate o
  | .junk, sl => ∀ mp, sl ≠ .indirect mp
  | .val a, sl => ∃ v, sl = .immediate (some v) ∧ AVOk W B tys ls ty a v
  | .cell a, sl => a.isSimple = true ∧ ∃ aid al lay v,
      sl = .indirect ⟨aid, 0⟩ ∧ look m aid = some al ∧ al.live = true ∧
      al.mutability = .mut ∧ layoutOfTyV2 ty = some lay ∧
      al.alignLog2 = lay.alignLog2 ∧ al.bytes.length = lay.size ∧
      decodeValV2 profileV2TargetEndian ty al.bytes = .ok (some v) ∧
      AVOk W B tys ls ty a v
  | .either a, sl => a.isSimple = true ∧
      ((∃ v, sl = .immediate (some v) ∧ AVOk W B tys ls ty a v) ∨
        ∃ aid al lay v,
          sl = .indirect ⟨aid, 0⟩ ∧ look m aid = some al ∧ al.live = true ∧
          al.mutability = .mut ∧ layoutOfTyV2 ty = some lay ∧
          al.alignLog2 = lay.alignLog2 ∧ al.bytes.length = lay.size ∧
          decodeValV2 profileV2TargetEndian ty al.bytes = .ok (some v) ∧
          AVOk W B tys ls ty a v)
  | .part a b, sl => ∃ t1 t2 o1 o2, ty = .option (.tuple [t1, t2]) ∧
      sl = .partialTuple [o1, o2] ∧ PartOk W B t1 a o1 ∧ PartOk W B t2 b o2

/-- The locals `ls` and memory `m` of a frame are described by `st`. The frame
started from the snapshot `B` and may overwrite the positions `W` of it. -/
structure FrameOk (W : WriteSet) (B : MemoryState) (tys : List MirTy)
    (st : List AS) (ls : List LocalSlot) (m : MemoryState) : Prop where
  /-- The snapshot survives. -/
  ext : MemExt W B m
  /-- Memory is well formed. -/
  wf : MemWf m
  /-- Writable positions belong to the snapshot. -/
  wdom : ∀ aid i, W aid i → ∃ a, look B aid = some a
  /-- Every local is described. -/
  slots : ∀ k ty, Trusted.MirSemantics.getElem? tys k = some ty →
    ∃ s sl, Trusted.MirSemantics.getElem? st k = some s ∧
      Trusted.MirSemantics.getElem? ls k = some sl ∧
      SlotOk W B tys ls m ty s sl
  /-- Every slot belongs to a declared local. -/
  len : ls.length = tys.length
  /-- Memory of the frame's locals is separate from the snapshot. -/
  fresh : ∀ k aid o, Trusted.MirSemantics.getElem? ls k =
    some (.indirect ⟨aid, o⟩) → look B aid = none
  /-- Different locals have different memory. -/
  apart : ∀ j k aid o o', Trusted.MirSemantics.getElem? ls j =
      some (.indirect ⟨aid, o⟩) →
    Trusted.MirSemantics.getElem? ls k = some (.indirect ⟨aid, o'⟩) → j = k

theorem discr_check {i : Nat} (h : i < 256) :
    checkValV2 (.scalar ⟨.isize, true, BitVec.ofNat 128 i⟩)
      (.int .isize true) = true :=
  int_check_scalar
    (truncateBits_ofNat_of_lt .isize (Nat.lt_of_lt_of_le h (by decide)))

theorem variant_scalar_check {i : Nat} (h : i = 0 ∨ i = 1) :
    checkValV2 (.scalar ⟨.isize, true, BitVec.ofNat 128 i⟩)
      (.int .isize true) = true := by
  induction h with
  | inl h => subst h; decide
  | inr h => subst h; decide

theorem HoldsSlice.keep {tys : List MirTy} {ls ls' : List LocalSlot}
    {j k : LocalId} {n : Nat}
    (hls : ∀ i, i ≠ k → Trusted.MirSemantics.getElem? ls' i =
      Trusted.MirSemantics.getElem? ls i)
    (hb : Nat.beq j k = false) (h : HoldsSlice tys ls j n) :
    HoldsSlice tys ls' j n := by
  exact match h with
  | ⟨mu, w, s, p, len, ht, hl, hn⟩ => by
    exact ⟨mu, w, s, p, len, ht, (hls j (fun he => by
      rw [he, nat_beq_refl] at hb
      injection hb)).trans hl, hn⟩

/-- `AVOk.forget` for the values of a bounds check. -/
theorem RelOk.forget {W : WriteSet} {B : MemoryState} {tys : List MirTy}
    {ls ls' : List LocalSlot} {k : LocalId} {r : Rel} {a' : AV} {ty : MirTy}
    {v : Val}
    (hls : ∀ j, j ≠ k → Trusted.MirSemantics.getElem? ls' j =
      Trusted.MirSemantics.getElem? ls j)
    (h : RelOk tys ls ty v r) (hf : r.forget k = some a') :
    AVOk W B tys ls' ty a' v := by
  have hKeep : ∀ {j : LocalId}, Nat.beq j k = false →
      Trusted.MirSemantics.getElem? ls' j =
        Trusted.MirSemantics.getElem? ls j := fun {j} hb =>
    hls j (fun he => by rw [he, nat_beq_refl] at hb; injection hb)
  cases r with
  | len j =>
    exact match h with
    | ⟨bits, ht, hv, hc, hS⟩ => by
      unfold Rel.forget at hf
      dsimp only at hf
      cases hb : Nat.beq j k with
      | true =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        subst ht
        exact .plain rfl hc
      | false =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        exact ⟨bits, ht, hv, hc, hS.keep hls hb⟩
  | idx j =>
    exact match h with
    | ⟨bits, n, ht, hv, hc, hS, hLt⟩ => by
      unfold Rel.forget at hf
      dsimp only at hf
      cases hb : Nat.beq j k with
      | true =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        subst ht
        exact .plain rfl hc
      | false =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        exact ⟨bits, n, ht, hv, hc, hS.keep hls hb, hLt⟩
  | below i j =>
    exact match h with
    | ⟨b, bits, n, ht, hv, hti, hli, hS, hLt⟩ => by
      unfold Rel.forget at hf
      dsimp only at hf
      cases hb : (Nat.beq i k || Nat.beq j k) with
      | true =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        subst ht
        subst hv
        exact .plain rfl rfl
      | false =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        have h2 := (bool_or_eq_false_iff _ _).mp hb
        exact ⟨b, bits, n, ht, hv, hti, (hKeep h2.1).trans hli,
          hS.keep hls h2.2, hLt⟩
  | raw j =>
    exact match h with
    | ⟨mu, w, s, p, len, ht, hv, hc, htj, hlj⟩ => by
      unfold Rel.forget at hf
      dsimp only at hf
      cases hb : Nat.beq j k with
      | true => rw [hb] at hf; injection hf
      | false =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        exact ⟨mu, w, s, p, len, ht, hv, hc, htj, (hKeep hb).trans hlj⟩

/-- Forgetting a local is sound once only that local changed. -/
theorem AVOk.forget {W : WriteSet} {B : MemoryState} {tys : List MirTy}
    {ls ls' : List LocalSlot} {k : LocalId}
    (hls : ∀ j, j ≠ k → Trusted.MirSemantics.getElem? ls' j =
      Trusted.MirSemantics.getElem? ls j) :
    ∀ {a a' : AV} {ty : MirTy} {v : Val}, AVOk W B tys ls ty a v →
      a.forget k = some a' → AVOk W B tys ls' ty a' v
  | .any, a', ty, v, h, hf => by
    injection hf with hf
    subst hf
    exact h
  | .apart, a', ty, v, h, hf => by
    injection hf with hf
    subst hf
    exact h
  | .table _ _ _, a', ty, v, h, hf => by
    injection hf with hf
    subst hf
    exact h
  | .tag _ _, a', ty, v, h, hf => by
    injection hf with hf
    subst hf
    exact h
  | .range lo hi, a', ty, v, h, hf => by
    injection hf with hf
    subst hf
    exact h
  | .bool b, a', ty, v, h, hf => by
    injection hf with hf
    subst hf
    exact h
  | .variant i, a', ty, v, h, hf => by
    injection hf with hf
    subst hf
    exact h
  | .test j tlo thi flo fhi, a', ty, v, h, hf => by
    exact match h with
    | ⟨hty, b, w, bits, hv, ht, hl, h1, h2⟩ => by
      unfold AV.forget at hf
      cases hb : Nat.beq j k with
      | true =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        subst hty
        subst hv
        exact .plain rfl rfl
      | false =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        have hne : j ≠ k := fun he => by
          rw [he, nat_beq_refl] at hb
          injection hb
        exact ⟨hty, b, w, bits, hv, ht, (hls j hne).trans hl, h1, h2⟩
  | .discr j, a', ty, v, h, hf => by
    exact match h with
    | ⟨hty, t, o, i, ht, hl, hi, hv⟩ => by
      unfold AV.forget at hf
      cases hb : Nat.beq j k with
      | true =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        subst hty
        subst hv
        refine .plain rfl (variant_scalar_check ?_)
        cases o with
        | none => injection hi with hi; exact .inl hi.symm
        | some x => injection hi with hi; exact .inr hi.symm
      | false =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        have hne : j ≠ k := fun he => by
          rw [he, nat_beq_refl] at hb
          injection hb
        exact ⟨hty, t, o, i, ht, (hls j hne).trans hl, hi, hv⟩
  | .discrAt j e n, a', ty, v, h, hf => by
    exact match h with
    | ⟨hty, tk, r, i, ht, hl, hr, hg, hn, hi, hv⟩ => by
      unfold AV.forget at hf
      cases hb : Nat.beq j k with
      | true =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        subst hty
        subst hv
        exact .plain rfl (discr_check hi)
      | false =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        have hne : j ≠ k := fun he => by
          rw [he, nat_beq_refl] at hb
          injection hb
        exact ⟨hty, tk, r, i, ht, (hls j hne).trans hl, hr, hg, hn, hi, hv⟩
  | .own j, a', ty, v, h, hf => by
    exact match h with
    | ⟨mu, pt, aid, hty, hB, ht, hl, hv⟩ => by
      unfold AV.forget at hf
      cases hb : Nat.beq j k with
      | true => rw [hb] at hf; injection hf
      | false =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        have hne : j ≠ k := fun he => by
          rw [he, nat_beq_refl] at hb
          injection hb
        exact ⟨mu, pt, aid, hty, hB, ht, (hls j hne).trans hl, hv⟩
  | .ownSlice j n, a', ty, v, h, hf => by
    exact match h with
    | ⟨mu, e, aid, hty, hB, ht, hl, hv⟩ => by
      unfold AV.forget at hf
      cases hb : Nat.beq j k with
      | true => rw [hb] at hf; injection hf
      | false =>
        rw [hb] at hf
        injection hf with hf
        subst hf
        have hne : j ≠ k := fun he => by
          rw [he, nat_beq_refl] at hb
          injection hb
        exact ⟨mu, e, aid, hty, hB, ht, (hls j hne).trans hl, hv⟩
  | .pair a b, c, ty, v, h, hf => by
    exact match h with
    | ⟨t1, t2, v1, v2, hty, hv, ha, hb⟩ => by
      unfold AV.forget at hf
      cases h1 : a.forget k with
      | none => rw [h1] at hf; injection hf
      | some a' =>
        rw [h1] at hf
        cases h2 : b.forget k with
        | none => rw [h2] at hf; injection hf
        | some b' =>
          rw [h2] at hf
          injection hf with hf
          subst hf
          exact ⟨t1, t2, v1, v2, hty, hv, AVOk.forget hls ha h1,
            AVOk.forget hls hb h2⟩
  | .rel _, _, _, _, h, hf => RelOk.forget hls h hf

/-- A simple description does not depend on the locals. -/
theorem AVOk.simple {W : WriteSet} {B : MemoryState} {tys : List MirTy}
    {ls ls' : List LocalSlot} {a : AV} {ty : MirTy} {v : Val}
    (hs : a.isSimple = true) (h : AVOk W B tys ls ty a v) :
    AVOk W B tys ls' ty a v := by
  cases a <;> first | exact h | injection hs

/-- How one step of a frame may change memory: not at all, or in one
allocation that only local `k` may refer to. -/
@[expose] def OwnUpd (B : MemoryState) (ls : List LocalSlot) (k : LocalId)
    (m m' : MemoryState) : Prop :=
  m' = m ∨ ∃ aid a', MemUpd m aid a' m' ∧ a'.bytes.length < isizeMaxBytes ∧
    look B aid = none ∧
    ∀ j o, j ≠ k → Trusted.MirSemantics.getElem? ls j ≠
      some (.indirect ⟨aid, o⟩)

theorem setElem?_self {α : Type} : ∀ {xs : List α} {k : Nat} {x : α},
    Trusted.MirSemantics.getElem? xs k = some x →
      Trusted.MirSemantics.setElem? xs k x = some xs
  | [], _, _, h => by injection h
  | y :: ys, 0, x, h => by
    injection h with h
    subst h
    rfl
  | y :: ys, k + 1, x, h => by
    unfold Trusted.MirSemantics.setElem?
    rw [setElem?_self (xs := ys) (k := k) h]

/-- One step that changes the slot of local `k`, and memory only as
`OwnUpd` allows. -/
theorem FrameOk.step {W : WriteSet} {B : MemoryState} {tys : List MirTy}
    {st : List AS} {ls ls' : List LocalSlot} {m m' : MemoryState}
    {k : LocalId} {ty : MirTy} {s : AS} {sl : LocalSlot}
    (h : FrameOk W B tys st ls m)
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hls : Trusted.MirSemantics.setElem? ls k sl = some ls')
    (hm : OwnUpd B ls k m m')
    (hsl : ∀ aid o, sl = .indirect ⟨aid, o⟩ → look B aid = none ∧
      ∀ j o', j ≠ k → Trusted.MirSemantics.getElem? ls j ≠
        some (.indirect ⟨aid, o'⟩))
    (hs : SlotOk W B tys ls' m' ty s sl) :
    FrameOk W B tys (setSlot k s st) ls' m' := by
  have hSet := setElem?_some hls
  refine ⟨?_, ?_, h.wdom, ?_, hSet.2.2.trans h.len, ?_, ?_⟩
  · cases hm with
    | inl he => subst he; exact h.ext
    | inr hu =>
      exact match hu with
      | ⟨aid, a', hu, _, hB, _⟩ => by exact h.ext.upd hu hB
  · cases hm with
    | inl he => subst he; exact h.wf
    | inr hu =>
      exact match hu with
      | ⟨aid, a', hu, hLen, _, _⟩ => by exact h.wf.upd hu hLen
  · intro j tyj htj
    cases Nat.decEq j k with
    | isTrue he =>
      subst he
      rw [hty] at htj
      injection htj with htj
      subst htj
      exact match h.slots j ty hty with
      | ⟨old, _, hst, _, _⟩ => by
        exact ⟨s, sl, getElem?_setSlot_same hst, hSet.1, hs⟩
    | isFalse hne =>
      exact match h.slots j tyj htj with
      | ⟨sj, slj, hst, hlj, hOk⟩ => by
        refine ⟨AS.forget k sj, slj, ?_, (hSet.2.1 j hne).trans hlj, ?_⟩
        · rw [getElem?_setSlot_other s st hne, hst]
          rfl
        · have hKeep : ∀ aid al, slj = .indirect ⟨aid, 0⟩ →
              look m aid = some al → look m' aid = some al := by
            intro aid al hv hal
            cases hm with
            | inl he => subst he; exact hal
            | inr hu =>
              exact match hu with
              | ⟨aid', a', hu, _, _, hNot⟩ => by
                rw [hu.other aid (fun he => by
                  subst he
                  exact hNot j 0 hne (hlj.trans (congrArg some hv)))]
                exact hal
          cases sj with
          | dead => exact hOk
          | raw => exact hOk
          | junk => exact hOk
          | part _ _ => exact hOk
          | val a =>
            exact match hOk with
            | ⟨v, hv, ha⟩ => by
              cases hf : a.forget k with
              | none =>
                rw [AS.forget_val, hf]
                exact ⟨some v, hv⟩
              | some a' =>
                rw [AS.forget_val, hf]
                exact ⟨v, hv, ha.forget hSet.2.1 hf⟩
          | cell a =>
            exact match hOk with
            | ⟨hSimple, aid, al, lay, v, hv, hal, h1, h2, h3, h4, h5, h6,
                h7⟩ => by
              exact ⟨hSimple, aid, al, lay, v, hv, hKeep aid al hv hal, h1, h2,
                h3, h4, h5, h6, h7.simple hSimple⟩
          | either a =>
            exact match hOk with
            | ⟨hSimple, .inl ⟨v, hv, ha⟩⟩ => by
              exact ⟨hSimple, .inl ⟨v, hv, ha.simple hSimple⟩⟩
            | ⟨hSimple, .inr ⟨aid, al, lay, v, hv, hal, h1, h2, h3, h4, h5, h6,
                h7⟩⟩ => by
              exact ⟨hSimple, .inr ⟨aid, al, lay, v, hv, hKeep aid al hv hal,
                h1, h2, h3, h4, h5, h6, h7.simple hSimple⟩⟩
  · intro j aid o hj
    cases Nat.decEq j k with
    | isTrue he =>
      subst he
      rw [hSet.1] at hj
      injection hj with hj
      exact (hsl aid o hj).1
    | isFalse hne =>
      rw [hSet.2.1 j hne] at hj
      exact h.fresh j aid o hj
  · intro i j aid o o' hi hj
    cases Nat.decEq i k with
    | isTrue hik =>
      cases Nat.decEq j k with
      | isTrue hjk => exact hik.trans hjk.symm
      | isFalse hjk =>
        rw [hik, hSet.1] at hi
        injection hi with hi
        rw [hSet.2.1 j hjk] at hj
        exact absurd hj ((hsl aid o hi).2 j o' hjk)
    | isFalse hik =>
      rw [hSet.2.1 i hik] at hi
      cases Nat.decEq j k with
      | isTrue hjk =>
        rw [hjk, hSet.1] at hj
        injection hj with hj
        exact absurd hi ((hsl aid o' hj).2 i o hik)
      | isFalse hjk =>
        rw [hSet.2.1 j hjk] at hj
        exact h.apart i j aid o o' hi hj

/-- A slot keeps its description while its own memory is unchanged. -/
theorem SlotOk.keep {W : WriteSet} {B : MemoryState} {tys : List MirTy}
    {ls : List LocalSlot} {m m' : MemoryState} {ty : MirTy} {s : AS}
    {sl : LocalSlot} (hKeep : ∀ aid al, sl = .indirect ⟨aid, 0⟩ →
      look m aid = some al → look m' aid = some al)
    (h : SlotOk W B tys ls m ty s sl) : SlotOk W B tys ls m' ty s sl := by
  cases s with
  | cell a =>
    exact match h with
    | ⟨h1, aid, al, lay, v, hsl, hal, hRest⟩ => by
      exact ⟨h1, aid, al, lay, v, hsl, hKeep aid al hsl hal, hRest⟩
  | either a =>
    exact match h with
    | ⟨h1, .inl h2⟩ => by exact ⟨h1, .inl h2⟩
    | ⟨h1, .inr ⟨aid, al, lay, v, hsl, hal, hRest⟩⟩ => by
      exact ⟨h1, .inr ⟨aid, al, lay, v, hsl, hKeep aid al hsl hal, hRest⟩⟩
  | _ => exact h

/-- A slot that may be in memory is described by one of the two cases. -/
theorem SlotOk.split {W : WriteSet} {B : MemoryState} {tys : List MirTy}
    {ls : List LocalSlot} {m : MemoryState} {ty : MirTy} {a : AV}
    {sl : LocalSlot} (h : SlotOk W B tys ls m ty (.either a) sl) :
    SlotOk W B tys ls m ty (.val a) sl ∨ SlotOk W B tys ls m ty (.cell a) sl :=
  match h with
  | ⟨_, .inl h⟩ => .inl h
  | ⟨hs, .inr h⟩ => .inr ⟨hs, h⟩

end Anneal.AutoV2
