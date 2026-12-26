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
public import Anneal.AutoV2.Memory

public section

/-!
# Memory with and without the locals of one side
(`Anneal.EquivV2.Direct.Memory`)

If the original moves a local into memory and the other body does not, then the
original has more allocations. A reference to a constant also allocates memory,
which nothing changes. `Mems` says that all other allocations are the same.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- The allocations have increasing numbers from `lo` on, below `hi`. -/
@[expose] def Rising (hi : Nat) : Nat → List Allocation → Prop
  | lo, [] => lo ≤ hi
  | lo, a :: xs => lo ≤ a.allocId ∧ Rising hi (a.allocId + 1) xs

/-- Allocations of constants with numbers from `lo` on, below `hi`, that are not
in `xs`. -/
@[expose] def Consts (hi lo : Nat) (ys xs : List Allocation) : Prop :=
  ∀ a, a ∈ ys → a.mutability = .shared ∧ lo ≤ a.allocId ∧ a.allocId < hi ∧
    ∀ b, b ∈ xs → b.allocId ≠ a.allocId

/-- `m` is `m'` with more allocations: constants in front, and others at the
end. The live ones among these are in `Own`. -/
structure Mems (Own : AllocId → Prop) (m m' : MemoryState) : Prop where
  low : ∀ {i : AllocId} {a : Allocation}, look m' i = some a →
    i < m'.nextAllocId
  split : ∃ ys xs, m.allocations = ys ++ (m'.allocations ++ xs) ∧
    Rising m.nextAllocId m'.nextAllocId xs ∧
      (∀ a, a ∈ xs → a.live = true → Own a.allocId) ∧
        Consts m.nextAllocId m'.nextAllocId ys xs

theorem find_append (i : AllocId) (ys : List Allocation) :
    ∀ xs : List Allocation, findAllocation i (xs ++ ys) =
      match findAllocation i xs with
      | some a => some a
      | none => findAllocation i ys
  | [] => rfl
  | x :: xs => by
    change findAllocation i (x :: (xs ++ ys)) = _
    rw [findAllocation_cons, findAllocation_cons, find_append i ys xs]
    cases Nat.beq x.allocId i <;> rfl

theorem replace_cons (a' x : Allocation) (xs : List Allocation) :
    replaceAllocation a' (x :: xs) =
      if Nat.beq x.allocId a'.allocId then a' :: xs
      else x :: replaceAllocation a' xs := rfl

theorem replace_found (a' : Allocation) (ys : List Allocation) :
    ∀ {xs : List Allocation} {a : Allocation},
      findAllocation a'.allocId xs = some a →
        replaceAllocation a' (xs ++ ys) = replaceAllocation a' xs ++ ys
  | [], _, h => by injection h
  | x :: xs, a, h => by
    rw [findAllocation_cons] at h
    change replaceAllocation a' (x :: (xs ++ ys)) = _
    rw [replace_cons, replace_cons]
    cases hb : Nat.beq x.allocId a'.allocId with
    | true => rfl
    | false =>
      rw [hb] at h
      exact congrArg (List.cons x) (replace_found a' ys h)

theorem replace_new (a' : Allocation) (ys : List Allocation) :
    ∀ {xs : List Allocation}, findAllocation a'.allocId xs = none →
      replaceAllocation a' (xs ++ ys) = xs ++ replaceAllocation a' ys
  | [], _ => rfl
  | x :: xs, h => by
    rw [findAllocation_cons] at h
    change replaceAllocation a' (x :: (xs ++ ys)) = _
    rw [replace_cons]
    cases hb : Nat.beq x.allocId a'.allocId with
    | true => rw [hb] at h; injection h
    | false =>
      rw [hb] at h
      exact congrArg (List.cons x) (replace_new a' ys h)

theorem Rising.le {hi : Nat} : ∀ {lo : Nat} {xs : List Allocation},
    Rising hi lo xs → lo ≤ hi
  | _, [], h => h
  | _, _ :: _, h => Nat.le_trans (Nat.le_trans h.1 (Nat.le_succ _)) h.2.le

theorem Rising.weaken {hi : Nat} : ∀ {lo lo' : Nat} {xs : List Allocation},
    lo' ≤ lo → Rising hi lo xs → Rising hi lo' xs
  | _, _, [], hl, h => Nat.le_trans hl h
  | _, _, _ :: _, hl, h => ⟨Nat.le_trans hl h.1, h.2⟩

/-- No allocation has a lower number. -/
theorem Rising.find_lt {hi : Nat} {i : AllocId} :
    ∀ {lo : Nat} {xs : List Allocation}, Rising hi lo xs → i < lo →
      findAllocation i xs = none
  | _, [], _, _ => rfl
  | lo, x :: xs, h, hi => by
    have hx : i < x.allocId := Nat.lt_of_lt_of_le hi h.1
    rw [findAllocation_cons]
    cases hb : Nat.beq x.allocId i with
    | true =>
      rw [nat_eq_of_beq hb] at hx
      exact absurd hx (Nat.lt_irrefl _)
    | false => exact Rising.find_lt h.2 (Nat.lt_succ_of_lt hx)

theorem Rising.mem {hi : Nat} {a : Allocation} :
    ∀ {lo : Nat} {xs : List Allocation}, Rising hi lo xs → a ∈ xs →
      lo ≤ a.allocId ∧ a.allocId < hi
  | _, [], _, ha => by cases ha
  | lo, x :: xs, h, ha => by
    cases ha with
    | head => exact ⟨h.1, Nat.lt_of_succ_le h.2.le⟩
    | tail _ ha =>
      exact match h.2.mem ha with
      | ⟨h1, h2⟩ =>
        ⟨Nat.le_trans h.1 (Nat.le_trans (Nat.le_succ _) h1), h2⟩

theorem Rising.find_mem {i : AllocId} : ∀ {xs : List Allocation}
    {a : Allocation}, findAllocation i xs = some a → a ∈ xs
  | [], _, h => by injection h
  | x :: xs, a, h => by
    rw [findAllocation_cons] at h
    cases hb : Nat.beq x.allocId i with
    | true => rw [hb] at h; injection h with h; subst h; exact .head _
    | false => rw [hb] at h; exact .tail _ (Rising.find_mem h)

theorem Rising.append {hi : Nat} {a : Allocation} (ha : a.allocId = hi) :
    ∀ {lo : Nat} {xs : List Allocation}, Rising hi lo xs →
      Rising (hi + 1) lo (xs ++ [a])
  | _, [], h => ⟨ha ▸ h, by rw [ha]; exact Nat.le_refl _⟩
  | _, _ :: _, h => ⟨h.1, h.2.append ha⟩

/-- Replacing an allocation keeps the order, and changes no other one. -/
theorem Rising.replace {hi : Nat} {a' : Allocation} :
    ∀ {lo : Nat} {xs : List Allocation}, Rising hi lo xs →
      Rising hi lo (replaceAllocation a' xs) ∧
        ∀ a, a ∈ replaceAllocation a' xs →
          a = a' ∨ a ∈ xs ∧ a.allocId ≠ a'.allocId
  | _, [], h => ⟨h, fun _ ha => by cases ha⟩
  | lo, x :: xs, h => by
    rw [replace_cons]
    cases hb : Nat.beq x.allocId a'.allocId with
    | true =>
      have hx := nat_eq_of_beq hb
      refine ⟨⟨hx ▸ h.1, hx ▸ h.2⟩, fun a ha => ?_⟩
      cases ha with
      | head => exact .inl rfl
      | tail _ ha =>
        refine .inr ⟨.tail _ ha, fun hc => ?_⟩
        have h1 := (h.2.mem ha).1
        rw [hc, hx] at h1
        exact absurd h1 (Nat.not_succ_le_self _)
    | false =>
      exact match h.2.replace (a' := a') with
      | ⟨h1, h2⟩ => by
        refine ⟨⟨h.1, h1⟩, fun a ha => ?_⟩
        cases ha with
        | head =>
          refine .inr ⟨.head _, fun hc => ?_⟩
          rw [hc, nat_beq_refl] at hb
          injection hb
        | tail _ ha =>
          exact match h2 a ha with
          | .inl h3 => .inl h3
          | .inr ⟨h3, h4⟩ => .inr ⟨.tail _ h3, h4⟩

theorem Rising.higher {hi hi' : Nat} (hl : hi ≤ hi') : ∀ {lo : Nat}
    {xs : List Allocation}, Rising hi lo xs → Rising hi' lo xs
  | _, [], h => Nat.le_trans h hl
  | _, _ :: _, h => ⟨h.1, h.2.higher hl⟩

theorem find_skip {i : AllocId} {zs : List Allocation} :
    ∀ {ys : List Allocation}, (∀ a, a ∈ ys → a.allocId ≠ i) →
      findAllocation i (ys ++ zs) = findAllocation i zs
  | [], _ => rfl
  | y :: ys, h => by
    change findAllocation i (y :: (ys ++ zs)) = _
    rw [findAllocation_cons, find_skip fun a ha => h a (.tail _ ha)]
    cases hb : Nat.beq y.allocId i with
    | true => exact absurd (nat_eq_of_beq hb) (h y (.head _))
    | false => rfl

theorem replace_skip {a' : Allocation} {zs : List Allocation} :
    ∀ {ys : List Allocation}, (∀ a, a ∈ ys → a.allocId ≠ a'.allocId) →
      replaceAllocation a' (ys ++ zs) = ys ++ replaceAllocation a' zs
  | [], _ => rfl
  | y :: ys, h => by
    change replaceAllocation a' (y :: (ys ++ zs)) = _
    rw [replace_cons, replace_skip fun a ha => h a (.tail _ ha)]
    cases hb : Nat.beq y.allocId a'.allocId with
    | true => exact absurd (nat_eq_of_beq hb) (h y (.head _))
    | false => rfl

/-- What is found is in the first list, or the first list does not have its
number. -/
theorem find_split {i : AllocId} {a : Allocation} {zs : List Allocation} :
    ∀ {ys : List Allocation}, findAllocation i (ys ++ zs) = some a →
      a ∈ ys ∨ (∀ b, b ∈ ys → b.allocId ≠ i) ∧ findAllocation i zs = some a
  | [], h => .inr ⟨fun _ hb => (by cases hb), h⟩
  | y :: ys, h => by
    have h : findAllocation i (y :: (ys ++ zs)) = some a := h
    rw [findAllocation_cons] at h
    cases hb : Nat.beq y.allocId i with
    | true => rw [hb] at h; injection h with h; subst h; exact .inl (.head _)
    | false =>
      rw [hb] at h
      exact match find_split h with
      | .inl h => .inl (.tail _ h)
      | .inr ⟨h1, h2⟩ => by
        refine .inr ⟨fun b h => ?_, h2⟩
        cases h with
        | head =>
          intro hE
          rw [hE, nat_beq_refl] at hb
          injection hb
        | tail _ h => exact h1 b h

/-- What a write to memory did. -/
theorem writeBytes_inv {m m₁ : MemoryState} {pl : MemPlace} {al : Nat}
    {bs : List AllocByte} (h : writeBytes m pl al bs = .ok m₁) :
    ∃ a, look m pl.allocId = some a ∧
      ((bs.length = 0 ∧ m₁ = m) ∨
        bs.length ≠ 0 ∧ a.live = true ∧ a.mutability = .mut ∧
          pl.offset + bs.length ≤ a.bytes.length ∧
          m₁ = { m with allocations :=
            replaceAllocation (splice a pl.offset bs) m.allocations }) := by
  unfold writeBytes at h
  cases ha : findAllocation pl.allocId m.allocations with
  | none => rw [ha] at h; injection h
  | some a =>
    rw [ha] at h
    dsimp only at h
    refine ⟨a, ha, ?_⟩
    cases h0 : Nat.beq bs.length 0 with
    | true =>
      rw [h0] at h
      cases h1 : !isAligned a pl.offset al with
      | true => rw [h1] at h; injection h
      | false =>
        rw [h1] at h
        injection h with h
        exact .inl ⟨nat_eq_of_beq h0, h.symm⟩
    | false =>
      rw [h0] at h
      cases h1 : (!a.live || !isInBounds a pl.offset bs.length ||
          !isAligned a pl.offset al) with
      | true => rw [h1] at h; injection h
      | false =>
        rw [h1] at h
        have h2 := bool_or_eq_false (bool_or_eq_false h1).1
        cases h3 : a.mutability with
        | shared => rw [h3] at h; injection h
        | «mut» =>
          rw [h3] at h
          injection h with h
          have hS : splice a pl.offset bs = ⟨a.allocId, a.alignLog2, .mut,
              a.bytes.take pl.offset ++ bs ++
                a.bytes.drop (pl.offset + bs.length), a.live⟩ := by
            unfold splice
            rw [h3]
          rw [← hS] at h
          refine .inr ⟨fun hc => ?_, bool_not_false_eq_true h2.1, rfl,
            Nat.le_of_ble_eq_true (bool_not_false_eq_true h2.2), h.symm⟩
          rw [hc] at h0
          injection h0

section
variable {Own : AllocId → Prop} {m m' : MemoryState}

theorem Consts.low {hi lo : Nat} {ys xs : List Allocation} {i : AllocId}
    (h : Consts hi lo ys xs) (hi : i < lo) :
    ∀ a, a ∈ ys → a.allocId ≠ i := fun a ha hE =>
  absurd (Nat.lt_of_lt_of_le hi (hE ▸ (h a ha).2.1)) (Nat.lt_irrefl _)

theorem Mems.next (h : Mems Own m m') : m'.nextAllocId ≤ m.nextAllocId :=
  match h.split with
  | ⟨_, _, _, h2, _⟩ => h2.le

/-- Every allocation of the other side is there. -/
theorem Mems.look_old (h : Mems Own m m') {i : AllocId} {a : Allocation}
    (ha : look m' i = some a) : look m i = some a := by
  exact match h.split with
  | ⟨ys, xs, h1, _, _, h4⟩ => by
    have hi := h.low ha
    unfold look at ha
    unfold look
    rw [h1, find_skip (h4.low hi), find_append, ha]

theorem Mems.look_below (h : Mems Own m m') {i : AllocId}
    (hi : i < m'.nextAllocId) : look m i = look m' i := by
  exact match h.split with
  | ⟨ys, xs, h1, h2, _, h4⟩ => by
    unfold look
    rw [h1, find_skip (h4.low hi), find_append, h2.find_lt hi]
    cases findAllocation i m'.allocations <;> rfl

/-- Memory `i` exists on one side only. -/
theorem Mems.look_new (h : Mems Own m m') {i : AllocId}
    (hi : m'.nextAllocId ≤ i) : look m' i = none := by
  cases ha : look m' i with
  | none => rfl
  | some a => exact absurd (Nat.lt_of_le_of_lt hi (h.low ha)) (Nat.lt_irrefl _)

theorem Mems.mono {Own' : AllocId → Prop} (h : Mems Own m m')
    (hO : ∀ {i : AllocId} {a : Allocation}, look m i = some a →
      a.live = true → m'.nextAllocId ≤ i → Own i → Own' i) :
    Mems Own' m m' := by
  exact match h.split with
  | ⟨ys, xs, h1, h2, h3, h4⟩ => by
    have hFind : ∀ {hi lo : Nat} {xs : List Allocation} {a : Allocation},
        Rising hi lo xs → a ∈ xs → findAllocation a.allocId xs = some a := by
      intro hi lo xs
      induction xs generalizing lo with
      | nil => intro a _ ha; cases ha
      | cons x xs ih =>
        intro a hR ha
        rw [findAllocation_cons]
        cases ha with
        | head => rw [nat_beq_refl]; rfl
        | tail _ ha =>
          cases hb : Nat.beq x.allocId a.allocId with
          | false => exact ih hR.2 ha
          | true =>
            have hx := (hR.2.mem ha).1
            rw [← nat_eq_of_beq hb] at hx
            exact absurd hx (Nat.not_succ_le_self _)
    refine ⟨h.low, ys, xs, h1, h2, fun a ha hL => ?_, h4⟩
    have hi := (h2.mem ha).1
    refine hO (a := a) ?_ hL hi (h3 a ha hL)
    have hN : findAllocation a.allocId m'.allocations = none := h.look_new hi
    unfold look
    rw [h1, find_skip fun b hb hE => (h4 b hb).2.2.2 a ha hE.symm,
      find_append, hN]
    exact hFind h2 ha

/-- A live allocation that only one side has is in `Own`, unless it is a
constant. -/
theorem Mems.owned (h : Mems Own m m') {i : AllocId} {a : Allocation}
    (hi : m'.nextAllocId ≤ i) (ha : look m i = some a) (hL : a.live = true)
    (hM : a.mutability = .mut) : Own i := by
  exact match h.split with
  | ⟨ys, xs, h1, h2, h3, h4⟩ => by
    have hN : findAllocation i m'.allocations = none := h.look_new hi
    unfold look at ha
    rw [h1] at ha
    exact match find_split ha with
    | .inl hc => by
      have hS := (h4 a hc).1
      rw [hM] at hS
      injection hS
    | .inr ⟨_, hF⟩ => by
      rw [find_append, hN] at hF
      have hO := h3 a (Rising.find_mem hF) hL
      rw [findAllocation_id hF] at hO
      exact hO

/-- Both sides replace the same allocation. -/
theorem Mems.replace_both (h : Mems Own m m') {i : AllocId} {a a' : Allocation}
    (ha : look m' i = some a) (hId : a'.allocId = i) :
    Mems Own { m with allocations := replaceAllocation a' m.allocations }
        { m' with allocations := replaceAllocation a' m'.allocations } ∧
      ∀ {j : AllocId}, j ≠ i →
        look { m with allocations := replaceAllocation a' m.allocations } j =
          look m j := by
  subst hId
  exact match h.split with
  | ⟨ys, xs, h1, h2, h3, h4⟩ => by
    refine ⟨⟨fun {j b} hb => ?_, ys, xs, ?_, h2, h3, h4⟩, fun hj =>
      findAllocation_replace_other a' hj _⟩
    · cases hj : Nat.beq j a'.allocId with
      | true => rw [nat_eq_of_beq hj]; exact h.low ha
      | false =>
        refine h.low (i := j) (a := b) ?_
        have hne : j ≠ a'.allocId := fun hc => by
          rw [hc, nat_beq_refl] at hj
          injection hj
        have hb : findAllocation j (replaceAllocation a' m'.allocations) =
          some b := hb
        rw [findAllocation_replace_other a' hne] at hb
        exact hb
    · change replaceAllocation a' m.allocations = _
      rw [h1, replace_skip (h4.low (h.low ha)), replace_found a' xs ha]

/-- One side replaces an allocation that the other one does not have, and that
is no constant. -/
theorem Mems.replace_one (h : Mems Own m m') {i : AllocId} {a a' : Allocation}
    (hi : m'.nextAllocId ≤ i) (ha : look m i = some a)
    (hM : a.mutability = .mut) (hId : a'.allocId = i)
    {Own' : AllocId → Prop} (hNew : a'.live = true → Own' i)
    (hO : ∀ j, j ≠ i → Own j → Own' j) :
    Mems Own' { m with allocations := replaceAllocation a' m.allocations } m' ∧
      look { m with allocations := replaceAllocation a' m.allocations } i =
        some a' ∧
      ∀ {j : AllocId}, j ≠ i →
        look { m with allocations := replaceAllocation a' m.allocations } j =
          look m j := by
  subst hId
  exact match h.split with
  | ⟨ys, xs, h1, h2, h3, h4⟩ => by
    have hR := h2.replace (a' := a')
    have hA : findAllocation a'.allocId (ys ++ (m'.allocations ++ xs)) =
        some a := h1 ▸ ha
    exact match find_split hA with
    | .inl hc => by
      have hS := (h4 a hc).1
      rw [hM] at hS
      injection hS
    | .inr ⟨hNo, _⟩ => by
      refine ⟨⟨h.low, ys, replaceAllocation a' xs, ?_, hR.1,
        fun b hb hL => ?_, fun y hy => ?_⟩, findAllocation_replace_same a' ha,
        fun hj => findAllocation_replace_other a' hj _⟩
      · change replaceAllocation a' m.allocations = _
        rw [h1, replace_skip hNo, replace_new a' xs (h.look_new hi)]
      · exact match hR.2 b hb with
        | .inl hE => by subst hE; exact hNew hL
        | .inr ⟨h5, h6⟩ => hO _ h6 (h3 b h5 hL)
      · have hY := h4 y hy
        refine ⟨hY.1, hY.2.1, hY.2.2.1, fun b hb hE => ?_⟩
        exact match hR.2 b hb with
        | .inl h5 => by subst h5; exact hNo y hy hE.symm
        | .inr ⟨h5, _⟩ => hY.2.2.2 b h5 hE

/-- Both sides write the same bytes. -/
theorem Mems.write_both (h : Mems Own m m') {pl : MemPlace} {al : Nat}
    {bs : List AllocByte} {m₁ m₁' : MemoryState}
    (h1 : writeBytes m pl al bs = .ok m₁)
    (h2 : writeBytes m' pl al bs = .ok m₁') :
    Mems Own m₁ m₁' ∧ m₁'.nextAllocId = m'.nextAllocId ∧
      ∀ {j : AllocId}, m'.nextAllocId ≤ j → look m₁ j = look m j := by
  exact match writeBytes_inv h1, writeBytes_inv h2 with
  | ⟨a, ha, h3⟩, ⟨a', ha', h4⟩ => by
    have hE := h.look_old ha'
    rw [ha] at hE
    injection hE with hE
    subst hE
    exact match h3, h4 with
    | .inl ⟨_, h5⟩, .inl ⟨_, h6⟩ => by
      subst h5
      subst h6
      exact ⟨h, rfl, fun _ => rfl⟩
    | .inr ⟨_, _, _, _, h5⟩, .inr ⟨_, _, _, _, h6⟩ => by
      subst h5
      subst h6
      have hId : a.allocId = pl.allocId := findAllocation_id ha'
      have hR := h.replace_both (a' := splice a pl.offset bs) ha' hId
      refine ⟨hR.1, rfl, fun {j} hj => hR.2 fun hc => ?_⟩
      subst hc
      exact absurd (Nat.lt_of_le_of_lt hj (h.low ha')) (Nat.lt_irrefl _)
    | .inl ⟨h0, _⟩, .inr ⟨h0', _⟩ => absurd h0 h0'
    | .inr ⟨h0', _⟩, .inl ⟨h0, _⟩ => absurd h0 h0'

/-- Every allocation has a number below the next one. -/
theorem Mems.lt_next (h : Mems Own m m') {i : AllocId} {a : Allocation}
    (ha : look m i = some a) : i < m.nextAllocId := by
  exact match h.split with
  | ⟨ys, xs, h1, h2, _, h4⟩ => by
    unfold look at ha
    have hId := findAllocation_id ha
    rw [h1] at ha
    exact match find_split ha with
    | .inl hc => hId ▸ (h4 a hc).2.2.1
    | .inr ⟨_, ha⟩ => by
      rw [find_append] at ha
      cases hb : findAllocation i m'.allocations with
      | some b => exact Nat.lt_of_lt_of_le (h.low (i := i) hb) h2.le
      | none =>
        rw [hb] at ha
        have hx := (h2.mem (Rising.find_mem ha)).2
        rw [hId] at hx
        exact hx

/-- One side writes to memory that the other one does not have. -/
theorem Mems.write_one (h : Mems Own m m') {i : AllocId} {o al : Nat}
    {bs : List AllocByte} {m₁ : MemoryState} (hi : m'.nextAllocId ≤ i)
    (h1 : writeBytes m ⟨i, o⟩ al bs = .ok m₁) :
    Mems Own m₁ m' ∧ m₁.nextAllocId = m.nextAllocId ∧
      (∀ {j : AllocId}, j ≠ i → look m₁ j = look m j) ∧
      ∃ a, look m i = some a ∧ ((bs.length = 0 ∧ m₁ = m) ∨
        look m₁ i = some (splice a o bs)) := by
  exact match writeBytes_inv h1 with
  | ⟨a, ha, .inl ⟨h2, h3⟩⟩ => by
    subst h3
    exact ⟨h, rfl, fun _ => rfl, a, ha, .inl ⟨h2, rfl⟩⟩
  | ⟨a, ha, .inr ⟨_, hL, hM, _, h3⟩⟩ => by
    subst h3
    have hId : a.allocId = i := findAllocation_id ha
    have hR := h.replace_one (a' := splice a o bs) hi ha hM hId (Own' := Own)
      (fun _ => h.owned hi ha hL hM) (fun _ _ h => h)
    exact ⟨hR.1, rfl, hR.2.2, a, ha, .inr hR.2.1⟩

/-- One side frees memory that the other one does not have. -/
theorem Mems.free_one (h : Mems Own m m') {i : AllocId} {m₁ : MemoryState}
    (hi : m'.nextAllocId ≤ i) (h1 : deallocateStack m ⟨i, 0⟩ = .ok m₁)
    {Own' : AllocId → Prop} (hO : ∀ j, j ≠ i → Own j → Own' j) :
    Mems Own' m₁ m' ∧ m₁.nextAllocId = m.nextAllocId ∧
      (∀ {j : AllocId}, j ≠ i → look m₁ j = look m j) ∧
      ∃ a, look m₁ i = some a ∧ a.live = false := by
  unfold deallocateStack at h1
  rw [show (!Nat.beq (⟨i, 0⟩ : MemPlace).offset 0) = false from rfl] at h1
  cases ha : findAllocation i m.allocations with
  | none => rw [ha] at h1; injection h1
  | some a =>
    rw [ha] at h1
    dsimp only at h1
    cases hL : !a.live with
    | true => rw [hL] at h1; injection h1
    | false =>
      rw [hL] at h1
      cases hM : a.mutability with
      | shared => rw [hM] at h1; injection h1
      | «mut» =>
        rw [hM] at h1
        injection h1 with h1
        have hD : dead a = ⟨a.allocId, a.alignLog2, .mut, a.bytes, false⟩ := by
          unfold dead
          rw [hM]
        rw [← hD] at h1
        subst h1
        have hId : a.allocId = i := findAllocation_id ha
        have hR := h.replace_one (a' := dead a) (Own' := Own') hi ha hM hId
          (fun hc => by injection hc) hO
        exact ⟨hR.1, rfl, hR.2.2, dead a, hR.2.1, rfl⟩

theorem mem_snoc {α : Type} {a b : α} : ∀ {xs : List α}, a ∈ xs ++ [b] →
    a ∈ xs ∨ a = b
  | [], h => by
    cases h with
    | head => exact .inr rfl
    | tail _ h => cases h
  | _ :: _, h => by
    cases h with
    | head => exact .inl (.head _)
    | tail _ h =>
      exact match mem_snoc h with
      | .inl h => .inl (.tail _ h)
      | .inr h => .inr h

/-- One side allocates memory for a local. -/
theorem Mems.alloc_one (h : Mems Own m m') (lay : LayoutData)
    {Own' : AllocId → Prop} (hNew : Own' m.nextAllocId)
    (hO : ∀ j, Own j → Own' j) :
    Mems Own' (allocateStack m lay).1 m' ∧
      look (allocateStack m lay).1 m.nextAllocId = some (freshStack m lay) ∧
      ∀ {j : AllocId}, j ≠ m.nextAllocId →
        look (allocateStack m lay).1 j = look m j := by
  have hFresh : findAllocation m.nextAllocId m.allocations = none := by
    cases ha : findAllocation m.nextAllocId m.allocations with
    | none => rfl
    | some a => exact absurd (h.lt_next (i := _) ha) (Nat.lt_irrefl _)
  exact match h.split with
  | ⟨ys, xs, h1, h2, h3, h4⟩ => by
    refine ⟨⟨h.low, ys, xs ++ [freshStack m lay], ?_,
      Rising.append (a := freshStack m lay) rfl h2,
      fun a ha hL => ?_, fun y hy => ?_⟩, ?_, fun {j} hj => ?_⟩
    · change m.allocations ++ [freshStack m lay] = _
      rw [h1, List.append_assoc, List.append_assoc]
    · exact match mem_snoc ha with
      | .inl h4 => hO _ (h3 a h4 hL)
      | .inr h4 => by subst h4; exact hNew
    · have hY := h4 y hy
      refine ⟨hY.1, hY.2.1, Nat.lt_succ_of_lt hY.2.2.1, fun b hb hE => ?_⟩
      exact match mem_snoc hb with
      | .inl h5 => hY.2.2.2 b h5 hE
      | .inr h5 => by
        subst h5
        have hE : m.nextAllocId = y.allocId := hE
        exact absurd (hE ▸ hY.2.2.1) (Nat.lt_irrefl _)
    · change findAllocation m.nextAllocId
        (m.allocations ++ [freshStack m lay]) = _
      rw [findAllocation_append, hFresh]
      change (if Nat.beq m.nextAllocId m.nextAllocId then _ else _) = _
      rw [nat_beq_refl]
      rfl
    · change findAllocation j (m.allocations ++ [freshStack m lay]) =
        findAllocation j m.allocations
      rw [findAllocation_append]
      cases findAllocation j m.allocations with
      | some a => rfl
      | none =>
        cases hb : Nat.beq m.nextAllocId j with
        | true => exact absurd (nat_eq_of_beq hb).symm hj
        | false =>
          change (if Nat.beq m.nextAllocId j then _ else _) = _
          rw [hb]
          rfl

/-- The memory of a new constant. -/
@[expose] def freshConst (m : MemoryState) (bs : List AllocByte) (al : Nat) :
    Allocation :=
  ⟨m.nextAllocId, al, .shared, bs, true⟩

/-- One side allocates memory for a constant. -/
theorem Mems.alloc_const (h : Mems Own m m') (bs : List AllocByte) (al : Nat) :
    Mems Own (allocRodataMemory m bs al).1 m' ∧
      look (allocRodataMemory m bs al).1 m.nextAllocId =
        some (freshConst m bs al) ∧
      ∀ {j : AllocId}, j ≠ m.nextAllocId →
        look (allocRodataMemory m bs al).1 j = look m j := by
  have hLook : ∀ j, look (allocRodataMemory m bs al).1 j =
      if Nat.beq m.nextAllocId j then some (freshConst m bs al)
      else look m j := fun _ => rfl
  refine ⟨?_, ?_, fun {j} hj => ?_⟩
  · exact match h.split with
    | ⟨ys, xs, h1, h2, h3, h4⟩ => by
      refine ⟨h.low, freshConst m bs al :: ys, xs, ?_,
        h2.higher (Nat.le_succ _), h3, fun y hy => ?_⟩
      · change freshConst m bs al :: m.allocations = _
        rw [h1]
        rfl
      · cases hy with
        | head =>
          refine ⟨rfl, h2.le, Nat.lt_succ_self _, fun b hb hE => ?_⟩
          have hE : b.allocId = m.nextAllocId := hE
          exact absurd (hE ▸ (h2.mem hb).2) (Nat.lt_irrefl _)
        | tail _ hy =>
          have hY := h4 y hy
          exact ⟨hY.1, hY.2.1, Nat.lt_succ_of_lt hY.2.2.1, hY.2.2.2⟩
  · rw [hLook, nat_beq_refl]
    rfl
  · rw [hLook]
    cases hb : Nat.beq m.nextAllocId j with
    | true => exact absurd (nat_eq_of_beq hb).symm hj
    | false => rfl

end

end Anneal.EquivV2.Direct
