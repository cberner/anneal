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
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Spans
public import Anneal.AutoV2.Values

public section

/-!
# Slices that a frame may not write (`Anneal.AutoV2.Apart`)

An iterator over a mutable and a shared slice is valid only if the slices are
disjoint. The checker knows that if the frame may write every position of the
one and no position of the other (`Apart`).
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The frame may write no position of the slice `(p, len)` of integers. -/
@[expose] def OffLimits (W : WriteSet) (w : IntWidth) (p : PtrVal)
    (len : UInt64) : Prop :=
  ∀ aid i, p.allocId = some aid → i < len.toNat * (intLayout w).size →
    ¬ W aid (p.offsetBytes.toNat + i)

/-- `v`, of type `ty`, is a shared slice that the frame may not write, or the
state of an iterator whose last slice is one. -/
inductive Apart (W : WriteSet) : MirTy → Val → Prop
  | slice {w : IntWidth} {s : Bool} {p : PtrVal} {len : UInt64}
    (h : OffLimits W w p len) :
    Apart W (.ref .shared (.slice (.int w s))) (.slicePtr p len)
  | iter {l : StructLayout} {w : IntWidth} {s : Bool} {p : PtrVal}
    {len : UInt64} (h : OffLimits W w p len) :
    Apart W (.struct_ l [.ref .shared (.slice (.int w s))])
      (.tuple [.slicePtr p len])
  | zip {l : StructLayout} {t : MirTy} {x : Val} {w : IntWidth} {s : Bool}
    {p : PtrVal} {len : UInt64} (h : OffLimits W w p len) :
    Apart W (.struct_ l [t, .ref .shared (.slice (.int w s))])
      (.tuple [x, .slicePtr p len])

theorem Apart.slice_inv {W : WriteSet} {mu : Mutability} {w : IntWidth}
    {s : Bool} {p : PtrVal} {len : UInt64}
    (h : Apart W (.ref mu (.slice (.int w s))) (.slicePtr p len)) :
    OffLimits W w p len := by
  cases h with
  | slice h => exact h

theorem Apart.iter_inv {W : WriteSet} {l : StructLayout} {mu : Mutability}
    {w : IntWidth} {s : Bool} {p : PtrVal} {len : UInt64}
    (h : Apart W (.struct_ l [.ref mu (.slice (.int w s))])
      (.tuple [.slicePtr p len])) : OffLimits W w p len := by
  cases h with
  | iter h => exact h

theorem Apart.zip_inv {W : WriteSet} {l : StructLayout} {t : MirTy} {x : Val}
    {mu : Mutability} {w : IntWidth} {s : Bool} {p : PtrVal} {len : UInt64}
    (h : Apart W (.struct_ l [t, .ref mu (.slice (.int w s))])
      (.tuple [x, .slicePtr p len])) : OffLimits W w p len := by
  cases h with
  | zip h => exact h

/-! ## Spans -/

theorem or_false_inv {a b : Bool} (h : (a || b) = false) :
    a = false ∧ b = false := by
  cases a with
  | true => injection h
  | false => exact ⟨rfl, h⟩

theorem pos_of_beq {n : Nat} (h : Nat.beq n 0 = false) : 0 < n := by
  cases n with
  | zero => injection h
  | succ n => exact Nat.zero_lt_succ n

/-- Spans without a common position are disjoint. -/
theorem disjoint_intro {m1 m2 : Bool} {a1 a2 : AllocId} {s1 n1 s2 n2 : Nat}
    (h : a1 = a2 → ∀ x, s1 ≤ x → x < s1 + n1 → s2 ≤ x → x < s2 + n2 → False) :
    spanDisjoint (m1, a1, s1, n1) (m2, a2, s2, n2) = true := by
  change (if !(m1 || m2) || Nat.beq n1 0 || Nat.beq n2 0 || !Nat.beq a1 a2 then
    true else Nat.ble (s1 + n1) s2 || Nat.ble (s2 + n2) s1) = true
  cases h0 : (!(m1 || m2) || Nat.beq n1 0 || Nat.beq n2 0 ||
      !Nat.beq a1 a2) with
  | true => rfl
  | false =>
    have h1 := or_false_inv h0
    have h2 := or_false_inv h1.1
    have h3 := or_false_inv h2.1
    have hId : a1 = a2 := by
      cases hb : Nat.beq a1 a2 with
      | true => exact nat_eq_of_beq hb
      | false => rw [hb] at h1; injection h1.2
    change (Nat.ble (s1 + n1) s2 || Nat.ble (s2 + n2) s1) = true
    cases Nat.decLe (s1 + n1) s2 with
    | isTrue hle => rw [nat_ble_true hle]; rfl
    | isFalse hn =>
      cases Nat.decLe (s2 + n2) s1 with
      | isTrue hle =>
        rw [nat_ble_true hle]
        cases Nat.ble (s1 + n1) s2 <;> rfl
      | isFalse hn' =>
        have g1 : s2 < s1 + n1 := Nat.lt_of_not_le hn
        have g2 : s1 < s2 + n2 := Nat.lt_of_not_le hn'
        cases Nat.decLe s1 s2 with
        | isTrue hle =>
          exact (h hId s2 hle g1 (Nat.le_refl _)
            (Nat.lt_add_of_pos_right (pos_of_beq h2.2))).elim
        | isFalse hle =>
          exact (h hId s1 (Nat.le_refl _)
            (Nat.lt_add_of_pos_right (pos_of_beq h3.2))
            (Nat.le_of_lt (Nat.lt_of_not_le hle)) g2).elim

/-- Disjoint spans, of which one is mutable, have no common position. -/
theorem disjoint_elim {m1 m2 : Bool} {a : AllocId} {s1 n1 s2 n2 : Nat}
    (hm : (m1 || m2) = true)
    (h : spanDisjoint (m1, a, s1, n1) (m2, a, s2, n2) = true) {x : Nat}
    (h1 : s1 ≤ x) (h2 : x < s1 + n1) (h3 : s2 ≤ x) (h4 : x < s2 + n2) :
    False := by
  have hPos : ∀ {s n : Nat}, s ≤ x → x < s + n → Nat.beq n 0 = false := by
    intro s n g1 g2
    cases n with
    | zero => exact absurd (Nat.lt_of_le_of_lt g1 g2) (Nat.lt_irrefl _)
    | succ n => rfl
  have h : (if !(m1 || m2) || Nat.beq n1 0 || Nat.beq n2 0 ||
      !Nat.beq a a then true
    else Nat.ble (s1 + n1) s2 || Nat.ble (s2 + n2) s1) = true := h
  rw [hm, hPos h1 h2, hPos h3 h4, nat_beq_refl] at h
  induction (bool_or_eq_true_iff _ _).mp h with
  | inl h =>
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2
      (Nat.le_trans ((nat_ble_iff _ _).mp h) h3))
  | inr h =>
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h4
      (Nat.le_trans ((nat_ble_iff _ _).mp h) h1))

/-- A slice that the frame may write and one that it may not are disjoint. -/
theorem OffLimits.disjoint {W : WriteSet} {m : MemoryState} {w w' : IntWidth}
    {p q : PtrVal} {len len' : UInt64} {a b : AllocId}
    (hq : OffLimits W w' q len') (hp : SliceTo m W true w p len)
    (h1 : p.allocId = some a) (h2 : q.allocId = some b) :
    spanDisjoint
      (true, a, p.offsetBytes.toNat, len.toNat * (intLayout w).size)
      (false, b, q.offsetBytes.toNat, len'.toNat * (intLayout w').size) =
        true := by
  refine disjoint_intro (fun hab x g1 g2 g3 g4 => ?_)
  subst hab
  have hOff : ∀ {s n : Nat}, s ≤ x → x < s + n → ∃ i, i < n ∧ s + i = x := by
    intro s n g1 g2
    exact match Nat.le.dest g1 with
    | ⟨i, hi⟩ => by
      refine ⟨i, ?_, hi⟩
      cases Nat.decLt i n with
      | isTrue h => exact h
      | isFalse h =>
        rw [← hi] at g2
        exact absurd (Nat.lt_of_lt_of_le g2
          (Nat.add_le_add_left (Nat.le_of_not_lt h) s)) (Nat.lt_irrefl _)
  exact match hOff g1 g2, hOff g3 g4 with
  | ⟨i, hi, hix⟩, ⟨j, hj, hjx⟩ => by
    exact match hp with
    | ⟨_, _, .inl ⟨h0, _⟩⟩ => by rw [h0] at h1; injection h1
    | ⟨_, _, .inr ⟨aid, _, h0, _, _, _, _, _, _, hW⟩⟩ => by
      rw [h0] at h1
      injection h1 with h1
      subst h1
      have g := hW rfl i hi
      rw [hix, ← hjx] at g
      exact hq _ j h2 hj g

end Anneal.AutoV2
