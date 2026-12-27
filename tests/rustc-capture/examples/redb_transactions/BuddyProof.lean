-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Buddy
import PagesProof
import Init.Data.List.Perm
import Init.Data.Nat.Bitwise.Lemmas

namespace MVCC.Buddy
open Pages

variable {p q : M1.Page} {r i d size n : Nat} {s : Store}
  {xs ys : Pool} {a : Arena} {bs : Blob}

theorem sibling (x : Nat) :
    (x = x / 2 * 2 ∧ x ^^^ 1 = x / 2 * 2 + 1) ∨
    (x = x / 2 * 2 + 1 ∧ x ^^^ 1 = x / 2 * 2) := by
  have different : x ≠ x ^^^ 1 := by
    intro eq
    have cancel := congrArg (fun y => x ^^^ y) eq
    rw [Nat.xor_self, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at cancel
    cases cancel
  have child : ∀ y : Nat, y / 2 = x / 2 →
      y = x / 2 * 2 ∨ y = x / 2 * 2 + 1 := by
    intro y eq
    have parts := Nat.div_add_mod y 2
    rw [eq, Nat.mul_comm] at parts
    cases Nat.mod_two_eq_zero_or_one y with
    | inl h => rw [h] at parts; exact .inl parts.symm
    | inr h => rw [h] at parts; exact .inr parts.symm
  have same : (x ^^^ 1) / 2 = x / 2 := by
    rw [Nat.xor_div_two, Nat.xor_zero]
  have pair := child _ same
  cases child _ rfl with
  | inl lo =>
    exact .inl ⟨lo, pair.resolve_left (fun eq => different (lo.trans eq.symm))⟩
  | inr hi =>
    exact .inr ⟨hi, pair.resolve_right (fun eq => different (hi.trans eq.symm))⟩

theorem pair (p : M1.Page) :
    (p = left p.region (parent p).index p.order ∧
      buddy p = right p.region (parent p).index p.order) ∨
    (p = right p.region (parent p).index p.order ∧
      buddy p = left p.region (parent p).index p.order) := by
  cases p with
  | mk r i d =>
    have same := fun {a b : Nat} (h : a = b) =>
      congrArg (fun x => M1.Page.mk r x d) h
    cases sibling i with
    | inl h => exact .inl ⟨same h.1, same h.2⟩
    | inr h => exact .inr ⟨same h.1, same h.2⟩

theorem end_offset (l : Layout) (b : M1.Page) :
    stop l b = base l b.region + (l.padding + b.stop * l.size) := by
  unfold stop address M1.Page.stop
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc,
      Nat.add_assoc, Nat.add_assoc]

theorem within (l : Layout) (same : p.region = q.region)
    (h : p.stop ≤ q.start) : stop l p ≤ address l q := by
  rw [end_offset, same]
  unfold address
  rw [← Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_right l.size h) _) _

theorem across {l : Layout} (h : p.region < q.region)
    (fit : Fits l p) : stop l p ≤ address l q := by
  rw [end_offset]
  have upper : base l p.region + l.stride = base l (p.region + 1) := by
    rw [base, base, Nat.succ_mul, Nat.add_assoc]
  have bound : base l (p.region + 1) ≤ base l q.region :=
    Nat.add_le_add_left (Nat.mul_le_mul_right l.stride h) l.offset
  have stopAt := Nat.add_le_add_left fit (base l p.region)
  rw [upper] at stopAt
  exact Nat.le_trans stopAt (Nat.le_trans bound (Nat.le_add_right _ _))

theorem apart {l : Layout} (hp : Fits l p) (hq : Fits l q)
    (sep : M1.separate p q) : Apart l p q := by
  cases Nat.lt_trichotomy p.region q.region with
  | inl lt => exact .inl (across lt hp)
  | inr ge =>
    cases ge with
    | inl eq =>
      cases sep.resolve_left (fun ne => ne eq) with
      | inl left => exact .inl (within l eq left)
      | inr right => exact .inr (within l eq.symm right)
    | inr gt => exact .inr (across gt hq)

theorem symm (sep : M1.separate p q) : M1.separate q p := by
  cases sep with
  | inl ne => exact .inl (Ne.symm ne)
  | inr h => exact .inr h.symm

theorem start_eq (r i d : Nat) :
    (left r i d).start = (whole r i d).start := by
  change i * 2 * 2 ^ d = i * 2 ^ (d + 1)
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2]

theorem stop_eq (r i d : Nat) :
    (right r i d).stop = (whole r i d).stop := by
  change (i * 2 + 1 + 1) * 2 ^ d = (i + 1) * 2 ^ (d + 1)
  rw [Nat.add_assoc, ← Nat.succ_mul i 2, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2]

theorem separate_children (r i d : Nat) :
    M1.separate (left r i d) (right r i d) := .inr (.inl (Nat.le_refl _))

-- The two halves abut. A different extent wholly outside each half
-- cannot straddle their common boundary.
theorem halve :
    M1.separate (whole r i d) q ↔
      M1.separate (left r i d) q ∧ M1.separate (right r i d) q := by
  have a := start_eq r i d
  have b := stop_eq r i d
  have first : (whole r i d).start ≤ (right r i d).start :=
    a ▸ Nat.le_of_lt (positive (left r i d))
  have last : (left r i d).stop ≤ (whole r i d).stop :=
    b ▸ Nat.le_of_lt (positive (right r i d))
  constructor
  · intro h
    cases h with
    | inl ne => exact ⟨.inl ne, .inl ne⟩
    | inr h =>
      cases h with
      | inl lo =>
        exact ⟨.inr (.inl (Nat.le_trans last lo)), .inr (.inl (b.symm ▸ lo))⟩
      | inr hi =>
        exact ⟨.inr (.inr (a.symm ▸ hi)), .inr (.inr (Nat.le_trans hi first))⟩
  · intro h
    cases h.1 with
    | inl ne => exact .inl ne
    | inr x =>
      cases x with
      | inr hi => exact .inr (.inr (a ▸ hi))
      | inl lo =>
        cases h.2 with
        | inl ne => exact .inl ne
        | inr y =>
          cases y with
          | inl lt => exact .inr (.inl (b ▸ lt))
          | inr gt =>
            exact False.elim (Nat.not_le_of_lt (positive q)
              (Nat.le_trans gt lo))

theorem cons : Available s (p :: xs) ↔
    Vacant s p ∧ (∀ q, q ∈ xs → M1.separate p q) ∧ Available s xs := by
  constructor
  · intro h
    let ⟨head, tail⟩ := List.pairwise_cons.mp h.1
    exact ⟨h.2 _ (.head _), head, tail, fun _ m => h.2 _ (.tail _ m)⟩
  · intro h
    let ⟨v, disjoint, pw, rest⟩ := h
    refine ⟨List.pairwise_cons.mpr ⟨disjoint, pw⟩, ?_⟩
    intro a m
    exact (List.mem_cons.mp m).elim (fun eq => eq.symm ▸ v) (rest a)

theorem children :
    Available s (whole r i d :: xs) ↔
      Available s (left r i d :: right r i d :: xs) := by
  constructor
  · intro h
    let ⟨v, apart, tail⟩ := cons.mp h
    refine cons.mpr ⟨fun p hp => (halve.mp (v p hp)).1, ?_, cons.mpr
      ⟨fun p hp => (halve.mp (v p hp)).2, fun _ m => (halve.mp (apart _ m)).2, tail⟩⟩
    intro q m
    cases List.mem_cons.mp m with
    | inl eq => subst q; exact separate_children _ _ _
    | inr mem => exact (halve.mp (apart _ mem)).1
  · intro h
    let ⟨lo, apart, h'⟩ := cons.mp h
    let ⟨hi, after, tail⟩ := cons.mp h'
    exact cons.mpr ⟨fun p hp => halve.mpr ⟨lo p hp, hi p hp⟩,
      fun q m => halve.mpr ⟨apart q (.tail _ m), after q m⟩, tail⟩

theorem Available.permute (h : Available s xs) (perm : xs.Perm ys) :
    Available s ys :=
  ⟨(perm.pairwise_iff symm).mp h.1, fun b m => h.2 b (perm.mem_iff.mpr m)⟩

theorem combine (h : Available s (p :: buddy p :: xs)) :
    Available s (parent p :: xs) := by
  apply children.mpr
  change Available s (left p.region (parent p).index p.order ::
    right p.region (parent p).index p.order :: xs)
  cases pair p with
  | inl both => rw [← both.1, ← both.2]; exact h
  | inr both =>
    have swap := h.permute (List.Perm.swap _ _ _)
    rw [← both.1, ← both.2]
    exact swap

theorem Available.prepare (h : Available s xs) (ops : Prepare s xs ys) :
    Available s ys := by
  induction ops with
  | reorder same => exact h.permute same
  | split => exact children.mp h
  | merge => exact combine h
  | grow unused apart => exact cons.mpr ⟨unused, apart, h⟩
  | shrink => exact (cons.mp h).2.2
  | trans _ _ first next => exact next (first h)

theorem Valid.fresh (h : Valid size a) (g : Grant a n xs) :
    Fresh a.store n := (cons.mp (h.2.prepare g)).1

theorem Valid.issue (h : Valid size a) (g : Grant a n xs)
    (shape : Shape size n bs) : Valid size (issue a n bs xs) := by
  let ⟨v, apart, pw, vs⟩ := cons.mp (h.2.prepare g)
  refine ⟨h.1.insert v shape, pw, ?_⟩
  intro p m q live
  cases Nat.decEq q n with
  | isTrue eq => subst q; exact symm (apart p m)
  | isFalse ne =>
    let ⟨_, read⟩ := live
    exact vs _ m _ ⟨_, (away _ _ ne).symm.trans read⟩

theorem Valid.write (h : Valid size a) (live : Live a.store n)
    (sized : capacity size n = bs.length) : Valid size (write a n bs) := by
  refine ⟨h.1.write live sized, h.2.1, ?_⟩
  intro p m q hq
  cases Nat.decEq q n with
  | isTrue eq => subst q; exact h.2.2 p m _ live
  | isFalse ne =>
    let ⟨_, read⟩ := hq
    exact h.2.2 _ m _ ⟨_, (away _ _ ne).symm.trans read⟩

theorem Valid.release (h : Valid size a) (live : Live a.store n) :
    Valid size (release a n) := by
  have kept : ∀ q, Live (put a.store n none) q → Live a.store q ∧ n ≠ q := by
    intro q hq
    let ⟨_, read⟩ := hq
    cases Nat.decEq q n with
    | isTrue eq =>
      subst q
      rw [atPut] at read
      cases read
    | isFalse ne => exact ⟨⟨_, (away _ _ ne).symm.trans read⟩, Ne.symm ne⟩
  refine ⟨h.1.free n, cons.mpr ⟨?_, ?_, h.2.1, ?_⟩⟩
  · intro q hq
    exact h.1.2.2 _ _ live (kept q hq).1 (kept q hq).2
  · intro p m
    exact symm (h.2.2 p m _ live)
  · intro p m q hq
    exact h.2.2 p m _ (kept q hq).1

theorem law : Law := by
  refine ⟨⟨pair, fun _ _ _ => apart⟩, fun _ _ _ => Available.prepare, ?_⟩
  intro size a h
  exact ⟨fun _ _ g => ⟨h.fresh g, fun _ => (h.fresh g).directory,
    fun _ => h.issue g⟩, fun _ live => ⟨h.release live,
      .reorder (List.Perm.refl _), fun _ => h.write live⟩⟩

end MVCC.Buddy
