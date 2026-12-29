-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocHelper

namespace Reloc
open Spec

variable {r : Plan} {c : Config} {s : Store} {p q : Page}
    {xs ys : List Page} {m mid out z : Memory}

theorem reverseSep (h : separate p q) : separate q p := by
  rcases h with h | h | h
  · exact Or.inl (Ne.symm h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem nonemptyPage (p : Page) : p.start < p.stop := by
  unfold Page.start Page.stop
  rw [Nat.succ_mul]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))

theorem keyFits (h : p.valid) : KeyFits p := by
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) h.2.1
  have start := Nat.lt_of_lt_of_le (nonemptyPage p) h.2.2
  exact ⟨h, Nat.lt_of_le_of_lt pow (by decide), Nat.lt_trans start (by decide)⟩

theorem SeparateKeys.safe {keys : Page → Prop} (g : SeparateKeys keys xs)
    (mem : p ∈ xs) (valid : p.valid) : CanCompare keys p := by
  refine ⟨keyFits valid, ?_⟩
  intro key req
  obtain ⟨ok, sep⟩ := g key req
  refine ⟨keyFits ok, ?_⟩
  intro region start
  rcases sep p (.inl mem) with same | (diff | left | right)
  · exact same.symm
  · exact False.elim (diff region.symm)
  · rw [start] at left
    exact False.elim (Nat.not_le_of_lt (nonemptyPage key) left)
  · rw [← start] at right
    exact False.elim (Nat.not_le_of_lt (nonemptyPage p) right)

theorem distinct (h : separate p q) : p ≠ q := by
  intro e
  subst q
  have pos := nonemptyPage p
  rcases h with h | h | h
  · exact h rfl
  · exact Nat.not_le_of_lt pos h
  · exact Nat.not_le_of_lt pos h

theorem putSelf (m : Memory) (p : Page) (x : Cell) : put m p x p = x :=
  ite_eq_left ⟨rfl, rfl, rfl⟩

theorem putOther (m : Memory) (x : Cell) (h : p ≠ q) : put m q x p = m p := by
  unfold put
  refine ite_eq_right ?_
  intro eq
  apply h
  cases p; cases q
  dsimp only at eq
  rw [eq.1, eq.2.1, eq.2.2]

theorem SeparateKeys.restrict {keys : Page → Prop} (g : SeparateKeys keys ys)
    (sub : ∀ p, p ∈ xs → p ∈ ys) : SeparateKeys keys xs := by
  intro a req
  obtain ⟨valid, agree⟩ := g a req
  exact ⟨valid, fun p hp => agree p (hp.imp (sub p) id)⟩

theorem Grants.restrict (g : Grants c s r ys) (sub : ∀ p, p ∈ xs → p ∈ ys) :
    Grants c s r xs := by
  refine ⟨g.mapKeys.restrict sub, g.setKeys.restrict sub, ?_, ?_⟩
  · intro a ha b req
    obtain ⟨v, o, u, bs, sep⟩ := g.reserved a (sub a ha) b req
    exact ⟨v, o, u, bs, fun p hp => sep p (sub p hp)⟩
  · exact fun a ha b hb => g.disjoint a (sub a ha) b (sub b hb)

theorem touchAppend :
    Touch r (xs ++ ys) q ↔ Touch r xs q ∨ Touch r ys q := by
  constructor
  · intro h
    rcases h with h | ⟨p,h,req⟩
    · exact (List.mem_append.mp h).imp Or.inl Or.inl
    · exact (List.mem_append.mp h).imp
        (fun hx => Or.inr ⟨p,hx,req⟩) (fun hy => Or.inr ⟨p,hy,req⟩)
  · rintro ((h | ⟨p,h,req⟩) | (h | ⟨p,h,req⟩))
    · exact Or.inl (List.mem_append_left _ h)
    · exact Or.inr ⟨p,List.mem_append_left _ h,req⟩
    · exact Or.inl (List.mem_append_right _ h)
    · exact Or.inr ⟨p,List.mem_append_right _ h,req⟩

-- Use list constructors for membership and separation. As in Tree,
-- this keeps extensional equalities of predicates out of the claim.
theorem splitPairs (h : (xs ++ ys).Pairwise separate) :
    ys.Pairwise separate ∧ ∀ a, a ∈ xs → ∀ b, b ∈ ys → separate a b := by
  induction xs with
  | nil => exact ⟨h, fun _ hx => nomatch hx⟩
  | cons a xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp h
    obtain ⟨tail, cross⟩ := ih rest
    refine ⟨tail, ?_⟩
    intro p hp q hq
    rcases List.mem_cons.mp hp with e | mem
    · rw [e]; exact first q (List.mem_append_right _ hq)
    · exact cross _ mem _ hq

-- Include grants in both footprints. Sibling executions cannot collide
-- even if one subtree never looks up an entry in the map.
def Apart (r : Plan) (xs ys : List Page) : Prop :=
  ∀ q, Touch r xs q → Touch r ys q → False

theorem apart (g : Grants c s r (xs ++ ys)) (h : (xs ++ ys).Pairwise separate) :
    Apart r xs ys := by
  have sep := (splitPairs h).2
  intro q hx hy
  rcases hx with hx | ⟨p,hx,req⟩ <;> rcases hy with hy | ⟨a,hy,ask⟩
  · exact distinct (sep q hx q hy) rfl
  · have grant := g.reserved _ (List.mem_append_right _ hy) _ ask
    exact distinct (grant.2.2.2.2 _ (List.mem_append_left _ hx)) rfl
  · have grant := g.reserved _ (List.mem_append_left _ hx) _ req
    exact distinct (grant.2.2.2.2 _ (List.mem_append_right _ hy)) rfl
  · exact distinct (g.disjoint _ (List.mem_append_left _ hx) _
      (List.mem_append_right _ hy) (sep _ hx _ hy) _ _ req ask) rfl

def Agrees (r : Plan) (xs : List Page) (m z : Memory) : Prop :=
  ∀ q, Touch r xs q → z q = m q

def Stable (r : Plan) (xs : List Page) (m out : Memory) : Prop :=
  ∀ q, ¬Touch r xs q → out q = m q

-- PageResult also holds after any further execution leaving this
-- footprint intact, including later iterations of the parent's loop.
structure Effect (s : Store) (r : Plan) (xs : List Page)
    (m out : Memory) : Prop where
  frame : Stable r xs m out
  pages : ∀ z, Agrees r xs out z → ∀ p, p ∈ xs → PageResult r s z p

theorem Agrees.left (h : Agrees r (xs ++ ys) m out) : Agrees r xs m out :=
  fun a ha => h a (touchAppend.mpr (Or.inl ha))

theorem Agrees.right (h : Agrees r (xs ++ ys) m out) : Agrees r ys m out :=
  fun a ha => h a (touchAppend.mpr (Or.inr ha))

theorem Agrees.trans (h : Agrees r xs m mid) (j : Agrees r xs mid out) :
    Agrees r xs m out := fun a ha => (j a ha).trans (h a ha)

theorem Stable.right (h : Stable r xs m mid) (d : Apart r xs ys) :
    Agrees r ys m mid := fun a ha => h a (fun hx => d a hx ha)

theorem Stable.left (h : Stable r ys m mid) (d : Apart r xs ys) :
    Agrees r xs m mid := fun a ha => h a (d a ha)

theorem Stable.append (h : Stable r xs m mid) (j : Stable r ys mid out) :
    Stable r (xs ++ ys) m out := by
  intro a ha
  exact (j a (fun hy => ha (touchAppend.mpr (Or.inr hy)))).trans
    (h a (fun hx => ha (touchAppend.mpr (Or.inl hx))))

theorem Effect.join (d : Apart r xs ys)
    (h : Effect s r xs m mid) (j : Effect s r ys mid out) :
    Effect s r (xs ++ ys) m out := by
  refine ⟨h.frame.append j.frame, ?_⟩
  intro z hz a ha
  rcases List.mem_append.mp ha with l | r
  · exact h.pages z ((j.frame.left d).trans hz.left) _ l
  · exact j.pages z hz.right _ r

theorem unvisited (s : Store) (r : Plan) (m : Memory) :
    Effect s r [] m m := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro _ _ p h
  cases h

theorem fetchFrame (m : Memory) (p : Page) : Stable r [p] m (fetch m p) :=
  fun _ ha => putOther _ _ (fun e => ha (.inl (List.mem_singleton.mpr e)))

theorem finishFrame {bs : Bytes} (req : r.request p = some q) :
    Stable r [p] m (finish r m p q bs) := by
  intro a h
  have old : a ≠ p := fun e => h (.inl (List.mem_singleton.mpr e))
  have new : a ≠ q := by
    intro e
    subst a
    exact h (.inr ⟨p, .head _, req⟩)
  unfold finish install
  rw [putOther _ _ new]
  split <;> exact putOther _ _ old

theorem finishCells {bs : Bytes} (ne : p ≠ q)
    (read : m p = ⟨s p, 1, 0, 0, 0⟩) (grant : m q = initial s q) :
    finish r m p q bs p = retired r s p ∧
    finish r m p q bs q = ⟨some bs, 0, 1, 0, 0⟩ := by
  unfold finish install retired
  rw [putOther _ _ ne, putSelf]
  have memberEq : member r m p = r.uncommitted p := by
    rw [member, read]
    cases r.uncommitted p <;> rfl
  rw [memberEq]
  cases h : r.uncommitted p
  · change enqueue m p p = _ ∧
      { enqueue m p q with bytes := some bs, installed :=
        (enqueue m p q).installed + 1 } = _
    unfold enqueue
    rw [putSelf, putOther _ _ (Ne.symm ne), read, grant]
    exact ⟨rfl, rfl⟩
  · change release m p p = _ ∧
      { release m p q with bytes := some bs, installed :=
        (release m p q).installed + 1 } = _
    unfold release
    rw [putSelf, putOther _ _ (Ne.symm ne), read, grant]
    exact ⟨rfl, rfl⟩

theorem readOnce (old : m p = initial s p) : fetch m p p = ⟨s p, 1, 0, 0, 0⟩ := by
  unfold fetch
  rw [putSelf, old]
  rfl

end Reloc
