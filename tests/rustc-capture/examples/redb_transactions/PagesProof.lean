-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Pages

namespace MVCC
variable {s t u : Store} {links : Links} {r r' : Roots} {p q : Nat}

theorem Reach.root (h : r p) : Reach links s r p := ⟨_, .root h⟩

theorem Reach.mono (h : Reach links s r p) (incl : ∀ x, r x → r' x) :
    Reach links s r' p := by
  rcases h with ⟨role, path⟩
  refine ⟨role, ?_⟩
  induction path with
  | root entry => exact .root (incl _ entry)
  | child _ read edge ih => exact .child ih read edge

theorem Frame.refl (links : Links) (r : Roots) (s : Store) :
    Frame links r s s := fun _ _ => rfl

theorem Frame.narrow (f : Frame links r s t) (incl : ∀ x, r' x → r x) :
    Frame links r' s t := fun _ reach => f _ (reach.mono incl)

-- Reconstruct every path, in both directions. In particular, a changed
-- child pointer cannot make a new page reachable from an old root.
theorem Frame.along {role} (f : Frame links r s t) (h : Visit links s r role p) :
    Visit links t r role p := by
  induction h with
  | root entry => exact .root entry
  | child parent read edge ih =>
    exact .child ih ((f _ ⟨_, parent⟩).trans read) edge

theorem Frame.against {role} (f : Frame links r s t) (h : Visit links t r role p) :
    Visit links s r role p := by
  induction h with
  | root entry => exact .root entry
  | child _ read edge ih => exact .child ih ((f _ ⟨_, ih⟩).symm.trans read) edge

theorem Frame.forward (f : Frame links r s t) (h : Reach links s r p) :
    Reach links t r p := by
  let ⟨_, path⟩ := h
  exact ⟨_, f.along path⟩

theorem Frame.back (f : Frame links r s t) (h : Reach links t r p) :
    Reach links s r p := by
  let ⟨_, path⟩ := h
  exact ⟨_, f.against path⟩

theorem Frame.trans (f : Frame links r s t) (g : Frame links r t u) :
    Frame links r s u := fun _ h => (g _ (f.forward h)).trans (f _ h)

theorem Frame.covered (f : Frame links r s t) (h : Covered links s r) :
    Covered links t r := by
  intro x hx
  have path := f.back hx
  let ⟨raw, read⟩ := h _ path
  exact ⟨raw, (f _ path).trans read⟩

theorem Frame.preserves (f : Frame links r s t) (h : Covered links s r) :
    Preserves links r s t := by
  refine ⟨f, f.covered h, fun _ => ⟨f.back, f.forward⟩,
    fun _ _ => ⟨f.against, f.along⟩, ?_⟩
  intro x hx role next y
  unfold Edges
  rw [f _ hx]

namespace Pages
variable {size : Nat} {raw : Blob}

theorem positive (a : M1.Page) : a.start < a.stop := by
  unfold M1.Page.start M1.Page.stop
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))

theorem Separate.symm (h : Separate p q) : Separate q p := by
  cases h with
  | inl r => exact .inl (Ne.symm r)
  | inr other => exact .inr (Or.symm other)

theorem Separate.distinct (h : Separate p q)
    (region : (page p).region = (page q).region) :
    (page p).start ≠ (page q).start := by
  intro same
  cases h.resolve_left (fun ne => ne region) with
  | inl before =>
    rw [← same] at before
    exact Nat.not_le_of_lt (positive _) before
  | inr before =>
    rw [same] at before
    exact Nat.not_le_of_lt (positive _) before

theorem Separate.ne (h : Separate p q) : p ≠ q := by
  intro eq
  subst q
  exact h.distinct rfl rfl

theorem Fresh.vacant (f : Fresh s p) : s p = none := by
  cases h : s p with
  | none => rfl
  | some raw => exact False.elim ((f _ ⟨_, h⟩).ne rfl)

theorem Fresh.directory (f : Fresh s p) {d} (hd : Backed s d) :
    M1.Fresh d (page p) := by
  intro a node atA
  let ⟨q, live, eq⟩ := hd _ _ atA
  rw [← eq]
  exact f _ live

theorem Physical.grants (h : Physical size s) : Grants s := by
  refine ⟨?_, fun p f => ⟨f.vacant, fun _ => f.directory⟩, ?_⟩
  · intro d hd a b x y ax by' ne
    let ⟨p, hp, pa⟩ := hd _ _ ax
    let ⟨q, hq, qb⟩ := hd _ _ by'
    subst a
    subst b
    exact h.2.2 _ _ hp hq (fun eq => ne (congrArg page eq))
  · intro p q hp hq reg same
    cases Nat.decEq p q with
    | isTrue eq => exact eq
    | isFalse ne => exact False.elim ((h.2.2 _ _ hp hq ne).distinct reg same)

theorem atPut (s : Store) (p : Nat) (v : Option Blob) : put s p v p = v :=
  ite_eq_left rfl

theorem away (s : Store) {p q : Nat} (v : Option Blob) (ne : q ≠ p) :
    put s p v q = s q := ite_eq_right ne

theorem liveAway (live : Live s q) (v : Option Blob) (ne : q ≠ p) :
    Live (put s p v) q := by
  let ⟨_, read⟩ := live
  exact ⟨_, (Pages.away s v ne).trans read⟩

theorem putFrame (v : Option Blob) (off : ¬Reach links s r p) :
    Frame links r s (put s p v) := by
  intro q reach
  exact away s v fun eq => off (eq ▸ reach)

theorem Physical.clear (h : Physical size s) (cover : Covered links s r)
    (live : Live s p) (off : ¬Reach links s r p) : Clear links r s p := by
  intro q reach
  exact h.2.2 p q live (cover q reach) fun eq => off (eq.symm ▸ reach)

theorem Physical.insert (h : Physical size s) (fresh : Fresh s p)
    (shape : Shape size p raw) : Physical size (put s p (some raw)) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro q bs read
    cases Nat.decEq q p with
    | isTrue eq =>
      subst q
      rw [atPut] at read
      rw [← Option.some.inj read]
      exact shape
    | isFalse ne => exact h.2.1 _ _ ((away _ _ ne).symm.trans read)
  · intro a b ha hb ne
    let ⟨x, ax⟩ := ha
    let ⟨y, by'⟩ := hb
    cases Nat.decEq a p with
    | isTrue eq =>
      subst a
      exact fresh _ ⟨_, (away _ _ (Ne.symm ne)).symm.trans by'⟩
    | isFalse ap =>
      have old : Live s a := ⟨_, (away _ _ ap).symm.trans ax⟩
      cases Nat.decEq b p with
      | isTrue eq =>
        subst b
        exact (fresh _ old).symm
      | isFalse bp =>
        exact h.2.2 _ _ old ⟨_, (away _ _ bp).symm.trans by'⟩ ne

theorem Physical.restrict (h : Physical size s)
    (kept : ∀ p raw, t p = some raw →
      ∃ old, s p = some old ∧ old.length = raw.length) : Physical size t := by
  refine ⟨h.1, ?_, ?_⟩
  · intro q bs read
    let ⟨_, old, same⟩ := kept _ _ read
    let ⟨canonical, valid, len⟩ := h.2.1 _ _ old
    exact ⟨canonical, valid, len.trans same⟩
  · intro a b ha hb ne
    let ⟨_, ax⟩ := ha
    let ⟨_, by'⟩ := hb
    let ⟨_, oldA, _⟩ := kept _ _ ax
    let ⟨_, oldB, _⟩ := kept _ _ by'
    exact h.2.2 _ _ ⟨_, oldA⟩ ⟨_, oldB⟩ ne

theorem Physical.write (h : Physical size s) (live : Live s p)
    (sized : capacity size p = raw.length) :
    Physical size (put s p (some raw)) := by
  apply h.restrict
  intro q bs read
  cases Nat.decEq q p with
  | isFalse ne => exact ⟨bs, (away _ _ ne).symm.trans read, rfl⟩
  | isTrue eq =>
    subst q
    rw [atPut] at read
    let ⟨_, old⟩ := live
    rw [← Option.some.inj read]
    exact ⟨_, old, (h.2.1 _ _ old).2.2.symm.trans sized⟩

theorem Physical.free (h : Physical size s) (p : Nat) :
    Physical size (put s p none) := by
  apply h.restrict
  intro q bs read
  cases Nat.decEq q p with
  | isFalse ne => exact ⟨bs, (away _ _ ne).symm.trans read, rfl⟩
  | isTrue eq =>
    subst q
    rw [atPut] at read
    cases read

end Pages
end MVCC
