-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocResult

namespace Reloc.Sample
open Spec Tree.Sample

-- The same two-leaf shape with and without offset tables. Vary both the
-- key and value lengths and include an empty byte value. The unused tail
-- differs from the fill in each reserved destination.
noncomputable def config : Kind → Config
  | .word => wordKeys ⟨4096, some 8, some 8, fun _ _ => False⟩
  | .bytes => byteKeys ⟨4096, none, none, fun _ _ => False⟩

def first : Kind → Entry
  | .word => (little 8 2, little 8 91)
  | .bytes => ([2, 7], [])

def second : Kind → Entry
  | .word => (little 8 5, little 8 87)
  | .bytes => ([5], [8, 9, 10])

def key : Kind → Bytes
  | .word => little 8 3
  | .bytes => [3]

def a (k : Kind) : View := ⟨page 1, [], [first k]⟩
def b (k : Kind) : View := ⟨page 2, [], [second k]⟩
def view (k : Kind) : View := ⟨page 0, [page 1, page 2], [first k, second k]⟩
def dest (i : Nat) : Page := ⟨1, i, 0⟩

def branchBytes (k : Kind) : Bytes :=
  ([2, 7, 1, 0, 9, 8, 7, 6] : Bytes) ++ little 16 11 ++ little 16 22 ++
  (page 1).encode ++ (page 2).encode ++
  (show Bytes from match k with | .word => [] | .bytes => [61, 0, 0, 0]) ++ key k

def bytesA (k : Kind) : Bytes :=
  ([1, 7, 1, 0] : Bytes) ++ (show Bytes from match k with
    | .word => []
    | .bytes => [14, 0, 0, 0, 14, 0, 0, 0]) ++ (first k).1 ++ (first k).2

def bytesB (k : Kind) : Bytes :=
  ([1, 9, 1, 0] : Bytes) ++ (show Bytes from match k with
    | .word => []
    | .bytes => [13, 0, 0, 0, 16, 0, 0, 0]) ++ (second k).1 ++ (second k).2

def padding (bs : Bytes) : Bytes := List.replicate (4096 - bs.length) 171

def source (k : Kind) : Store := fun p =>
  if p.order = 0 ∧ p.index < 3 then
    match p.region, p.index with
    | 1, _ => some (List.replicate 4096 204)
    | 0, 0 => some (branchBytes k ++ padding (branchBytes k))
    | 0, 1 => some (bytesA k ++ padding (bytesA k))
    | 0, 2 => some (bytesB k ++ padding (bytesB k))
    | _, _ => none
  else none

theorem support (k : Kind) : Supported (config k) ∧ Matches k (config k) := by
  cases k
  · exact ⟨⟨by decide, (by intro w h; cases h; decide),
      (by intro w h; cases h; decide)⟩, rfl, rfl⟩
  · exact ⟨⟨by decide, (by intro w h; cases h), (by intro w h; cases h)⟩, rfl, rfl⟩

theorem size {bs : Bytes} (h : bs.length ≤ 4096) :
    (bs ++ padding bs).length = 4096 := by
  rw [List.length_append, padding, List.length_replicate, Nat.add_sub_of_le h]

theorem stored (k : Kind) (bs : Bytes) {i : Nat} (ok : i < 1048576)
    (read : source k (page i) = some (bs ++ padding bs)) (room : bs.length ≤ 4096) :
    storedPage (config k) (source k) (page i) bs := by
  refine ⟨valid i ok, ?_, padding bs, read, ?_, ?_⟩
  · cases k <;> decide
  · rw [size room]
    cases k <;> rfl
  · rw [size room]; decide

theorem leaves (k : Kind) :
    WellFormedTree (config k) (source k) 0 (a k) ∧
    WellFormedTree (config k) (source k) 0 (b k) := by
  cases k
  · constructor
    · refine ⟨rfl, (by intro h; cases h), by decide, (.cons (fun _ h => nomatch h) .nil),
        ?_, ?_, 7, stored (i := 1) .word (bytesA .word) (by decide) rfl (by decide)⟩
      · intro x hx; cases List.eq_of_mem_singleton hx; rfl
      · intro x hx; cases List.eq_of_mem_singleton hx; rfl
    · refine ⟨rfl, (by intro h; cases h), by decide, (.cons (fun _ h => nomatch h) .nil),
        ?_, ?_, 9, stored (i := 2) .word (bytesB .word) (by decide) rfl (by decide)⟩
      · intro x hx; cases List.eq_of_mem_singleton hx; rfl
      · intro x hx; cases List.eq_of_mem_singleton hx; rfl
  · constructor
    · exact ⟨rfl, (by intro h; cases h), by decide, (.cons (fun _ h => nomatch h) .nil),
        (show 14 < 4294967296 by decide), (show 14 < 4294967296 by decide), 7,
        stored (i := 1) .bytes (bytesA .bytes) (by decide) rfl (by decide)⟩
    · exact ⟨rfl, (by intro h; cases h), by decide, (.cons (fun _ h => nomatch h) .nil),
        (show 13 < 4294967296 by decide), (show 16 < 4294967296 by decide), 9,
        stored (i := 2) .bytes (bytesB .bytes) (by decide) rfl (by decide)⟩

theorem well (k : Kind) : WellFormedTree (config k) (source k) 1 (view k) := by
  refine ⟨[a k, b k], [key k], branchBytes k, ?_, .next ?_ ?_ (.last _),
    rfl, rfl, pairs (t := Tree.Sample.root) Tree.Sample.good, ?_⟩
  · refine ⟨(by intro h; cases h), (show 1 < 65536 by decide), rfl, ?_,
      stored (i := 0) k (branchBytes k) (by decide) rfl (by cases k <;> decide),
      7, [9,8,7,6], little 16 11 ++ little 16 22, rfl, rfl, ?_⟩
    · cases k
      · intro x hx; cases List.eq_of_mem_singleton hx; rfl
      · exact (show 61 < 4294967296 by decide)
    · cases k <;> rfl
  · intro e he
    cases List.eq_of_mem_singleton he
    right
    cases k
    · change rank (little 8 2) < rank (little 8 3); decide
    · rfl
  · intro e he
    change e ∈ [second k] at he
    cases List.eq_of_mem_singleton he
    cases k
    · change rank (little 8 3) < rank (little 8 5); decide
    · rfl
  · intro v hv
    rcases List.mem_cons.mp hv with e | h
    · rw [e]; exact (leaves k).1
    · cases List.eq_of_mem_singleton h; exact (leaves k).2

-- The root and first child are committed. The second child is freed
-- immediately on a move. Every destination is uncommitted.
def plan (which : Nat → Bool) : Plan :=
  ⟨fun p => if p.region = 0 ∧ p.order = 0 ∧ p.index < 3 ∧ which p.index = true
    then some (dest p.index) else none,
    fun p => decide (p.region < 2 ∧ p.order = 0 ∧ p.index < 3 ∧
      (p.region = 1 ∨ p.index = 2))⟩

variable {k : Kind} {which : Nat → Bool} {p q : Page}

theorem requested (h : (plan which).request p = some q) :
    p = page p.index ∧ p.index < 3 ∧ q = dest p.index := by
  unfold plan at h
  dsimp only at h
  split at h
  · rename_i hp
    refine ⟨?_, hp.2.2.1, (Option.some.inj h).symm⟩
    cases p
    dsimp only at hp
    rw [hp.1, hp.2.1]; rfl
  · contradiction

theorem numbered (h : p ∈ (view k).pages) : p = page p.index := by
  rcases List.mem_cons.mp h with e | h
  · subst p; rfl
  rcases List.mem_cons.mp h with e | h
  · subst p; rfl
  cases List.eq_of_mem_singleton h
  rfl

-- The store has three live pages and three reservations, all of order
-- zero. The no_std collection keys stay within those six allocations.
theorem comparable {keys : Page → Prop}
    (sub : ∀ p, keys p → p.region < 2 ∧ p.order = 0 ∧ p.index < 3) :
    SeparateKeys keys (view k).pages := by
  intro p h
  obtain ⟨region, order, bound⟩ := sub p h
  refine ⟨⟨Nat.lt_trans region (by decide), ?_, ?_⟩, ?_⟩
  · rw [order]; decide
  · rw [Page.stop, order, Nat.pow_zero, Nat.mul_one]
    exact Nat.lt_trans bound (by decide)
  intro a ha
  have az : a.order = 0 := by
    rcases ha with mem | key
    · rw [numbered mem]; rfl
    · exact (sub a key).2.1
  by_cases same : p.region = a.region
  · rcases Nat.lt_trichotomy p.index a.index with lt | e | gt
    · refine .inr (.inr (.inl ?_))
      rw [Page.stop, Page.start, order, az, Nat.pow_zero, Nat.mul_one, Nat.mul_one]
      exact lt
    · left
      cases p; cases a
      dsimp only at same order az e
      rw [same, e, order, az]
    · refine .inr (.inr (.inr ?_))
      rw [Page.stop, Page.start, order, az, Nat.pow_zero, Nat.mul_one, Nat.mul_one]
      exact gt
  · exact .inr (.inl same)

theorem grants (k : Kind) (which : Nat → Bool) :
    Grants (config k) (source k) (plan which) (view k).pages := by
  constructor
  · apply comparable
    intro p h
    unfold Plan.mapKey at h
    cases req : (plan which).request p with
    | none => rw [req] at h; contradiction
    | some _ =>
      obtain ⟨eq, hi, _⟩ := requested req
      rw [eq]
      exact ⟨(show 0 < 2 by decide), rfl, hi⟩
  · apply comparable
    intro p h
    have f := of_decide_eq_true (show decide (p.region < 2 ∧ p.order = 0 ∧
        p.index < 3 ∧ (p.region = 1 ∨ p.index = 2)) = true from h)
    exact ⟨f.1, f.2.1, f.2.2.1⟩
  · intro p _ q h
    obtain ⟨eq, hi, e⟩ := requested h
    rw [e]
    refine ⟨⟨(show 1 < 1048576 by decide), (show 0 ≤ 20 by decide), ?_⟩, ?_, ?_,
      ⟨List.replicate 4096 204, ?_, ?_⟩, ?_⟩
    · change (p.index + 1) * 1 ≤ 1048576
      rw [Nat.mul_one]
      exact Nat.lt_trans hi (by decide)
    · exact (congrArg Page.order eq).symm
    · exact decide_eq_true (show 1 < 2 ∧ 0 = 0 ∧ p.index < 3 ∧
        (1 = 1 ∨ p.index = 2) from ⟨by decide, rfl, hi, .inl rfl⟩)
    · rw [source, ite_eq_left (show (dest p.index).order = 0 ∧
        (dest p.index).index < 3 from ⟨rfl, hi⟩)]
      rfl
    · rw [List.length_replicate]; cases k <;> rfl
    · intro a ha
      rw [numbered ha]
      exact .inl (show 1 ≠ 0 by decide)
  · intro p _ a _ sep q b h j
    obtain ⟨ep, _, eq⟩ := requested h
    obtain ⟨ea, _, eb⟩ := requested j
    rw [eq, eb]
    rw [ep, ea] at sep
    rcases sep with bad | l | r
    · exact False.elim (bad rfl)
    · exact .inr (.inl l)
    · exact .inr (.inr r)

end Reloc.Sample
