-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocBuffers

namespace Reloc
open Spec

-- Split the original branch once. This includes bytes beyond the
-- serialized keys in the allocation, which must also survive the copy.
structure Branch where
  n : Nat
  pad : BitVec 8
  gap : Bytes
  sums : Bytes
  ps : List Page
  tail : Bytes
  bound : n < 65536
  gapSize : gap.length = 4
  arity : ps.length = n + 1
  sumSize : sums.length = 16 * ps.length
  valid : ∀ q, q ∈ ps → q.valid

def Branch.head (b : Branch) := [2, b.pad] ++ little 2 b.n ++ b.gap

def Branch.form (b : Branch) (sums : Bytes) (ps : List Page) :=
  b.head ++ sums ++ ps.flatMap Page.encode ++ b.tail

def Branch.raw (b : Branch) := b.form b.sums b.ps

theorem branchData {c : Config} {s : Store} {p : Page}
    {ps : List Page} {ks : List Bytes} {used : Bytes}
    (h : branch c s p ps ks used) (ok : ∀ q, q ∈ ps → q.valid) :
    p.valid ∧ ∃ b : Branch, b.ps = ps ∧ s p = some b.raw ∧
      b.raw.length = extent c p := by
  obtain ⟨_, bound, arity, _, stored, pad, gap, sums, hg, hs, e⟩ := h
  obtain ⟨valid, _, tail, read, size, _⟩ := stored
  let suffix := offsets c.keyWidth
    (8 + 24 * (ks.length + 1) + offsetBytes ks.length c.keyWidth.isSome) ks
  let b : Branch := ⟨ks.length, pad, gap, sums, ps, suffix ++ ks.flatten ++ tail,
    bound, hg, arity, hs, ok⟩
  have eq : used ++ tail = b.raw := by
    rw [e]
    simp only [b, Branch.raw, Branch.form, Branch.head, suffix, List.append_assoc]
  rw [eq] at read size
  exact ⟨valid, b, rfl, read, size⟩

theorem leafData {c : Config} {s : Store} {p : Page} {xs : List Entry}
    (h : leaf c s p xs) :
    p.valid ∧ ∃ rest, s p = some (1 :: rest) ∧
      (1 :: rest).length = extent c p := by
  obtain ⟨_, _, _, _, _, pad, valid, _, tail, read, size, _⟩ := h
  exact ⟨valid, _, read, size⟩

theorem Branch.headSize (b : Branch) : b.head.length = 8 := by
  unfold head
  rw [List.length_append, b.gapSize]
  rfl

theorem Branch.keys (b : Branch) (tail : Bytes) :
    Slice (b.head ++ tail) 2 4 (little 2 b.n) := by
  refine ⟨[2,b.pad], b.gap ++ tail, ?_, rfl, rfl⟩
  exact List.append_assoc _ _ _

theorem Branch.rawKeys (b : Branch) : Slice b.raw 2 4 (little 2 b.n) := by
  simp only [raw, form, List.append_assoc]
  exact b.keys _

theorem Branch.countEq (b : Branch) : count b.raw = b.ps.length := by
  unfold count raw form head
  rw [b.arity]
  simp only [List.append_assoc]
  exact congrArg Nat.succ (Decode.number (w := 2) b.bound _)

theorem Branch.numbers (b : Branch) : children b.raw = b.ps := by
  unfold children
  rw [b.countEq]
  simp only [raw, form, List.append_assoc, List.drop_left' b.headSize,
    List.drop_left' b.sumSize, Decode.numbers b.valid]

theorem Branch.rewrite (b : Branch) (move : Page → Page) (fresh : Bytes) :
    rewriteChildren move b.ps.length b.raw fresh =
      b.form fresh (b.ps.map move) := by
  unfold rewriteChildren
  dsimp only
  simp only [raw, form, List.append_assoc, List.take_left' b.headSize,
    List.drop_left' b.headSize, List.drop_left' b.sumSize,
    Decode.numbers b.valid, List.drop_left' (Tree.pages_length b.ps)]

def sumSlot (r : Plan) (m : Memory) (p : Page) (old : Bytes) :=
  if (selected r m p).isSome then deferred else old.take 16

def sumArray (r : Plan) (m : Memory) : List Page → Bytes → Bytes
  | [], _ => []
  | p :: ps, bs => sumSlot r m p bs ++ sumArray r m ps (bs.drop 16)

def Branch.output (b : Branch) (r : Plan) (m : Memory) :=
  b.form (sumArray r m b.ps b.sums) (b.ps.map (address r m))

variable {r : Plan} {m : Memory} {ps : List Page} {bs : Bytes}
    {i : Nat} {p q : Page}

theorem splitSums (h : bs.length = 16 * (p :: ps).length) :
    (bs.take 16).length = 16 ∧ (bs.drop 16).length = 16 * ps.length := by
  rw [List.length_cons, Nat.mul_succ] at h
  rw [List.length_take, List.length_drop, h, Nat.min_eq_left (Nat.le_add_left _ _),
    Nat.add_sub_cancel]
  exact ⟨rfl, rfl⟩

theorem slotLength (h : (bs.take 16).length = 16) :
    (sumSlot r m p bs).length = 16 := by
  unfold sumSlot
  split
  · exact Tree.little_length _ _
  · exact h

theorem sumLength (h : bs.length = 16 * ps.length) :
    (sumArray r m ps bs).length = 16 * ps.length := by
  induction ps generalizing bs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨one, rest⟩ := splitSums h
    rw [sumArray, List.length_append, slotLength one, ih rest,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem sumAt (h : bs.length = 16 * ps.length) (slot : ps[i]? = some q)
    (pre post : Bytes) :
    ((sumArray r m ps bs ++ post).drop (16 * i)).take 16 =
      if (selected r m q).isSome then deferred
      else ((bs ++ pre).drop (16 * i)).take 16 := by
  induction ps generalizing bs i with
  | nil => cases i <;> cases slot
  | cons p ps ih =>
    obtain ⟨one, rest⟩ := splitSums h
    have len : (sumSlot r m p bs).length = 16 := slotLength one
    have split : bs ++ pre = bs.take 16 ++ (bs.drop 16 ++ pre) := by
      rw [← List.append_assoc, List.take_append_drop]
    rw [sumArray, List.append_assoc, split]
    cases i with
    | zero =>
      cases slot
      rw [Nat.mul_zero, List.drop_zero, List.drop_zero, List.take_left' len,
        List.take_left' one]
      rfl
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm _ 16, ← List.drop_drop,
        List.drop_left' len, ← List.drop_drop, List.drop_left' one]
      exact ih rest slot

theorem encodedAt (slot : ps[i]? = some q) (f : Page → Page) (tail : Bytes) :
    (((ps.map f).flatMap Page.encode ++ tail).drop (8 * i)).take 8 =
      (f q).encode := by
  induction ps generalizing i with
  | nil => cases i <;> cases slot
  | cons p ps ih =>
    rw [List.map_cons, List.flatMap_cons, List.append_assoc]
    cases i with
    | zero =>
      cases slot
      exact List.take_left' (pageBytes (f _))
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm _ 8, ← List.drop_drop,
        List.drop_left' (pageBytes (f p))]
      exact ih slot

theorem Branch.copied (b : Branch) :
    Copied (address r m) b.raw (some (b.output r m)) := by
  change ∃ sums, sums.length = 16 * count b.raw ∧
    some (b.output r m) = some (rewriteChildren (address r m) (count b.raw)
      b.raw sums)
  rw [b.countEq]
  exact ⟨_, sumLength b.sumSize, congrArg some (b.rewrite _ _).symm⟩

theorem Branch.slots (b : Branch)
    (visits : ∀ q, q ∈ b.ps →
      (m q).reads = if (selected r m p).isSome then 1 else 0) :
    Slots r m p b.raw (b.output r m) := by
  intro _ i q slot
  rw [b.numbers] at slot
  refine ⟨visits q (List.mem_of_getElem? slot), ?_, ?_⟩
  · simp only [checksumAt, output, raw, form, List.append_assoc,
      ← List.drop_drop, List.drop_left' b.headSize]
    exact sumAt b.sumSize slot _ _
  · rw [b.countEq]
    have len : (sumArray r m b.ps b.sums).length = 16 * b.ps.length :=
      sumLength b.sumSize
    simp only [numberAt, output, form, List.append_assoc, ← List.drop_drop,
      List.drop_left' b.headSize, List.drop_left' len]
    exact encodedAt slot _ _

theorem Branch.unchanged (b : Branch)
    (skip : ∀ q, q ∈ b.ps → (m q).reads = 0) : b.output r m = b.raw := by
  have id : ∀ (xs : List Page) (old : Bytes), old.length = 16 * xs.length →
      (∀ q, q ∈ xs → (m q).reads = 0) →
      sumArray r m xs old = old ∧ xs.map (address r m) = xs := by
    intro xs
    induction xs with
    | nil =>
      intro old len _
      cases List.eq_nil_of_length_eq_zero len
      exact ⟨rfl, rfl⟩
    | cons a xs ih =>
      intro old len reads
      obtain ⟨sums, numbers⟩ :=
        ih _ (splitSums len).2 (fun q h => reads q (.tail _ h))
      have none : selected r m a = .none := by
        rw [selected, reads _ (.head _)]
        rfl
      rw [sumArray, sumSlot, none, sums, List.map_cons, address, none, numbers]
      exact ⟨List.take_append_drop _ _, rfl⟩
  obtain ⟨sums, numbers⟩ := id b.ps b.sums b.sumSize skip
  unfold output raw
  rw [sums, numbers]

end Reloc
