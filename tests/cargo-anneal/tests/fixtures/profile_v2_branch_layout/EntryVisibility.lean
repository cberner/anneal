-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryVisibilitySpec
import Decode

namespace Direct
open Spec TreeFlow TreeEdit PageLog

private theorem same (xs : List Image) {s t : Store} (agree : ∀ p, s p = t p) :
    ∀ p, visible s xs p = visible t xs p := by
  induction xs generalizing s t with
  | nil => exact agree
  | cons i _ ih =>
    obtain ⟨q, a⟩ := i
    apply ih (s := put s q a) (t := put t q a)
    intro p
    unfold put
    split
    · rfl
    · exact agree p

private theorem overwrite (s : Store) (p : Page) (a b : Option Bytes) :
    ∀ q, put (put s p a) p b q = put s p b q := by
  intro q
  unfold put
  split <;> rfl

private theorem exchange (s : Store) {p q : Page} (a b : Option Bytes)
    (ne : p ≠ q) : ∀ r, put (put s p a) q b r = put (put s q b) p a r := by
  intro r
  unfold put
  split
  · rename_i right
    split
    · rename_i left
      exact False.elim (ne (by
        cases p
        cases q
        dsimp only at left right
        rw [← left.1, ← left.2.1, ← left.2.2, right.1, right.2.1, right.2.2]))
    · rfl
  · split <;> rfl

theorem Flush.agree {xs ys} (flush : Flush xs ys) (s : Store) :
    ∀ p, visible s ys p = visible s xs p := by
  induction flush generalizing s with
  | done => exact fun _ => rfl
  | trans _ _ first last => exact fun p => (last s p).trans (first s p)
  | keep i _ ih =>
    cases i
    exact ih _
  | combine _ ih =>
    intro p
    exact (ih s p).trans (same _ (overwrite s _ _ _) p).symm
  | swap ne _ ih =>
    intro p
    exact (ih s p).trans (same _ (exchange s _ _ ne) p).symm

theorem Flush.refl (xs : List Image) : Flush xs xs := by
  induction xs with
  | nil => exact .done
  | cons i _ ih => exact .keep i ih

-- A guard may retain one leaf while every other frame unwinds.
-- Move its release past any independent prefix, leaving the rest
-- of the release sequence in place.
theorem Flush.delay (i : Image) (xs ys : List Image)
    (apart : ∀ j, j ∈ xs → i.1 ≠ j.1) :
    Flush (i :: (xs ++ ys)) (xs ++ (i :: ys)) := by
  induction xs with
  | nil => exact .refl _
  | cons j xs ih =>
    obtain ⟨p, a⟩ := i
    obtain ⟨q, b⟩ := j
    exact .swap (apart _ (.head _))
      (.keep _ (ih fun k hk => apart _ (.tail _ hk)))

private theorem observed {c : Config} {d : Directory} {db cache : Store}
    (agree : ∀ p, cache p = db p) : Observes c d db cache := by
  have stored : ∀ h p xs, Stored c d db h p xs → Stored c d cache h p xs := by
    intro h p xs old
    obtain ⟨t, root, rows, tree, apart, order, tracked, _⟩ := old
    have valid := (Tree.tree_laws c db h t tree).2.2.2 cache (fun q _ => agree q)
    refine ⟨t, root, rows, valid, apart, order, tracked, ?_⟩
    rw [← root, Decode.reconstruct valid, ite_eq_left (Nat.lt_succ_self h)]
  refine ⟨agree, stored, ?_⟩
  intro h xs root old
  cases root with
  | none => exact old
  | some x =>
    obtain ⟨k, size, kept⟩ := old
    exact ⟨k, size, stored _ _ _ kept⟩

private theorem buffer {c : Config} {s db : Store} {rs}
    (ran : PageLog.execute c s rs = some db) :
    ∃ xs, Buffered c s rs xs := by
  induction rs generalizing s with
  | nil => exact ⟨[], .nil s⟩
  | cons r rs ih =>
    rw [PageLog.execute] at ran
    cases h : effect c s r.target r.op with
    | none => rw [h] at ran; cases ran
    | some out =>
      rw [h] at ran
      obtain ⟨xs, tail⟩ := ih (s := put s r.target out) ran
      exact ⟨_, .step h tail⟩

theorem Buffered.finish {c : Config} {s rs xs} (steps : Buffered c s rs xs) :
    PageLog.execute c s rs = some (visible s xs) := by
  induction steps with
  | nil => rfl
  | step h _ ih =>
    rw [PageLog.execute, h]
    exact ih

theorem visibility : Visibility := by
  constructor
  · intro p q a b ne
    exact .combine (.swap (Ne.symm ne) (.keep _ (.keep _ .done)))
  · intro c d s rs ids post backed
    obtain ⟨_, _, db, ran, _, _, _, holds⟩ := backed
    refine ⟨buffer ran, ?_⟩
    intro xs ys steps flushed
    refine ⟨db, holds.1, holds.2, observed ?_⟩
    rw [← Option.some.inj (steps.finish.symm.trans ran)]
    exact flushed.agree s

-- A split on a miss retires the old leaf while both new leases are
-- live. The half passed to the guard can be released last.
theorem Flush.leafSplit {p q r : Page} (a b : Bytes)
    (pr : p ≠ r) (qr : q ≠ r) (pq : p ≠ q) :
    Flush [(p, some a), (q, some b), (r, none)] [(r, none), (q, some b), (p, some a)] ∧
    Flush [(p, some a), (q, some b), (r, none)] [(r, none), (p, some a), (q, some b)] := by
  have before : Flush [(p, some a), (q, some b), (r, none)]
      [(r, none), (p, some a), (q, some b)] :=
    .trans (.keep _ (.swap qr (.refl _))) (.swap pr (.refl _))
  exact ⟨.trans before (.keep _ (.swap pq (.refl _))), before⟩

-- A rightmost append may split the parent. Its right and left
-- branches drop in that order, followed by retirement of the old
-- branch and then any higher releases. The guard owns the new leaf.
theorem Flush.parentSplit {leaf p q r : Page} (v a b : Bytes) (rest : List Image)
    (pq : p ≠ q) (apart : ∀ i, i ∈ ((p, some a) :: (q, some b) :: (r, none) :: rest) →
      leaf ≠ i.1) :
    Flush ((leaf, some v) :: (p, some a) :: (q, some b) :: (r, none) :: rest)
      ((q, some b) :: (p, some a) :: (r, none) :: (rest ++ [(leaf, some v)])) := by
  have delayed := Flush.delay (leaf, some v)
    ((p, some a) :: (q, some b) :: (r, none) :: rest) [] apart
  rw [List.append_nil] at delayed
  exact .trans delayed (.swap pq (.refl _))

theorem Flush.noReversal (p : Page) {a b : Bytes} (ne : a ≠ b) :
    ¬ Flush [(p, some a), (p, some b)] [(p, some b), (p, some a)] := by
  intro reversed
  have eq := reversed.agree (fun _ => none) p
  have here (s : Store) (v : Bytes) : put s p (some v) p = some v :=
    ite_eq_left ⟨rfl, rfl, rfl⟩
  simp only [visible, here] at eq
  exact ne (Option.some.inj eq)

end Direct
