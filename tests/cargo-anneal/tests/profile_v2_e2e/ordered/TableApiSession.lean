-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiSessionSpec
import TableApiBound
import TableApiCursor

namespace TableApi
open Spec Dispatch Point

variable {f : Bool} {c : Config} {cmp : Compare} {s : Store} {d : Nat}
  {t : View} {w : Scan.World} {g : Gap Bytes} {xs l r : List Entry}

private theorem notFound {q : Bytes} (miss : lookup q xs = none) :
    ∀ v, (q, v) ∉ xs := by
  induction xs with
  | nil => exact fun _ h => List.not_mem_nil h
  | cons a xs ih =>
    obtain ⟨k, x⟩ := a
    rw [lookup] at miss
    split at miss
    · cases miss
    next ne =>
      intro v mem
      cases mem with
      | head => exact ne rfl
      | tail _ h => exact ih miss v h

private theorem sameSide {q : Bytes} (order : KeyOrder c cmp)
    (miss : lookup q xs = none) (gap : g = .before q ∨ g = .afterKey q)
    (e : Entry) (mem : e ∈ xs) :
    earlier cmp e (.before q) = earlier cmp e g ∧
    earlier cmp e (.afterKey q) = earlier cmp e g := by
  have same : earlier cmp e (.before q) = earlier cmp e (.afterKey q) := by
    cases h : cmp e.1 q with
    | less | greater => simp only [earlier, h]
    | equal =>
      have eq := (order.equal _ _).mp h
      exact False.elim (notFound miss e.2 (eq ▸ mem : (q, e.2) ∈ xs))
  exact gap.elim (fun h => h.symm ▸ And.intro rfl same.symm)
    (fun h => h.symm ▸ And.intro same rfl)

private theorem splitAtKey (order : KeyOrder c cmp) (rows : xs = l ++ r)
    (cut : Scan.Cut cmp g l r) : Partition cmp g xs l r := by
  subst xs
  refine ⟨rfl, cut, ?_, ?_⟩
  · intro k v q mem eq
    have either := List.mem_append.mp mem
    constructor
    · intro h; subst g
      have no : (k, v) ∉ l := fun inL => by
        have lt := cut.1 _ inL
        simp only [earlier, eq] at lt
        cases lt
      exact ⟨either.resolve_left no, no⟩
    · intro h; subst g
      have no : (k, v) ∉ r := fun inR => by
        have gt := cut.2 _ inR
        simp only [earlier, eq] at gt
        cases gt
      exact ⟨either.resolve_right no, no⟩
  · intro q miss gap
    have same := sameSide order miss gap
    exact ⟨⟨fun e h => (same e (List.mem_append.mpr (.inl h))).1.trans (cut.1 e h),
      fun e h => (same e (List.mem_append.mpr (.inr h))).1.trans (cut.2 e h)⟩,
      fun e h => (same e (List.mem_append.mpr (.inl h))).2.trans (cut.1 e h),
      fun e h => (same e (List.mem_append.mpr (.inr h))).2.trans (cut.2 e h)⟩

private theorem more (types : Types f c) (order : KeyOrder c cmp)
    (allow : List Page → Page → Bool) (small : d ≤ 128) (as : List Action) :
    let v : Scan.World := ⟨c, s, cmp, Scan.probes f c cmp, allow⟩
    ∀ p, Position.valid v d t p →
      ∃ rs z, Continue f v d t p as rs z ∧ rs.length = as.length := by
  intro v
  induction as with
  | nil => exact fun p valid => ⟨[], p, .stop valid, rfl⟩
  | cons a as ih =>
    intro p valid
    obtain ⟨q, r, next, call⟩ := (cursorLaw f c cmp types order a).2 s allow d t small p valid
    obtain ⟨rs, z, run, size⟩ := ih q next
    exact ⟨r :: rs, z, .call call run, congrArg Nat.succ size⟩

private theorem entered (types : Types f c) (order : KeyOrder c cmp)
    (allow : List Page → Page → Bool) (small : d ≤ 128) (h : Handles)
    (sum : Nat) (hi : Bool) (a : Endpoint (Key f)) (page : Bytes)
    (run : LiveBound hi f h sum a ⟨t.root, page⟩ t.rows.length)
    (whereAt : Positioned ⟨c, s, cmp, Scan.probes f c cmp, allow⟩ d t
      (target hi (encoded f a))) :
    Enter f ⟨c, s, cmp, Scan.probes f c cmp, allow⟩ d t h
      (present (header (request sum) t.root t.rows.length))
      (cached (request sum) ⟨t.root, page⟩ t.rows.length) (input f a) hi sum
      (target hi (encoded f a)) := by
  obtain ⟨created, x, left, right, rows, cut, gap, down, paths⟩ := whereAt
  refine ⟨created, ?_⟩
  cases paths with
  | inl ok =>
    obtain ⟨done, trace⟩ := ok
    exact .inl ⟨x, left, right, done, splitAtKey order rows cut, down, trace, run.1,
      fun as => more types order allow small as (.ready x left right done) gap⟩
  | inr no =>
    obtain ⟨done, q, path, denied, trace⟩ := no
    exact .inr ⟨done, q, path, denied, trace, run.2⟩

theorem session : SessionLaw := by
  intro f c cmp types order s allow d root valid small h sum w
  obtain ⟨before, tree, source, _, _, pairs, runs⟩ :=
    openLaw f c cmp types order s d root valid small h sum
  refine ⟨before, tree, source, ?_, ?_⟩
  · intro a b lo hi
    have which := runs allow _ _ lo hi
    cases root with
    | none =>
      refine ⟨pairs a b, .nil, ?_, which⟩
      intro k v
      constructor
      · intro no; cases no
      · intro impossible; cases impossible.1
    | some t =>
      have api := (Scan.family f order (types.1.trans types.2.symm)).2.2.1 s allow
      obtain ⟨sorted, _, members⟩ := api.ordered d t valid (encoded f a) (encoded f b)
      refine ⟨pairs a b, sorted, ?_, which⟩
      rw [Update.singleton]
      exact members
  · intro hi a legal
    have seek := boundLaw f c cmp types order s allow d root valid small h sum hi a legal
    cases root with
    | none => exact ⟨seek.2.1, fun act => (cursorLaw f c cmp types order act).1⟩
    | some t =>
      obtain ⟨pg, presentAt, old, init, _⟩ := source
      obtain ⟨page, read, _, run, found⟩ := seek
      have same := Option.some.inj (presentAt.symm.trans read)
      subst pg
      rw [old, init]
      rw [Update.singleton] at small
      exact entered types order allow (Nat.le_of_lt (Point.height valid small))
        h sum hi a page run found

end TableApi
