-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Enumeration
import BitmapPoolClient
import BitmapProof
import BuddyProof

namespace MVCC.BitmapPool
open Pages Buddy BitmapOps

variable {s : Store} {a b : Grid} {us vs free rest : Pool} {p : M1.Page}

theorem Give.walk {start : Grid} {initial held : Pool}
    (out : Give a p b) (past : Walk s start initial a (p :: held)) :
    Walk s start initial b held := by
  induction out with
  | clear => exact .next past .give
  | merge free _ ih => exact ih (.next past (.merge free))

theorem comparePage (p q : M1.Page) : p = q ∨ p ≠ q := by
  cases decEq p.region q.region with
  | isFalse h => exact .inr fun e => h (congrArg M1.Page.region e)
  | isTrue r =>
    cases decEq p.index q.index with
    | isFalse h => exact .inr fun e => h (congrArg M1.Page.index e)
    | isTrue i =>
      cases decEq p.order q.order with
      | isFalse h => exact .inr fun e => h (congrArg M1.Page.order e)
      | isTrue d =>
        apply Or.inl
        change M1.Page.mk p.region p.index p.order = _
        rw [r, i, d]

theorem unique {x y : M1.Page} (hy : M1.separate x y) : x ≠ y := by
  intro eq
  subst y
  have no := Nat.not_le_of_lt (positive x)
  exact hy.elim (fun h => h rfl) fun h => h.elim no no

theorem distinct (ok : Available s (us ++ free)) : free.Nodup :=
  (List.pairwise_append.mp ok.1).2.1.imp unique

theorem Lists.clear (ls : Lists a free) (p : M1.Page) :
    Lists (BitmapOps.put a p false) (p :: free) := by
  intro q
  rw [List.mem_cons]
  cases comparePage q p with
  | inl eq =>
    subst q
    exact ⟨fun _ => .inl rfl, fun _ => same a p false⟩
  | inr ne =>
    rw [different _ _ _ _ ne, ls q]
    exact ⟨Or.inr, fun h => h.resolve_left ne⟩

theorem Lists.reserve (ls : Lists a free) (ok : Available s (us ++ free))
    (idle : used a p = false) :
    ∃ rest, free.Perm (p :: rest) ∧ Lists (BitmapOps.put a p true) rest := by
  let ⟨xs, ys, split⟩ := List.mem_iff_append.mp ((ls p).mp idle)
  have perm : free.Perm (p :: (xs ++ ys)) := split ▸ List.perm_middle
  have absent := (List.nodup_cons.mp (perm.nodup_iff.mp (distinct ok))).1
  refine ⟨_, perm, ?_⟩
  intro q
  cases comparePage q p with
  | inl eq =>
    subst q
    rw [same]
    exact ⟨(fun eq => by cases eq), fun h => False.elim (absent h)⟩
  | inr ne =>
    rw [different _ _ _ _ ne, ls q, perm.mem_iff, List.mem_cons]
    exact ⟨fun h => h.resolve_left ne, Or.inr⟩

theorem Step.prepare (move : Step s a us b vs) (ls : Lists a free)
    (ok : Available s (us ++ free)) :
    ∃ rest, Lists b rest ∧ Prepare s (us ++ free) (vs ++ rest) := by
  cases move with
  | take hit =>
    let ⟨ys, perm, next⟩ := ls.reserve ok (leafHit _ _ 0 _ hit)
    exact ⟨ys, next, .reorder ((perm.append_left _).trans List.perm_middle)⟩
  | give => exact ⟨_, ls.clear _, .reorder List.perm_middle.symm⟩
  | split =>
    exact ⟨_, ls.clear _, .trans .split
      (.reorder (.cons _ List.perm_middle.symm))⟩
  | merge idle =>
    let ⟨ys, perm, next⟩ := ls.reserve ok idle
    exact ⟨ys, next, .trans (.reorder
      (.cons _ ((perm.append_left _).trans List.perm_middle))) .merge⟩
  | choose => exact ⟨_, ls, .reorder (.swap _ _ _)⟩
  | grow extra =>
    let ⟨old, length, live, unused⟩ := extra
    refine ⟨_, ls, .grow ?_ ?_⟩
    · intro n h
      cases decEq (page n).region _ with
      | isFalse ne => exact .inl (Ne.symm ne)
      | isTrue eq => exact .inr (.inr (Nat.le_trans (live n h eq) length))
    · intro q m
      have idle := (List.mem_append.mp m).elim Or.inr
        (fun m => Or.inl ((ls q).mpr m))
      cases decEq q.region _ with
      | isFalse ne => exact .inl (Ne.symm ne)
      | isTrue eq => exact .inr (.inr (Nat.le_trans (unused q idle eq) length))
  | shrink => exact ⟨_, ls, .shrink⟩

theorem Walk.prepare (walk : Walk s a us b vs) (ls : Lists a free)
    (ok : Available s (us ++ free)) :
    ∃ rest, Contents b rest ∧ Prepare s (us ++ free) (vs ++ rest) := by
  induction walk with
  | nil => exact ⟨_, ⟨ls, distinct ok⟩, .reorder (.refl _)⟩
  | next _ step first =>
    let ⟨_, old, path⟩ := first ok
    let ⟨_, updated, tail⟩ := step.prepare old.1 (ok.prepare path)
    exact ⟨_, ⟨updated, distinct ((ok.prepare path).prepare tail)⟩, .trans path tail⟩

theorem Walk.matching (walk : Walk s a us b vs) (ls : Lists a free)
    (ok : Available s (us ++ free)) (endBits : Contents b rest) :
    Prepare s (us ++ free) (vs ++ rest) := by
  let ⟨_, actual, path⟩ := walk.prepare ls ok
  have perm := enumeration actual.2 endBits.2
    (fun p => (actual.1 p).symm.trans (endBits.1 p))
  exact .trans path (.reorder (perm.append_left _))

theorem law : Law := by
  refine ⟨fun _ _ _ _ _ _ => Walk.prepare, ?_⟩
  intro size ar bits ok ls n after free
  constructor
  · intro issue
    have grant : Grant ar n free := issue.1.matching ls ok.2 issue.2
    have fresh := ok.fresh grant
    exact ⟨grant, fresh, fun _ q hp hq live => apart hp hq (fresh q live)⟩
  · intro live release
    exact release.1.matching ls (ok.release live).2 release.2

end MVCC.BitmapPool
