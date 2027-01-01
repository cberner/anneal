-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiStorageSpec
import MultiGrow
import MultiShrink
import MultiFrames
import MultiWalk
import Init.RCases
import Init.Data.List.TakeDrop

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

variable {c : Config} {cmp : Compare} {k : Bytes}

-- The outer edit replaces a group. The inner one either inserts at
-- the same kind of cut or erases its first remaining entry.
private theorem descend (ord : KeyOrder c cmp) (l r : List Entry) (v)
    (lo : ∀ e, e ∈ l → c.lt e.1 k) :
    edit cmp k v (l ++ r) = l ++ edit cmp k v r := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.cons_append, edit, (ord.greater ..).mpr (lo e (.head _))]
    exact congrArg (List.cons e) (ih (fun x h => lo _ (.tail _ h)))

theorem replaceGroup (ord : KeyOrder c cmp) (k old new) :
    Replaced c cmp k old new := by
  intro l r lo _
  rw [descend ord _ _ _ lo, edit, (ord.equal k k).mpr rfl]
  rfl

private theorem beforeCut (c : Config) (k : Bytes) (l : List Bytes)
    (lo : ∀ x, x ∈ l → c.lt x k) :
    ∀ e, e ∈ entries l → c.lt e.1 k := by
  induction l with
  | nil => exact fun _ h => nomatch h
  | cons x xs ih =>
    intro e h
    change e ∈ (x, []) :: entries xs at h
    cases h with
    | head => exact lo x (.head _)
    | tail _ m => exact ih (fun a ha => lo a (.tail _ ha)) _ m

theorem memberEdits {l r} (ord : KeyOrder c cmp) (cut : Split c l r k) :
    edit cmp k (some []) (entries (l ++ r)) = entries (l ++ k :: r) ∧
    edit cmp k none (entries (l ++ k :: r)) = entries (l ++ r) := by
  have lo := beforeCut c k l cut.2.1
  have eq : entries (l ++ r) = entries l ++ entries r := List.map_append
  have mid : entries (l ++ k :: r) = entries l ++ (k, []) :: entries r := List.map_append
  rw [eq, mid, descend ord _ _ _ lo, descend ord _ _ _ lo]
  constructor
  · cases r with
    | nil => rfl
    | cons x xs =>
      rw [entries, entries, List.map_cons, edit, (ord.less k x).mpr (cut.2.2.1 _ (.head _))]
      rfl
  · rw [edit, (ord.equal k k).mpr rfl]
    rfl

theorem transitions : Transitions := by
  intro c ck d cv f a b p l r keys vals _ _ cut
  intro xs ys n _ fits _
  intro before after decode raw old original copied added read
  obtain ⟨ins, del⟩ := memberEdits vals cut
  have member : added = entries ys := by
    unfold added
    change edit cv (bytes f b) (some []) (decode old) = _
    rw [read]
    exact ins
  have bound : xs.length + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.succ_le_succ (effects p cut).2.2.2.2.2.2) fits
  refine ⟨rfl, member, replaceGroup keys _ _ _, ?_, ?_⟩
  · intro req cap room
    exact promotionLaw _ _ _ _ _ _ _ _ _ _ fits bound room
  intro i stored current erased
  have post : current = entries ys := stored.trans member
  have removed : erased = entries xs := by
    unfold erased
    rw [post]
    exact del
  refine ⟨post, removed, ?_, ?_⟩
  · intro ds
    apply valuesLaw _ _ _ ds
    rw [stored, member, entries, List.length_map]
    unfold ys
    rw [List.length_append, List.length_cons, Nat.add_succ]
    unfold xs at bound
    rw [List.length_append] at bound
    exact bound
  · intro tail len sum cap placement small pageBytes saved
    obtain ⟨⟨extra, bytesEq⟩, sizeEq⟩ := placement
    refine ⟨?_, replaceGroup keys _ _ _, (reductionLaw n f a b raw tail sum xs.length len cap).2.2 small⟩
    unfold saved usedBytes pageBytes
    rw [bytesEq, sizeEq, List.take_left, removed]

end TableProgress.Multi.Map
