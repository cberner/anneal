-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiMapSpec
import MultiGroupLaws

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

private theorem sizeLaw (n) : size n := ⟨rfl, rfl, rfl, rfl⟩

private theorem allLaw (n) : All n := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem halfLaw (n f a b) : Half n f a b := by
  cases f <;> exact ⟨rfl, rfl, rfl⟩

private theorem boundsLaw (n f a b) : Bounds n f a b := by
  cases f <;> cases a <;> cases b <;> exact ⟨rfl, rfl, rfl⟩

private theorem missing (n f k) : Missing n (value f k) := by
  refine ⟨?_, count _ _ _, finished _ _ _, ?_⟩
  · cases f <;> exact ⟨rfl, rfl, rfl⟩
  · intro d
    cases d <;> exact ⟨count _ _ _, ⟨rfl, .done 28 rfl rfl⟩, ⟨rfl, .done 6 rfl rfl⟩⟩

private theorem hit {f} (n) (k : Key f) (g bs raw xs) (group : Group f)
    (repr : Represents g bs xs group) : Hit n (value f k) g bs raw group xs := by
  refine ⟨opening.builds _ _ _ _ _, ?_, ?_, ?_⟩
  · cases f <;> exact ⟨rfl, rfl, rfl⟩
  · cases group with
    | leaf key m fits =>
      rw [← repr.1]
      exact count _ _ _
    | branch i t sum src fits =>
      have len := congrArg List.length repr
      rw [List.length_map] at len
      rw [← len]
      exact count _ _ _
  · intro ds
    cases group with
    | leaf key m fits => exact inlineLaw _ _ _ _ _ (Nat.zero_le _) fits ds
    | branch i _ _ _ fits => exact valuesLaw _ i _ ds fits

private theorem lookup {q raw : Bytes} (contents : Bytes → List Bytes) (rows : List Entry)
    (h : Spec.lookup q rows = some raw) :
    atKey q (rows.map fun e => (e.1, contents e.2)) = contents raw := by
  induction rows with
  | nil => cases h
  | cons e rows ih =>
    cases e with
    | mk k v =>
      rw [Spec.lookup] at h
      rw [List.map_cons, atKey]
      by_cases same : q = k
      · rw [ite_eq_left same] at h
        rw [ite_eq_left same, Option.some.inj h]
      · rw [ite_eq_right same] at h
        rw [ite_eq_right same]
        exact ih h

theorem reads {f} (s : Snapshot f) : Reads s := by
  refine ⟨sizeLaw _, allLaw _, halfLaw _ _, ?_, ?_⟩
  · intro a b
    exact ⟨boundsLaw _ _ _ _, fun lo hi => Multi.law.traversal _ _ _ _ lo hi _⟩
  · intro k
    refine ⟨fun _ => missing _ _ _, ?_⟩
    intro g bs raw backed stored eq
    unfold Snapshot.rows
    rw [lookup _ _ eq]
    exact hit _ _ _ _ _ _ _ (s.format g bs _ backed stored)

end TableProgress.Multi.Map
