-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SnapshotSchedule

namespace MVCC.SnapshotPages
open Reclaim Isolation PublicMap TreeStorage TableBytes
open SnapshotSchedule (file)
open Spec (View Bytes)

def root : Spec.Page := ⟨0, 0, 0⟩
def leaf : Spec.Page := ⟨0, 1, 0⟩
def data : Rows := [([1], []), ([3], [42])]
def slot := live 2 leaf 0 2
def contents : Rows := [(encode file.name, slot)]
def directory : Root := some ⟨0, 0, 1⟩
def table : Root := some ⟨1, 0, 2⟩

noncomputable def block (xs : Rows) :=
  let image := Spec.image file.format 0 xs
  image ++ List.replicate (4096 - image.length) 0

noncomputable def raw (xs : Rows) := decode (block xs)

noncomputable def pages : Store := fun p =>
  if p = 0 then some (raw contents) else if p = 1 then some (raw data) else none

def Fits (xs : Rows) := Spec.leafSize file.format xs ≤ 4096

theorem size {xs : Rows} (fits : Fits xs) : (block xs).length = 4096 := by
  unfold block
  dsimp only
  rw [List.length_append, List.length_replicate, Tree.image_length,
    Nat.add_sub_of_le fits]

theorem shape {xs : Rows} (fits : Fits xs) : (raw xs).length = 4096 := by
  rw [raw, decode, List.length_map, size fits]

theorem bytesOf {s : Store} {p : Spec.Page} {xs : Rows} (valid : p.valid) (order : p.order = 0)
    (room : Fits xs) (atPage : s (number p) = some (raw xs)) :
    Spec.storedPage file.format (store s) p (Spec.image file.format 0 xs) := by
  refine ⟨valid, by change 0 < 4096; decide,
    List.replicate (4096 - (Spec.image file.format 0 xs).length) 0, ?_, ?_, ?_⟩
  · rw [store, atPage]
    exact congrArg some (bytes _)
  · change (block xs).length = 4096 * 2 ^ p.order
    rw [size room, order]
  · change (block xs).length < 18446744073709551616
    rw [size room]
    decide

theorem topFits : Fits contents := by change 89 ≤ 4096; decide
theorem dataFits : Fits data := by change 23 ≤ 4096; decide

theorem top : Spec.leaf file.format (store pages) root contents := by
  refine ⟨(fun h => by cases h), by change 1 < 65536; decide, .cons ?_ .nil,
    ?_, ?_, 0, bytesOf ⟨by decide, by decide, by decide⟩ rfl topFits rfl⟩
  · intro _ mem
    cases mem
  · change 12 + 1 < 4294967296
    decide
  · change 13 + 76 < 4294967296
    decide

theorem values : Spec.leaf file.format (store pages) leaf data := by
  refine ⟨(fun h => by cases h), by change 2 < 65536; decide,
    .cons ?_ (.cons (fun _ h => by cases h) .nil),
    ?_, ?_, 0, bytesOf ⟨by decide, by decide, by decide⟩ rfl dataFits rfl⟩
  · intro entry mem
    rw [List.eq_of_mem_singleton mem]
    rfl
  · change 20 + 2 < 4294967296
    decide
  · change 22 + 1 < 4294967296
    decide

theorem stored : Holds file.format pages directory 0 (some ⟨root, [], contents⟩) :=
  ⟨⟨rfl, by decide, rfl⟩, ⟨rfl, top⟩, by change 1 < 2 ^ 64; decide⟩

theorem held : Holds file.format pages table 0 (some ⟨leaf, [], data⟩) :=
  ⟨⟨rfl, by decide, rfl⟩, ⟨rfl, values⟩, by change 2 < 2 ^ 64; decide⟩

theorem typed : read slot = some table :=
  recordLive _ _ _ _ ⟨by decide, by decide, by decide⟩ (by decide) (by decide)

theorem resolved : (api file).resolve pages directory = some table := by
  have actual := ((DirectoryMap.law file.format file.extra file.name _ _).1 _ _ stored).2
  change DirectoryMap.resolve file.format file.name pages directory =
    (Spec.lookup (encode file.name) contents).bind read at actual
  rw [contents, Spec.lookup, ite_eq_left rfl] at actual
  exact actual.trans typed

theorem visible {p : Nat} (hit : Live pages p) : p = 0 ∨ p = 1 := by
  obtain ⟨_, eq⟩ := hit
  by_cases a : p = 0
  · exact .inl a
  by_cases b : p = 1
  · exact .inr b
  rw [pages, ite_eq_right a, ite_eq_right b] at eq
  cases eq

theorem physical : Pages.Physical file.size pages := by
  refine ⟨by decide, ?_, ?_⟩
  · intro p blob hit
    rcases visible ⟨blob, hit⟩ with eq | eq <;> subst p
    · have atRoot : raw contents = blob := Option.some.inj hit
      rw [← atRoot]
      exact ⟨rfl, ⟨by decide, by decide, by decide⟩, (shape topFits).symm⟩
    · have atData : raw data = blob := Option.some.inj hit
      rw [← atData]
      exact ⟨rfl, ⟨by decide, by decide, by decide⟩, (shape dataFits).symm⟩
  · intro p q a b ne
    rcases visible a with e | e <;> rcases visible b with g | g <;> subst p <;> subst q
    · exact False.elim (ne rfl)
    · exact .inr (.inl (by decide))
    · exact .inr (.inr (by decide))
    · exact False.elim (ne rfl)

theorem edge {p q role next : Nat} {image}
    (source : role = 0 ∧ p = 0 ∨ role = 1 ∧ p = 1)
    (atP : pages p = some image) (link : (api file).config.links role p image next q) :
    next = 1 ∧ q = 1 := by
  have bytes : ∃ xs, node file.format image = some (.leaf xs) ∧ (role = 0 → xs = contents) := by
    rcases source with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, (here (p := root) atP).symm.trans (Decode.leaf top), fun _ => rfl⟩
    · exact ⟨_, (here (p := leaf) atP).symm.trans (Decode.leaf values), fun h => by cases h⟩
  obtain ⟨rows, decoded, dir⟩ := bytes
  rcases link with ⟨_, _, _, _, branch, _⟩ | ⟨entry, value, xs, row, b, found, mem, got, eq⟩ | bad
  · rw [decoded] at branch
    cases branch
  · cases decoded.symm.trans found
    rw [dir entry] at mem
    rw [List.eq_of_mem_singleton mem] at got
    have rootEq : some ⟨1, 0, 2⟩ = some b := Option.some.inj (typed.symm.trans got)
    cases Option.some.inj rootEq
    exact ⟨value, eq.symm⟩
  · cases bad

theorem location {role p}
    (path : Visit (api file).config.links pages (seed directory) role p) :
    role = 0 ∧ p = 0 ∨ role = 1 ∧ p = 1 := by
  induction path with
  | root entry =>
    obtain ⟨tree, eq, atP⟩ := entry
    cases Option.some.inj eq
    exact .inl ⟨rfl, atP.symm⟩
  | child _ atP link ih => exact .inr (edge ih atP link)

theorem live {p : Nat} (reached : Reach (api file).config.links pages (seed directory) p) :
    Live pages p := by
  obtain ⟨role, path⟩ := reached
  have bound := location path
  rcases bound with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨_, rfl⟩

theorem tableReached : Reach (api file).config.links pages (seed directory) 1 :=
  ⟨1, .child (.root ⟨⟨0, 0, 1⟩, rfl, rfl⟩)
    (show pages 0 = some (raw contents) from rfl)
    (.inr (.inl ⟨rfl, rfl, contents, (encode file.name, slot), ⟨1, 0, 2⟩,
      (here (p := root) rfl).symm.trans (Decode.leaf top), .head _, typed, rfl⟩))⟩

end MVCC.SnapshotPages
