-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicMapClient
import DirectoryMapProof
import PhysicalDriverProof

namespace MVCC.PublicMap
open Isolation TableBytes TreeStorage

variable {f : File} {s t : Store} {r u : Root} {h : Nat} {v : Option Spec.View}
  {db : Spec.Store} {xs ys : Rows}

theorem rows (v : Option Spec.View) : Update.rows v = DirectoryMap.rows v := by
  cases v with
  | none => rfl
  | some x => exact Tree.contents_one x

theorem Image.holds (image : Image f s r db h v) : Holds f.format s r h v := by
  refine ⟨image.header, ?_⟩
  cases v with
  | none => exact image.valid
  | some x =>
    have count := image.count
    rw [rows] at count
    have tree : Spec.WellFormedTree f.format db h x := image.valid
    exact ⟨(Tree.tree_laws _ _ _ _ tree).2.2.2 _ (image.bytes x rfl), count⟩

theorem unique (a : Tree f s r xs) (b : Tree f s r ys) : xs = ys := by
  obtain ⟨_, _, old, rfl⟩ := a
  obtain ⟨_, _, new, rfl⟩ := b
  exact congrArg DirectoryMap.rows (one old new).2

theorem empty (f : File) (s : Store) : Tree f s none [] :=
  ⟨0, none, ⟨trivial, rfl⟩, rfl⟩

theorem Image.tree (image : Image f s r db h v) : Tree f s r (Update.rows v) :=
  ⟨h, v, image.holds, (rows v).symm⟩

theorem stable (old : (api f).represents s r xs)
    (frame : Frame (api f).config.links (seed r) s t) : (api f).represents t r xs := by
  obtain ⟨h, v, stored, eq⟩ := old
  have same : (api f).resolve t r = (api f).resolve s r :=
    (DirectoryMap.law _ _ _ s r).2.1 t frame
  unfold Api.represents
  rw [same]
  exact ⟨h, v, kept stored (fun p visit => frame p (DirectoryMap.downstream visit)), eq⟩

theorem observe (tree : Tree f s r xs) (q : Query) :
    (api f).traverse s r q ((api f).expected xs q) := by
  obtain ⟨h, v, stored, rfl⟩ := tree
  refine ⟨h, ?_⟩
  intro fuel enough
  change query f s r q fuel = _
  rw [query, decodeTree_eq stored fuel enough]
  cases q <;> rfl

theorem optionBytes (v : Option Blob) : (v.map encode).map decode = v := by
  cases v with
  | none => rfl
  | some x => exact congrArg some (blob x)

theorem different {k q : Blob} (ne : k ≠ q) : encode k ≠ encode q := by
  intro eq
  exact ne ((blob k).symm.trans ((congrArg decode eq).trans (blob q)))

theorem changed {key : Blob} {value old : Option Blob}
    (change : Changed f s r xs key value old t u ys) :
    Tree f t u ys ∧ old = get xs key ∧
    ∀ k, get ys k = if decide (k = key) then value else get xs k := by
  obtain ⟨src, n, before, dst, level, after, _, rfl, written, header, bytes,
    count, rfl⟩ := change
  have result : Image f t u dst level after := ⟨header, written.valid, count, bytes⟩
  refine ⟨result.tree, ?_, ?_⟩
  · rw [get, written.old, optionBytes]
  · intro k
    by_cases eq : k = key
    · subst k
      rw [get, written.current, optionBytes, ite_eq_left (decide_eq_true rfl)]
    · unfold get
      rw [written.others _ (different eq)]
      simp only [decide_eq_false eq, Bool.false_eq_true, ite_false]

theorem moved (original : Tree f s r xs) (move : Moved f s r t u) :
    Tree f t u xs := by
  cases move with
  | inl vacant =>
    rw [vacant.1] at original
    rw [unique original (empty _ _), vacant.2]
    exact empty _ _
  | inr moved =>
    obtain ⟨src, n, v, plan, mem, old, result, header, bytes⟩ := moved
    rw [unique original old.tree]
    have after : Image f t u (Reloc.store mem) n
        (some (Spec.relocate (Reloc.address plan mem) v)) :=
      ⟨header, result.valid, old.count, bytes⟩
    exact after.tree

theorem laws (f : File) : Laws (api f) := by
  refine ⟨fun _ => rfl,
    fun s t r => (DirectoryMap.law f.format f.extra f.name s r).2.1 t,
    fun _ _ _ _ => stable, ?_, fun _ _ _ => observe,
    fun _ _ _ _ _ _ _ _ _ _ => changed, fun _ _ _ _ _ => moved⟩
  intro s t r xs tree frame
  obtain ⟨n, v, held, eq⟩ := tree
  exact ⟨n, v, kept held frame, eq⟩

theorem law : Law := by
  intro f
  refine ⟨laws f, ?_, fun _ _ _ _ _ => Image.holds⟩
  intro pool bits init
  exact PhysicalDriver.starts ⟨⟨init.1, init.2.1, empty f _⟩, rfl, init.2.2⟩

end MVCC.PublicMap
