-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedViewClient
import TypedBoundsProof
import PublicIsolationProof

namespace MVCC.SharedView
open Isolation PublicMap TreeStorage PublicIsolation OrderedCalls OrderedTrees
open GuardOps (State)

variable {f : File} {x y : State} {s t : ServiceOps.State}
  {h n : Nat} {dir tree : Option Spec.View} {a : Snap}

theorem same {l r : Store} {xs : Rows}
    (typed : TypedBounds.Both f tree l r)
    (left : Calls f l tree xs) (right : Calls f r tree xs) :
    EqualCalls f tree xs l r := by
  refine ⟨typed, ?_, ?_⟩
  · intro k a b
    obtain ⟨u, first, one⟩ := left.point k a
    obtain ⟨v, second, two⟩ := right.point k b
    refine ⟨⟨u, (one _).mpr rfl⟩, ⟨v, (two _).mpr rfl⟩, ?_⟩
    intro left right seen got
    rw [(one _).mp seen, (two _).mp got]
    exact ⟨first.trans second.symm, first⟩
  · intro lo hi a b rev ds
    obtain ⟨u, first, one⟩ := left.bounds lo hi a b rev ds
    obtain ⟨v, second, two⟩ := right.bounds lo hi a b rev ds
    refine ⟨⟨u, (one _).mpr rfl⟩, ⟨v, (two _).mpr rfl⟩, ?_⟩
    intro left right seen got
    rw [(one _).mp seen, (two _).mp got]
    exact ⟨first.trans second.symm, first⟩

-- A directory child edge is also an allocator edge, even if another
-- schema would have interpreted this page differently.
theorem directoryFrame {l r : Store} {root : Root}
    (frame : Frame (api f).config.links (seed root) l r) :
    Frame (children f.format) (seed root) l r := by
  intro p reach
  rcases reach with ⟨role, visit⟩
  apply frame
  refine ⟨role, ?_⟩
  induction visit with
  | root entry => exact .root entry
  | child _ read edge parent => exact .child parent read (.inl edge)

theorem available (reader : Reader f)
    (opened : Holds f.format x.store x.current.user.root n dir)
    (view : ViewAt f x h tree) (ok : Safe f x h tree y t a) :
    ReaderAt f x n dir h tree y t a := by
  have directory : Holds f.format y.store a.root n dir := by
    have saved := opened
    rw [← ok.original] at saved
    exact kept saved (directoryFrame ok.frame.1)
  have resolved := reader.directory _ _ _ _ directory
  exact ⟨ok, directory, resolved, fun _ => reader.table _ _ _ _ _ ok.tree view.2,
    fun req raw call => ((resolved.2 req).2 raw call).trans ok.slot⟩

theorem law (readers : OrderedTrees.Law) : Law := by
  intro f x s ok mem opened
  obtain ⟨n, dir, held⟩ := opened
  obtain ⟨h, tree, view, safe, pair⟩ := PublicIsolation.law f x s ok mem
  have reader : ∀ {y t a}, Safe f x h tree y t a →
      ReaderAt f x n dir h tree y t a :=
    fun good => available (readers.2 f) held view good
  refine ⟨n, dir, h, tree, held, view,
    fun _ _ _ _ _ tail => reader (safe _ _ _ _ _ tail), ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ left right
  refine ⟨pair _ _ _ _ _ _ _ _ _ _ left right, ?_, ?_⟩
  · intro present
    have a := reader (safe _ _ _ _ _ left)
    have b := reader (safe _ _ _ _ _ right)
    have both := TypedBounds.law readers _ _ _ _ _ _ _ _ a.safe.tree b.safe.tree
    exact same both (a.present present).calls (b.present present).calls
  · intro empty
    have saved := view.1
    rw [empty] at saved
    have eq := (one saved (h := h) (k := 0) (u := none) ⟨trivial, rfl⟩).2
    exact ⟨eq, view.2.symm.trans (congrArg DirectoryMap.rows eq)⟩

end MVCC.SharedView
