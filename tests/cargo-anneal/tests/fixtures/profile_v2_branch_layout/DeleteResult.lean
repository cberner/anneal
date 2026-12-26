-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeleteTreeSpec
import InsertRoot
import RemovePathProofs

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.RemovePath

variable {c : Config} {d : Directory} {s : Store}
  {pins : List Page} {p : Page} {h : Nat} {xs ys : List Entry}
  {r : Reply} {j : Job} {out : Option Node}

-- Interpret every child reply at the depth expected by its caller.
-- A pending branch holds a forest one level below that depth. Its
-- one-child form is what lets the root collapse without a unary node.
def Returned (c : Config) (d : Directory) (pins : List Page) (h : Nat)
    (xs : List Entry) : Reply → Prop
  | .tree q => At c d pins h q xs
  | .empty => h = 0 ∧ xs = []
  | .leaf job => h = 0 ∧ xs = job.a.survivorsOf job.xs ∧ xs ≠ []
  | .branch b => ∃ k, h = k + 1 ∧ Forest c d pins k b.pages b.keys xs
  | .child x => ∃ k, h = k + 1 ∧ At c d pins k x.1 xs

theorem Returned.unpin (a : Returned c d (p :: pins) h xs r) :
    Returned c (put d p out) pins h xs r := by
  cases r with
  | tree => exact At.unpin a
  | empty => exact a
  | leaf => exact a
  | branch b =>
    let ⟨k, level, forest⟩ := a
    exact ⟨k, level, forest.unpin⟩
  | child x =>
    let ⟨k, level, sub⟩ := a
    exact ⟨k, level, sub.unpin⟩

theorem Returned.finish {b : Parts} {ts : List Request} (hold : Reserved d pins)
    (forest : Forest c d pins h b.pages b.keys xs)
    (action : Finalize c d b r ts) :
    Returned c (final d ts) pins (h + 1) xs r := by
  cases action with
  | child x only =>
    rw [Parts.pages, only] at forest
    exact ⟨h, rfl, forest.only⟩
  | save => exact ⟨h, rfl, forest⟩
  | build _ _ g space => exact forest.allocate hold space.1.1

namespace Removed

theorem sub (edit : Removed j xs ys) (op : j.Open d s) : ys.Sublist xs := by
  obtain ⟨l, r, rfl, rfl⟩ := edit
  have fewer := (LeafErase.rows op.legal j.a.c).sublist
  exact ((List.Sublist.refl _).append fewer).append (List.Sublist.refl _)

theorem size (edit : Removed j xs ys) (op : j.Open d s) :
    j.xs.length ≤ xs.length ∧ ys.length + j.n = xs.length := by
  obtain ⟨l, r, rfl, rfl⟩ := edit
  have len := (LeafErase.rows op.legal j.a.c).count
  rw [LeafErase.plan_length] at len
  simp only [List.length_append]
  refine ⟨Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _), ?_⟩
  rw [Nat.add_right_comm, Nat.add_assoc _ _ j.n, Job.n, Cut.survivorsOf, len]

theorem surround (edit : Removed j xs ys) (l r : List Entry) :
    Removed j (l ++ xs ++ r) (l ++ ys ++ r) := by
  obtain ⟨a, b, rfl, rfl⟩ := edit
  exact ⟨l ++ a, b ++ r, by simp only [List.append_assoc],
    by simp only [List.append_assoc]⟩

end Removed

theorem eraseLeaf (law : PageLog.DeleteLaw) (bounds : FillBounds.Erase)
    (base : Inputs j.a.c d s) (op : j.Open d s)
    (hold : Reserved d pins) (off : j.a.p ∉ pins) :
    Returned j.a.c (final d j.requests) pins 0 (j.a.survivorsOf j.xs) j.reply := by
  have cut := law _ _ _ _ _ _ _ j.single base.1 base.2.1 base.2.2
    op.whereAt op.saved op.nonempty op.legal op.one
  let ⟨_, _, _, count, payload, _⟩ := cut
  have choices := bounds _ _ _ _ _ _ _ base.1 base.2.1 base.2.2
    op.whereAt op.saved op.nonempty op.legal
  have choice : j.a.choice =
      disposition j.a.c (j.a.survivorsOf j.xs).length
        (Spec.payload (j.a.survivorsOf j.xs)) :=
    congr (congrArg (disposition j.a.c) count) payload
  unfold Job.reply Job.requests
  cases eq : j.a.choice with
  | delete => exact ⟨rfl, choices.2.2.1.mp (choice.symm.trans eq)⟩
  | merge => exact ⟨rfl, rfl, (choices.2.2.2.1.mp (choice.symm.trans eq)).1⟩
  | rebuild =>
    have ne := (choices.2.2.2.2.mp (choice.symm.trans eq)).1
    unfold Cut.requests
    cases fast : Cut.fast j.allow j.own .rebuild with
    | true => exact At.leaf (here _ _ _) off ne
    | false =>
      have fresh := (op.space eq (by rw [eq]; exact fast)).1
      have reserved := hold.cons (p := j.a.p) ⟨_, op.whereAt⟩
      exact (writeLeaf reserved fresh ne).unpin

end TreeEdit
