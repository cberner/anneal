-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocChildren
import RelocSkip

namespace Reloc
open Spec

variable {c : Config} {s : Store} {r : Plan}
    {p q : Page} {m mid : Memory} {t : View} {h : Nat} {src buf : Bytes}

theorem extentBound (support : Supported c) (valid : p.valid)
    (len : src.length = extent c p) : src.length < 2^63 := by
  rw [len]
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) valid.2.1
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul support.1 pow) (by decide)

theorem missEffect (tree : WellFormedTree c s h t)
    (grants : Grants c s r t.pages) (fresh : Agrees r t.pages (initial s) m)
    (miss : r.request t.root = none) :
    Effect s r t.pages m (fetch m t.root) := by
  have sep := apart (xs := [t.root]) (ys := t.below) grants (pairs tree)
  have frame := fetchFrame (r := r) m t.root
  refine ⟨fun a no => frame a (fun h => no (touchAppend.mpr (Or.inl h))), ?_⟩
  intro z hz
  have quiet := ((Agrees.right (xs := [t.root]) (ys := t.below) fresh).trans
    (frame.right sep)).trans (Agrees.right (xs := [t.root]) (ys := t.below) hz)
  have read := (hz t.root (Or.inl (.head _))).trans
    (readOnce (fresh _ (Or.inl (.head _))))
  exact skipped tree quiet read (Nat.le_refl _) (fun _ => miss)
    (fun _ req => nomatch miss.symm.trans req)

theorem copyArgs (support : Supported c) (grants : Grants c s r t.pages)
    (fresh : Agrees r t.pages (initial s) m) (req : r.request t.root = some q)
    (read : s t.root = some src) (len : src.length = extent c t.root) :
    CopyArgs r m t.root q src := by
  obtain ⟨_, order, reserved, ⟨old, grant, size⟩, sep⟩ :=
    grants.reserved _ (.head _) _ req
  have valid := (grants.mapKeys t.root (by rw [Plan.mapKey, req]; rfl)).1
  refine ⟨?_, extentBound support valid len,
    grants.mapKeys.safe (.head _) valid, grants.setKeys.safe (.head _) valid,
    req, reserved, old, ?_, ?_⟩
  · rw [store, fresh _ (Or.inl (.head _))]
    exact read
  · rw [store, fetch, putOther _ _ (distinct (sep _ (.head _))),
      fresh _ (Or.inr ⟨_, .head _, req⟩)]
    exact grant
  · rw [size, len, extent, extent, order]

-- The live root and its grant surround the children's work. After that
-- work the old page is freed or queued, then the owner installs the new
-- buffer. Neither operation can touch a descendant or its grant.
theorem completed (d : Apart r [t.root] t.below) (grants : Grants c s r t.pages)
    (fresh : Agrees r t.pages (initial s) m) (req : r.request t.root = some q)
    (read : s t.root = some src) (below : Effect s r t.below (fetch m t.root) mid)
    (copied : ∀ z, Agrees r t.below mid z → selected r z t.root = some q →
      Copied (address r z) src (some buf) ∧ Slots r z t.root src buf) :
    let out := finish r mid t.root q buf
    Effect s r t.pages m out ∧ (out t.root).reads = 1 := by
  have sep := (grants.reserved _ (.head _) _ req).2.2.2.2
  have ne := distinct (sep _ (.head _))
  have one : Touch r [t.root] t.root := Or.inl (.head _)
  have new : Touch r [t.root] q := Or.inr ⟨_, .head _, req⟩
  have seen := (below.frame.left d _ one).trans
    (readOnce (fresh _ (Or.inl (.head _))))
  have reserved : mid q = initial s q := by
    rw [below.frame.left d _ new, fetch, putOther _ _ ne,
      fresh _ (Or.inr ⟨_, .head _, req⟩)]
  have cells := finishCells (r := r) (bs := buf) (Ne.symm ne) seen reserved
  have once : (finish r mid t.root q buf t.root).reads = 1 := by
    rw [cells.1, retired]
    split <;> rfl
  have frame := finishFrame (bs := buf) (m := mid) req
  refine ⟨⟨?_, ?_⟩, once⟩
  · intro a no
    have untouched : ¬Touch r [t.root] a :=
      fun h => no (touchAppend.mpr (Or.inl h))
    exact (frame a untouched).trans
      (((fetchFrame m t.root).append below.frame) a no)
  · intro z hz a ha
    have keep := (frame.right d).trans (Agrees.right (xs := [t.root]) (ys := t.below) hz)
    rcases List.mem_cons.mp ha with e | child
    · subst a
      have old := hz t.root (Or.inl (.head _))
      have rd := (congrArg Cell.reads old).trans once
      have selectedRoot : selected r z t.root = some q := by
        rw [selected, ite_eq_left rd, req]
      have dest := (hz q (Or.inr ⟨_,.head _,req⟩)).trans cells.2
      refine ⟨Nat.le_of_eq rd, ?_, ?_, ?_⟩
      · rw [selectedRoot]
        exact old.trans cells.1
      · intro b got
        cases req.symm.trans got
        rw [ite_eq_left rd, store, dest]
      · intro data atRoot
        cases atRoot.symm.trans read
        have eq : address r z t.root = q := by rw [address, selectedRoot]; rfl
        have stored : store z q = some buf := congrArg Cell.bytes dest
        obtain ⟨copy, slots⟩ := copied z keep selectedRoot
        rw [eq, stored]
        exact ⟨copy, buf, rfl, slots⟩
    · exact below.pages z keep _ child

theorem descent (k : Kind) (root : Data) (r : Plan)
    (support : Supported c) (tree : WellFormedTree c s h t) :
    Descent k c root s r t := by
  induction h generalizing t <;> intro m grants fresh
  all_goals
    obtain ⟨valid, src, read, size⟩ := rootData tree
    have sep := pairs tree
    have d := apart (xs := [t.root]) (ys := t.below) grants sep
    cases req : r.request t.root
    · have old := fresh _ (Or.inl (.head _))
      have fromStore : store m t.root = some src := by rw [store, old]; exact read
      exact ⟨_, missEffect tree grants fresh req, congrArg Cell.reads (readOnce old),
        fun _ => rfl, noMove fromStore (extentBound support valid size)
          (grants.mapKeys.safe (.head _) valid) req⟩
    rename_i q
    have args := copyArgs support grants fresh req read size
  · obtain ⟨_, xs, eq, _⟩ := leafData tree.2
    cases read.symm.trans eq
    have noKids : Effect s r t.below (fetch m t.root) (fetch m t.root) := by
      rw [tree.1]
      exact unvisited _ _ _
    have result := completed (buf := 1 :: xs) d grants fresh req read noKids
      (fun _ _ _ => ⟨rfl, fun bad => nomatch bad⟩)
    exact ⟨_, result.1, result.2, (fun bad => nomatch bad), leafRun args⟩
  · rename_i _ ih
    obtain ⟨vs, _, _, branch, _, _, below, _, kids⟩ := tree
    obtain ⟨_, b, roots, eq, _⟩ := branchData branch (Decode.roots kids)
    cases read.symm.trans eq
    have g := grants.restrict (xs := t.below) (fun _ h => .tail _ h)
    have a := (List.pairwise_cons.mp sep).2
    have f := (Agrees.right (xs := [t.root]) (ys := t.below) fresh).trans
      ((fetchFrame m t.root).right d)
    rw [below] at g a f
    obtain ⟨mid, buf, sub, loop, bytes⟩ :=
      branchChildren (p := t.root) (q := q) args.remove roots
        (fun v hv => ih (kids v hv)) g a f
    rw [← below] at sub bytes
    have result := completed (buf := buf) d grants fresh req read sub (by
      intro z hz sel
      obtain ⟨stored, visits⟩ := bytes z hz
      rw [stored]
      exact ⟨b.copied, b.slots (by rw [sel]; exact visits)⟩)
    exact ⟨_, result.1, result.2, (fun bad => nomatch bad),
      branchRun args b.rawKeys b.bound loop⟩

end Reloc
