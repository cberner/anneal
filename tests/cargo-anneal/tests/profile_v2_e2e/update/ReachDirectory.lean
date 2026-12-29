-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReachNextSpec
import TreeImage
import Init.Data.List.Lemmas

namespace Update.Reach
open Spec TreeFlow TreeEdit PageLog BuilderBudget

-- The directory can track several unrelated trees. For the proof only,
-- omit branches that violate the input length limit. Every reachable
-- page remains present. Run the same edits on this smaller directory
-- to rule out a reference to an unrelated oversized branch.
def short : List Bytes → Bool
  | [] => true
  | k :: ks => decide (k.length ≤ fieldLimit) && short ks

private theorem lengthCheck (ks : List Bytes) : short ks = true ↔ Keys ks := by
  induction ks with
  | nil => exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | cons k ks ih =>
    rw [short, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · intro h a mem
      cases mem with
      | head => exact h.1
      | tail _ used => exact h.2 a used
    · intro h
      exact ⟨h k (.head _), fun _ mem => h _ (.tail k mem)⟩

def restrict (d : Directory) : Directory := fun p =>
  match d p with
  | some (.branch ps ks) => if short ks then some (.branch ps ks) else none
  | x => x

def Includes (d e : Directory) := ∀ p node, e p = some node → d p = some node

def Bounded (d : Directory) :=
  ∀ p ps ks, d p = some (.branch ps ks) → Keys ks

def Writes : List Request → Prop
  | [] => True
  | r :: rs =>
    (∀ ps ks, expected r.op = some (.branch ps ks) → Keys ks) ∧ Writes rs

variable {c : Config} {d e : Directory} {s : Store} {t : View} {h : Nat}
  {p q : Page} {ps : List Page} {ks : List Bytes} {xs : List Entry}

theorem retained (a : d p = some (.branch ps ks)) (ok : Keys ks) :
    restrict d p = some (.branch ps ks) := by
  have hs : short ks = true :=
    (lengthCheck ks).mpr ok
  unfold restrict
  rw [a]
  dsimp only
  rw [hs]
  rfl

theorem retainedLeaf (a : d p = some (.leaf xs)) :
    restrict d p = some (.leaf xs) := by
  unfold restrict
  rw [a]

theorem included (d : Directory) : Includes d (restrict d) := by
  intro p node eq
  unfold restrict at eq
  cases h : d p with
  | none => rw [h] at eq; exact eq
  | some x =>
    rw [h] at eq
    cases x with
    | leaf => exact eq
    | branch ps ks =>
      dsimp only at eq
      split at eq
      · exact eq
      · cases eq

theorem restricted (d : Directory) : Bounded (restrict d) := by
  intro p ps ks loc
  have old := included d _ _ loc
  unfold restrict at loc
  rw [old] at loc
  dsimp only at loc
  split at loc
  · rename_i ok
    exact (lengthCheck ks).mp ok
  · cases loc

theorem Includes.add (sub : Includes d e) (r : Request) :
    Includes (PageLog.advance d r) (PageLog.advance e r) := by
  intro p x eq
  unfold PageLog.advance put at *
  split at eq
  · rename_i h
    rw [ite_eq_left h]
    exact eq
  · rename_i h
    rw [ite_eq_right h]
    exact sub _ _ eq

theorem Includes.batch (sub : Includes d e) (rs : List Request) :
    Includes (final d rs) (final e rs) := by
  induction rs generalizing d e with
  | nil => exact sub
  | cons r rs ih => exact ih (sub.add r)

theorem Includes.storage (sub : Includes d e) {buf n}
    (grant : Storage c d p buf n) : Storage c e p buf n :=
  ⟨fun q node loc => grant.1 q node (sub q node loc), grant.2⟩

theorem Includes.leaf (sub : Includes d e) {g : Rebuild.Grant}
    (grant : g.Fits c d xs) : g.Fits c e xs :=
  ⟨sub.storage grant.1, grant.2⟩

theorem Includes.branch (sub : Includes d e) {g}
    (grant : Lift.storage c d g ks) : Lift.storage c e g ks :=
  ⟨sub.storage grant.1, grant.2⟩

theorem Writes.append {rs ts} (first : Writes rs) (second : Writes ts) :
    Writes (rs ++ ts) := by
  induction rs with
  | nil => exact second
  | cons _ _ ih => exact ⟨first.1, ih first.2⟩

theorem Writes.bound {rs} (safe : Writes rs) (old : Bounded d) :
    Bounded (final d rs) := by
  induction rs generalizing d with
  | nil => exact old
  | cons r rs ih =>
    refine ih safe.2 ?_
    intro q ps ks loc
    unfold PageLog.advance put at loc
    split at loc
    · exact safe.1 ps ks loc
    · exact old _ _ _ loc

theorem kept (tree : Starts c d s h t) (size : Limits d t) (here : p ∈ t.pages) :
    Cascade.Held (restrict d) p := by
  obtain ⟨x, loc⟩ := tree.2.2 p here
  cases x with
  | leaf => exact ⟨_, retainedLeaf loc⟩
  | branch => exact ⟨_, retained loc ((size _ here).2 _ _ loc)⟩

theorem narrow (tree : Starts c d s h t) (size : Limits d t) :
    Starts c (restrict d) s h t := by
  have sub := included d
  exact ⟨⟨tree.1.1,
    fun p q a b x y => tree.1.2.1 p q a b (sub p a x) (sub q b y),
    fun p a x => tree.1.2.2 p a (sub p a x)⟩,
    tree.2.1, fun _ path => kept tree size path⟩

private theorem rootOf {vs : List View} (mem : q ∈ vs.map View.root) :
    ∃ v, v ∈ vs ∧ v.root = q := by
  induction vs with
  | nil => cases mem
  | cons v vs ih =>
    rw [List.map_cons] at mem
    cases mem with
    | head => exact ⟨v, .head _, rfl⟩
    | tail _ h =>
      obtain ⟨u, here, same⟩ := ih h
      exact ⟨u, .tail _ here, same⟩

theorem below (image : Image c d h t) (here : p ∈ t.pages)
    (atParent : d p = some (.branch ps ks)) (child : q ∈ ps) :
    q ∈ t.pages := by
  induction h generalizing t with
  | zero =>
    rw [View.pages, image.1] at here
    cases List.eq_of_mem_singleton here
    cases image.2.symm.trans atParent
  | succ h ih =>
    obtain ⟨vs, keys, branch, _, _, pages, sub⟩ := image
    cases here with
    | head =>
      cases Option.some.inj (branch.symm.trans atParent)
      obtain ⟨v, hv, rfl⟩ := rootOf child
      exact childPage pages hv (List.Mem.head _)
    | tail _ mem =>
      rw [pages] at mem
      obtain ⟨v, hv, inV⟩ := Tree.member.mp mem
      exact childPage pages hv (ih (sub v hv) inV)

end Update.Reach
