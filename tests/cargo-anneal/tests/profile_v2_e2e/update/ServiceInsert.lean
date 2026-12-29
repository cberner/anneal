-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ServiceInsertSpec
import UpdateProbe
import CascadeEdit

namespace Update.Service
open Spec Dispatch TreeEdit TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog
open TreeFlow.Rebuild (Grant)
open Direct.Reads

variable {cmp : Compare} {pick : Separator} {d : Directory} {s : Store} {t : Tip}

private theorem edge {next : Grant → Bytes → Prop}
    (run : outside pick d t next) :
    ∃ g k, LeafCall.Alloc t.a d g.p g.buf ∧ Key t.a.c k ∧
      Edge pick t k ∧ next g k := by
  obtain ⟨g, space, service⟩ := run
  unfold Edge
  dsimp only at service ⊢
  split at service
  · obtain ⟨k, sized, cuts, more⟩ := service
    refine ⟨g, k, space, sized, ?_, more⟩
    rw [ite_eq_left (by assumption)]
    exact cuts
  · obtain ⟨k, sized, cuts, more⟩ := service
    refine ⟨g, k, space, sized, ?_, more⟩
    rw [ite_eq_right (by assumption)]
    exact cuts

theorem leafCase {next : Leaf → Prop} (run : insertLeaf pick d t next) :
    ∃ e, Leaf.Allowed t pick d e ∧ next e := by
  cases run with
  | inl early =>
    obtain ⟨⟨miss, big⟩, call⟩ := early
    obtain ⟨g, k, room, key, sep, resume⟩ := edge call
    exact ⟨.large g k, ⟨miss, big, room, key, sep⟩, resume⟩
  | inr normal =>
    obtain ⟨small, run⟩ := normal
    have ok : t.ordinary := fun miss big => small ⟨miss, big⟩
    cases run with
    | inl direct => exact ⟨.edit, ⟨ok, direct.1⟩, direct.2⟩
    | inr deferred =>
      obtain ⟨no, run⟩ := deferred
      cases run with
      | inl copy =>
        obtain ⟨⟨hit, len⟩, g, room, resume⟩ := copy
        exact ⟨.copy g, ⟨hit, no, len, room⟩, resume⟩
      | inr other =>
        obtain ⟨diff, run⟩ := other
        cases run with
        | inl last =>
          obtain ⟨⟨miss, atEnd⟩, call⟩ := last
          obtain ⟨g, k, room, key, sep, resume⟩ := edge call
          exact ⟨.append g k, ⟨miss, ok, no, atEnd, room, key, sep⟩, resume⟩
        | inr batch =>
          obtain ⟨inside, run⟩ := batch
          have need : t.rebuild :=
            ⟨ok, no, fun h eq => diff ⟨h, eq⟩, fun h atEnd => inside ⟨h, atEnd⟩⟩
          cases run with
          | inl both =>
            obtain ⟨big, g, first, h, second, k, key, sep, resume⟩ := both
            exact ⟨.split g h k, ⟨need, big, first, second, key, sep⟩, resume⟩
          | inr one =>
            obtain ⟨fits, g, room, resume⟩ := one
            exact ⟨.single g, ⟨need, fits, room⟩, resume⟩

private theorem branchCase {next : BranchRead → Prop} {own l r}
    (run : putParent d l r own next) :
    ∃ e, BranchRead.Allowed l r d e ∧ next e := by
  unfold putParent at run
  cases split : r.sibling with
  | none =>
    rw [split] at run
    cases run with
    | inl clean => exact ⟨.keep, ⟨split, clean.1⟩, clean.2⟩
    | inr dirty =>
      obtain ⟨changed, call⟩ := dirty
      split at call
      · exact ⟨.patch, ⟨split, changed⟩, call⟩
      · obtain ⟨g, room, resume⟩ := call
        exact ⟨.copy g, ⟨split, changed, room⟩, resume⟩
  | some pair =>
    obtain ⟨k, y⟩ := pair
    rw [split] at run
    cases run with
    | inl both =>
      obtain ⟨large, g, left, h, right, resume⟩ := both
      exact ⟨.split k y g h, ⟨split, large, left, right⟩, resume⟩
    | inr one =>
      obtain ⟨small, g, room, resume⟩ := one
      exact ⟨.single k y g, ⟨split, small, room⟩, resume⟩

private theorem slotOf {x : Entry} {xs : List Entry} (mem : x ∈ xs) :
    ∃ i : Nat, xs[i]? = some x := by
  induction mem with
  | head => exact ⟨0, rfl⟩
  | tail _ _ ih =>
    obtain ⟨i, atI⟩ := ih
    exact ⟨i + 1, atI⟩

-- Recover the two strict inequalities from the selected slot. This
-- also rules out labelling a hit as a miss at an equal key.
private theorem sides {c : Config} {k : Bytes} {l r : List Entry} {hit : Bool}
    {kv : Entry}
    (loc : Spec.Located c ((l ++ (if hit then kv :: r else r)).map Prod.fst)
      k l.length hit) :
    LeafEdit.gap c l r k ∧ (hit = true → kv.1 = k) := by
  let tail := if hit then kv :: r else r
  have atHead : ((l ++ tail).map Prod.fst)[l.length]? =
      (tail[0]?).map Prod.fst := by
    rw [List.getElem?_map, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e mem
    obtain ⟨i, atI⟩ := slotOf mem
    have lt := (List.getElem?_eq_some_iff.mp atI).1
    apply loc.2.2.1 i _ _ lt
    rw [List.getElem?_map, List.getElem?_append_left lt, atI]
    rfl
  · intro e mem
    obtain ⟨i, atI⟩ := slotOf mem
    let j := if hit then i + 1 else i
    have eq : ((l ++ tail).map Prod.fst)[l.length + j]? = some e.1 := by
      rw [List.getElem?_map, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      unfold tail j
      cases hit <;> exact congrArg (Option.map Prod.fst) atI
    cases loc.2.2.2 _ _ eq (Nat.le_add_right _ _) with
    | inr gt => exact gt
    | inl same =>
      have zero : j = 0 := Nat.add_left_cancel
        (same.2.symm.trans (Nat.add_zero _).symm)
      have yes := loc.2.1.mpr (by rw [← same.2, same.1] at eq; exact eq)
      unfold j at zero
      rw [yes] at zero
      contradiction
  · intro yes
    have eq := atHead.symm.trans (loc.2.1.mp yes)
    unfold tail at eq
    rw [yes] at eq
    exact Option.some.inj eq

private theorem opened {c} (ord : KeyOrder c cmp) (live : Present c s d)
    (cfg : t.a.c = c) (src : OpenLeaf cmp d s t) :
    t.Open d s ∧ (t.found = true → t.kv.1 = t.a.k) := by
  subst c
  obtain ⟨ok, sorted⟩ := fields live src.rows src.read
  obtain ⟨i, found, run, _⟩ :=
    (Point.routing false ord).1 t.a.page _ ok sorted t.a.k
  obtain ⟨_, visits, _⟩ := run.2.2.1
  have slot : probe t.a.c cmp t.a.k t.a.page false = some (i, found) := by
    unfold probe
    rw [ok.header.count.read]
    exact Point.checkedSample visits
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (slot.symm.trans src.slot))
  obtain ⟨gap, yes⟩ := sides (kv := t.kv) (l := t.l) (r := t.r) run.1
  exact ⟨⟨src.rows, src.read, src.input, src.bounds, gap, src.unused⟩, yes⟩

-- The child cannot be supplied independently of the parent lookup.
private theorem branch {c h v} (ord : KeyOrder c cmp) (live : Present c s d)
    (tree : Image c d h v) (l : Lift.Layer) (cfg : l.c = c) (top : l.p = v.root)
    (read : Parent l d s) {hit}
    (slot : probe l.c cmp l.key l.a.page true = some (l.i, hit)) :
    Spec.Located l.c l.a.ks l.key l.i hit ∧
    ∃ height child, Image c d height child ∧ l.child = child.root ∧
      lookup l.key v.rows = lookup l.key child.rows := by
  subst c
  obtain ⟨height, vs, _, roots, part, rows, _, sub⟩ :=
    tree.ofBranch ((congrArg d top.symm).trans read.whereAt)
  obtain ⟨valid, _, data⟩ := live _ _ read.whereAt
  obtain ⟨page, atPage, layout⟩ := Fields.branch_fields data valid
  cases atPage.symm.trans read.saved
  have alive : Spec.live vs := fun x mem => (sub x mem).nonempty live
  rw [← roots] at layout
  obtain ⟨i, found, next, atNext, result, previous⟩ :=
    (Point.routing false ord).2 l.p _ _ _ _ layout part alive l.key
  obtain ⟨_, visits, _⟩ := result.2.2.2.2
  unfold probe at slot
  rw [layout.header.count.read] at slot
  have same := (Point.checkedSample visits).symm.trans slot
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
  have child := read.child
  rw [← roots, List.getElem?_map, atNext, Option.map_some] at child
  exact ⟨result.1, height, next, sub next (List.mem_of_getElem? atNext),
    (Option.some.inj child).symm, by rw [rows]; exact previous⟩

theorem Insertion.decode {u base c h v} (ord : KeyOrder c cmp)
    (live : Present c s d) (image : Image c d h v)
    (cfg : u.a.c = c) (top : u.a.p = v.root)
    (run : Insertion cmp pick d s u t base) :
    ∃ w : Direct.Reads.Path, w.Allowed pick d s ∧ w.up = u ∧
      w.tip = t ∧ w.base.2 = base ∧
      lookup u.a.k v.rows = (if t.found then some t.kv.2 else none) := by
  induction run generalizing h v with
  | leaf t input calls =>
    obtain ⟨op, equal⟩ := opened ord live cfg input
    obtain ⟨e, ok, out⟩ := leafCase calls
    have rows := (image.ofLeaf ((congrArg d top.symm).trans input.rows)).2
    have sorted := (fields live input.rows input.read).2
    obtain ⟨i, hit, path, old⟩ :=
      (Point.routing false ord).1 _ _ (fields live input.rows input.read).1 sorted t.a.k
    have slot := input.slot
    change t.a.c = c at cfg
    rw [cfg, probe, (fields live input.rows input.read).1.header.count.read] at slot
    obtain ⟨_, visits, _⟩ := path.2.2.1
    obtain ⟨rfl, rfl⟩ :=
      Prod.mk.inj (Option.some.inj ((Point.checkedSample visits).symm.trans slot))
    refine ⟨.leaf t e, ⟨op, equal, ok⟩, ?_, rfl, congrArg Prod.snd out, ?_⟩
    · unfold Direct.Reads.Path.up
      rw [out]
    · change lookup t.a.k v.rows = _
      rw [rows, old]
      cases yes : t.found
      · rfl
      · rw [Tip.hit yes, TreeFlow.atIndex]
        rfl
  | rise l own hit opened slot _ args right outside calls ih =>
    obtain ⟨loc, n, child, below, atChild, same⟩ := branch ord live image l cfg top opened slot
    obtain ⟨w, legal, up, tip, base, old⟩ :=
      ih below (by rw [args]; exact cfg) (by rw [args]; exact atChild)
    obtain ⟨e, ok, out⟩ := branchCase calls
    refine ⟨.branch l e w, ⟨opened, ⟨hit, loc⟩, legal, (congrArg Up.a up).trans args, ?_, ?_, ?_⟩,
      ?_, tip, base, ?_⟩
    · rw [up]; exact right
    · rw [up]; exact outside
    · rw [up]; exact ok
    · unfold Direct.Reads.Path.up
      rw [up]
      dsimp only
      rw [out]
    · rw [args] at old
      exact same.trans old

theorem splitRoot.grant {c u next} (run : splitRoot c d u next) :
    ∃ g : Grant, u.Space c g d ∧ next (u.install g).1 (u.install g).2 := by
  unfold splitRoot at run
  cases split : u.r.sibling with
  | none =>
    rw [split] at run
    refine ⟨⟨u.a.p, []⟩, ?_, ?_⟩
    · intro k y yes; rw [split] at yes; contradiction
    · unfold Up.install
      rw [split]
      exact run
  | some pair =>
    obtain ⟨k, y⟩ := pair
    rw [split] at run
    obtain ⟨g, ok, more⟩ := run
    refine ⟨g, ?_, ?_⟩
    · intro a b yes
      rw [split] at yes
      cases yes
      exact ok
    · unfold Up.install
      rw [split]
      exact more

end Update.Service
