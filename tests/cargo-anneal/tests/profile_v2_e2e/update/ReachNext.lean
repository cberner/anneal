-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReachInsert
import ReachDelete
import Reach
import EntryStore

namespace Update.Reach
open Spec TreeFlow TreeEdit PageLog BuilderBudget TreeFlow.RemovePath

variable {c : Config} {d e : Directory} {s : Store} {h : Nat} {v : View}
    {pick : Separator} {j : Job} {rs : List Request} {p : Page}
    {xs ys : List Entry} {k value : Bytes}

private theorem pairs (image : Image c d h v) (ok : Limits d v) :
    Pairs v.rows := by
  intro x live
  induction h generalizing v with
  | zero => exact (ok v.root (.head _)).1 _ image.2 x live
  | succ h ih =>
    obtain ⟨vs, _, _, _, eq, pages, below⟩ := image
    rw [eq] at live
    obtain ⟨a, mem, here⟩ := Tree.member.mp live
    exact ih (below a mem) (fun _ path => ok _ (childPage pages mem path)) here

private theorem prior {l r : List Entry} (before : Pairs (l ++ xs ++ r)) :
    Pairs l ∧ Pairs xs ∧ Pairs r :=
  ⟨fun x h => before x (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h)))),
   fun x h => before x (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h)))),
   fun x h => before x (List.mem_append.mpr (.inr h))⟩

private theorem together (a : Pairs xs) (b : Pairs ys) : Pairs (xs ++ ys) :=
  fun x mem => (List.mem_append.mp mem).elim (a x) (b x)

private theorem added (size : Grow.Input c k value) : Pairs [(k, value)] := by
  intro x mem
  cases List.eq_of_mem_singleton mem
  exact Nat.le_trans size.2.2.2 (by decide)

private theorem edited {r} (size : Grow.Input c k value) (before : Pairs xs)
    (after : Edited k value r xs ys) : Pairs ys := by
  obtain ⟨l, old, t, rfl, rfl, _⟩ := after
  obtain ⟨left, _, right⟩ := prior before
  exact together left (together (added size) right)

private theorem keptRows (ids : List Nat) (i : Nat) (old : Pairs xs) :
    Pairs (LeafErase.survivors ids i xs) := by
  induction xs generalizing i with
  | nil => exact old
  | cons x xs ih =>
    have tail := ih (i + 1) fun y mem => old y (.tail _ mem)
    rw [LeafErase.survivors]
    split
    · exact tail
    · intro y live
      cases live with
      | head => exact old x (.head _)
      | tail _ mem => exact tail _ mem

private theorem removed (before : Pairs xs) (after : Removed j xs ys) :
    Pairs ys := by
  obtain ⟨l, r, rfl, rfl⟩ := after
  obtain ⟨left, saved, right⟩ := prior before
  exact together (together left (keptRows j.a.ids 0 saved)) right

-- Tracking on the restricted directory places every page of the
-- new tree in its bounded subset. The physical writes are identical
-- on both directories. Only the original one is sent to the backend.
private theorem resume (data : Inputs c d s) (sub : Includes d e)
    (keys : Bounded e) (rows : Pairs xs) (saved : Stored c e s h p xs) :
    ∃ n t, t.root = p ∧ readTree c s (n + 1) p = some t ∧
      Starts c d s n t ∧ Limits d t := by
  obtain ⟨t, name, rfl, valid, _, _, tracked, read⟩ := saved
  have live : Tracked d t := by
    intro q page
    obtain ⟨a, loc⟩ := tracked q page
    exact ⟨a, sub q a loc⟩
  have tree : Starts c d s h t := ⟨data, valid, live⟩
  refine ⟨h, t, name, read, tree, ?_⟩
  intro q page
  constructor
  · intro ys loc x mem
    exact rows _ (leafRows tree.image page loc x mem)
  · intro ps ks loc
    obtain ⟨a, old⟩ := tracked q page
    cases Option.some.inj ((sub q a old).symm.trans loc)
    exact keys q ps ks old

private theorem placed {root : Option Child} {ids} {post : Store → Prop}
    (input : Inputs c d s) (verified : Verified c d s rs)
    (writes : Writes rs) (restrictedRun : Commit c (restrict d) s rs ids post)
    (obtainTree : ∀ db, post db → ∀ x, root = some x →
      ∃ n rows, Pairs rows ∧ Stored c (final (restrict d) rs) db n x.1 rows) :
    Ready c d s rs root := by
  obtain ⟨_, _, db, did, _, _, _, con⟩ := restrictedRun
  obtain ⟨other, executed, data, disjoint, _⟩ := verified.2.2
  cases Option.some.inj (executed.symm.trans did)
  have ok : Inputs c (final d rs) db := ⟨input.1, disjoint, data⟩
  refine ⟨db, did, Direct.settles verified did, ok, ?_⟩
  intro x eq
  obtain ⟨n, rows, sizes, stored⟩ := obtainTree db con x eq
  exact resume ok ((included d).batch rs) (writes.bound (restricted d)) sizes stored

theorem againFirst (check : First c) : AfterFirst c := by
  intro d s q buf k v data size grant
  have sub := included d
  have cut : Inputs c (restrict d) s :=
    ⟨data.1, fun p q a b x y => data.2.1 p q a b (sub p a x) (sub q b y),
      fun p a x => data.2.2 p a (sub p a x)⟩
  have origin := (check _ _ _ _ _ _ data size grant).2.2
  have small := (check _ _ _ _ _ _ cut size (sub.storage grant)).2.2
  refine placed data origin.1 ⟨oneLeaf, trivial⟩ small ?_
  intro db stored x same
  cases same
  exact ⟨_, _, added size, stored⟩

theorem againInsert (check : Insert c pick) : AfterInsert c pick := by
  intro d s h v a r rs ids x ts tree size cfg start op top
  have original := check _ _ _ _ _ _ _ _ _ _ tree cfg start op top
  obtain ⟨lower, ready, extra, input⟩ := issued op
  obtain ⟨install, written⟩ := root ((included d).batch rs) extra top
  have small := check _ _ _ _ _ _ _ _ _ _ (narrow tree size) cfg start lower install
  refine placed tree.1 original.2.2.2.1 (ready.append written) small.2.2.2 ?_
  intro db post y eq
  cases eq
  obtain ⟨ys, rows, _, stored⟩ := post
  exact ⟨_, _, edited input (pairs tree.image size) rows, stored⟩

theorem againDelete (check : Delete c pick) : AfterDelete c pick := by
  intro j d s h v t hs r rs ids x ts tree size cfg start height op top
  have original := check j d s h v t hs r rs ids 0 x ts tree cfg start height op top
  obtain ⟨lower, ready, saved⟩ := erased tree size op original.2.2.1
  obtain ⟨install, written⟩ := installed ((included d).batch rs) saved top
  have small := check j _ s h v t hs r rs ids 0 x ts (narrow tree size)
    cfg start height lower install
  refine placed tree.1 original.2.2.2.2.2.2.1
    ((ready.append written).append (pending j)) small.2.2.2.2.2.2 ?_
  intro db post y eq
  subst x
  obtain ⟨ys, rows, _, level, _, stored⟩ := post
  exact ⟨level, _, removed (pairs tree.image size) rows, stored⟩

theorem continues (check : TreeCheck.Production) : Continues := by
  intro c cmp order pick sep
  obtain ⟨born, _, put, cut⟩ := (check.2.2.1 c cmp order pick sep).1
  exact ⟨againFirst born, againInsert put, againDelete cut⟩

end Update.Reach
