-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FeedStorage

namespace Update.Feed
open Spec TreeFlow PageLog TreeEdit TreeFlow.Grow TreeFlow.Cascade
open Direct.Primitive

variable {c : Config} {cmp : Compare} {d : Directory} {s : Store}
    {pick : Separator} {f : Supply} {v : View} {h : Nat}

def Inside (v : View) (ids : List Page) := ∀ p, p ∈ ids → p ∈ v.pages

private theorem atTip (a : Source) (last own : Bool) {i hit}
    (ok : Located a.c (v.rows.map Prod.fst) a.k i hit)
    (size : Input a.c a.k a.v) (limit : BuilderBudget.Pairs v.rows)
    {p q : Direct.Reads.Path × Nat → Prop}
    (keep : ∀ z, Inside v z.1.up.ids → p z → q z)
    (root : a.p = v.root)
    (run : nextWith (splitAt a last own v.rows (i, hit)) (fun t =>
      nextWith (editLeaf (f.input c cmp) pick d t) fun z => give (.leaf t z.1, z.2)) p) :
    nextWith (locate a last own v.rows (i, hit)) (fun t =>
      need (Input a.c a.k a.v ∧ BuilderBudget.Pairs v.rows ∧ LeafEdit.gap a.c t.l t.r a.k ∧
            (t.found = true → t.kv.1 = a.k)) <|
      nextWith (editLeaf (f.input c cmp) pick d t) fun z => give (.leaf t z.1, z.2)) q := by
  have bound := ok.1
  rw [List.length_map] at bound
  have inside : Inside v [a.p] := by
    intro y hy
    rw [List.mem_singleton.mp hy, root]
    exact List.Mem.head _
  have lo := left ok
  have hi := right ok
  refine ⟨bound, ?_⟩
  cases hit with
  | false =>
    refine ⟨⟨size, limit, ⟨lo, hi⟩, fun impossible => nomatch impossible⟩, ?_⟩
    unfold nextWith
    apply useReply (leafGrants _ _ _ _) run
    intro z
    apply keep
    exact inside
  | true =>
    obtain ⟨value, entry⟩ := indexHit ok
    have atHead := (List.head?_drop (l := v.rows) (i := i)).trans entry
    unfold nextWith splitAt at run
    dsimp only at run ⊢
    rw [ite_eq_left rfl, atHead, requested] at run
    rw [atHead, fetch]
    refine ⟨⟨size, limit, ⟨lo, hi⟩, fun _ => rfl⟩, ?_⟩
    unfold nextWith
    apply useReply (leafGrants _ _ _ _) run
    intro z
    apply keep
    exact inside

private theorem dispatch (order : KeyOrder c cmp) (data : Present c s d)
    (image : Image c d h v) (limits : Reach.Limits d v)
    (a : Source) (last : Bool) (cfg : a.c = c) (root : a.p = v.root)
    (read : s a.p = some a.page) (size : Input a.c a.k a.v)
    (p q : Direct.Reads.Path × Nat → Prop)
    (keep : ∀ z, Inside v z.1.up.ids → p z → q z)
    (run : growth (f.input c cmp) pick d s h a last p) :
    push (f.input c cmp) pick d s h a last q := by
  induction h generalizing a last v p q with
  | zero =>
    obtain ⟨page, i, hit, saved, loc, seek, pos, _⟩ := leafSlot order data image f a.k
    have budget := (limits _ (List.Mem.head _)).1 _ (leaf loc)
    have same := Option.some.inj ((root ▸ read : s v.root = some a.page).symm.trans saved)
    subst page
    rw [← root] at loc seek
    rw [growth, loc, requested, seek, requested] at run
    rw [push, loc, fetch, seek, fetch]
    rw [← cfg] at pos
    exact atTip a last _ pos size budget keep root run
  | succ h ih =>
    obtain ⟨page, ps, ks, i, hit, child, saved, loc, seek, pos, slot,
      sub, inside, _⟩ := branchSlot order data image f a.k
    have budget := (limits _ (List.Mem.head _)).2 _ _ (branch loc)
    have same := Option.some.inj ((root ▸ read : s v.root = some a.page).symm.trans saved)
    subst page
    rw [← root] at loc seek
    rw [growth, loc, requested, seek, requested] at run
    rw [push, loc, fetch, seek, fetch]
    dsimp only at run ⊢
    rw [slot, requested] at run
    rw [slot, fetch]
    obtain ⟨other, more⟩ := readable order data sub f
    rw [more, requested] at run
    rw [more, fetch]
    let l : Lift.Layer := ⟨⟨a.c, a.p, a.page, ps, ks⟩, a.sum, a.k, a.v,
      last, i, child.root, other⟩
    rw [← cfg] at pos
    refine ⟨⟨budget, pos⟩, ?_⟩
    unfold nextWith at run ⊢
    refine ih sub (below limits inside) l.childSource l.rightmost cfg rfl
      more size _ _ ?_ run
    intro z used reply
    have off : a.p ∉ z.1.up.ids := by
      rw [root]
      exact fun m => image.noBack sub data (used _ m)
    refine ⟨off, ?_⟩
    apply useReply (parentGrants _ _ _ _ _) reply
    intro e
    apply keep
    intro y mem
    change y ∈ a.p :: z.1.up.ids at mem
    cases mem with
    | head => rw [root]; exact List.Mem.head _
    | tail _ lower => exact inside y (used y lower)

theorem grows (order : KeyOrder c cmp) (base : Starts c d s h v)
    (limits : Reach.Limits d v) {sum k val} (size : Input c k val)
    (ok : reserveInsert f pick d s c cmp h v.root sum k val) :
    Success (Direct.Primitive.insert (f.input c cmp) pick d s c h v.root sum k val) := by
  obtain ⟨page, saved⟩ := readable order base.1.2.2 base.image f
  have run := ok page saved
  unfold Success Direct.Primitive.insert
  rw [saved, fetch]
  exact dispatch order base.1.2.2 base.image limits ⟨c, v.root, page, sum, 0, k, val⟩
    true rfl rfl saved size _ _ (fun _ _ done => done) run

end Update.Feed
