-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateFeedSpec
import ReachSpec

namespace Update.Feed
open Spec TreeFlow TreeEdit PageLog TreeFlow.Grow TreeFlow.RemovePath
open TreeFlow.Repair
open TreeFlow.Rebuild (Grant)
open Direct.Primitive

-- Charge the allocator only for steps reached by the search. A missing
-- answer generates no demand here. The proof must still produce that
-- answer on every descent, including a hit at the end of a leaf.
def demand {α β : Type} (input : Option α) (next : α → Action β) : Action β :=
  fun post => ∀ x, input = some x → next x post

-- Ask for buffers at the sizes computed by the local editing kernels.
-- The caller supplies no search result, split decision or semantic test
-- on the relation of the requested key to the stored keys.
def splitAt (a : Source) (right own : Bool) (xs : List Entry)
    (pos : Nat × Bool) : Action Cascade.Tip :=
  let l := xs.take pos.1
  let rest := xs.drop pos.1
  if pos.2 then
    demand rest.head? fun kv => give ⟨a, right, own, true, kv, l, rest.tail⟩
  else give ⟨a, right, own, false, LeafCall.miss, l, rest⟩

noncomputable def growth (f : Direct.Primitive.Feed) (pick : Separator)
    (d : Directory) (s : Store) : Nat → Source → Bool → Action (Direct.Reads.Path × Nat)
  | 0, a, right =>
    demand (leafAt d a.p) fun xs =>
    demand (f.seek a.p a.page a.k false) fun pos =>
    nextWith (splitAt a right (f.owns a.p) xs pos) fun t =>
    nextWith (editLeaf f pick d t) fun z => give (.leaf t z.1, z.2)
  | h + 1, a, right =>
    demand (branchAt d a.p) fun b =>
    demand (f.seek a.p a.page a.k true) fun pos =>
    demand (b.1[pos.1]?) fun q =>
    demand (s q) fun page =>
    let l : Lift.Layer := ⟨⟨a.c, a.p, a.page, b.1, b.2⟩, a.sum, a.k, a.v,
                          right, pos.1, q, page⟩
    nextWith (growth f pick d s h l.childSource l.rightmost) fun z =>
    nextWith (editParent f (final d z.1.up.rs) l z.1.up.r z.2) fun e =>
      give (.branch l e.1 z.1, e.2)

noncomputable def reserveInsert (f : Supply) (pick : Separator)
    (d : Directory) (s : Store) (c : Config) (cmp : Compare)
    (h : Nat) (p : Page) (sum : BitVec 128) (k v : Bytes) :=
  let feed := f.input c cmp
  ∀ page, s p = some page →
    growth feed pick d s h ⟨c, p, page, sum, 0, k, v⟩ true
      (fun z => Success (raiseRoot feed c d z.1.up z.2))

-- A small leaf may need a peer. Just read its rows and perform the
-- selected rebuild. The ordering of these two leaf sequences will be
-- derived from the parent partition.
noncomputable def adjacent (f : Direct.Primitive.Feed) (pick : Separator)
    (d : Directory) (s : Store) (e : Directory) (w : Parent) (j : Job) (n : Nat) :
    Action (Direct.Cuts.Read × Nat) :=
  fetch (s (peer w)) fun page =>
  fetch (leafAt d (peer w)) fun ys =>
  let l := neighbors w j page
  select l.large
    (need (Storage l.c e l.q j.buffer (keyStart l.c l.cut.kept + l.cut.bytes)) <|
     let written := Request.mk l.q (.buildLeaf j.buffer (l.cut.survivorsOf j.xs))
     nextWith (Direct.Primitive.finish f (PageLog.advance e written) l.c l.exchanged (n + 1)) fun last =>
       give (.spare j page ys j.buffer last.1, last.2)) <|
  let xs := together l j.xs ys
  nextWith (buildLeaf f pick e l.c xs n) fun z =>
    let built := z.1.leaf xs z.2.1
    nextWith (Direct.Primitive.finish f (final e built.2) l.c (w.rebuilt built.1) z.2.2) fun last =>
      give (.merge j page ys z.1 z.2.1 last.1, last.2)

-- The bound on the untouched branch's separators comes from the
-- original tree. Check only the inputs to its local builder here.
noncomputable def combine (f : Direct.Primitive.Feed)
    (d : Directory) (s : Store) (e : Directory) (w : Parent)
    (group : Direct.Cuts.Group) (n : Nat) : Action (Direct.Cuts.Read × Nat) :=
  fetch (s (peer w)) fun page =>
  fetch (branchAt d (peer w)) fun b =>
  let joined := (Pair.mk w page b.1 b.2).join group.nodes
  nextWith (buildBranch f e w.c joined n) fun z =>
    let built := z.1.branch joined
    nextWith (Direct.Primitive.finish f (final e built.2) w.c
      (w.rebuilt built.1) z.2) fun last =>
      give (.inner page b.1 b.2 group z.1 last.1, last.2)

noncomputable def again (f : Direct.Primitive.Feed) (pick : Separator)
    (d : Directory) (s : Store) (e : Directory) (w : Parent)
    (q : Page) (n : Nat) (r : Reply) :=
  match r with
  | .leaf j => adjacent f pick d s e w j n
  | .child x => combine f d s e w (.child x) n
  | .branch b => combine f d s e w (.branch b) n
  | _ => repair f pick d s e w q n r

-- On a hit use the index returned by the probe directly. There is no
-- test of the hit bit, equality of key bytes, disjointness of paths,
-- validity of the slot, or ordering of sibling rows here.
noncomputable def shrink (f : Direct.Primitive.Feed) (pick : Separator)
    (d : Directory) (s : Store) (c : Config) (k : Bytes) :
    Nat → Page → Action (Job × Direct.Cuts.Path × Nat)
  | 0, p =>
    demand (s p) fun page =>
    demand (leafAt d p) fun xs =>
    demand (f.seek p page k false) fun pos =>
    nextWith (firstCut f d c p page xs pos.1 true) fun z => give (z.1, .leaf, z.2)
  | h + 1, p =>
    demand (s p) fun page =>
    demand (branchAt d p) fun b =>
    demand (f.seek p page k true) fun pos =>
    demand (b.1[pos.1]?) fun q =>
    let w : Parent := ⟨⟨c, p, page, b.1, b.2⟩, pos.1⟩
    nextWith (shrink f pick d s c k h q) fun z =>
    let v := z.2.1.up z.1
    nextWith (again f pick d s (final d v.rs) w q z.2.2 v.r) fun r =>
      give (z.1, .branch w r.1 z.2.1, r.2)

noncomputable def reserveDelete (f : Supply) (pick : Separator)
    (d : Directory) (s : Store) (c : Config) (cmp : Compare)
    (h : Nat) (p : Page) (k : Bytes) :=
  let feed := f.input c cmp
  shrink feed pick d s c k h p (fun z =>
    let u := z.2.1.up z.1
    Success (lowerRoot feed c (final d u.rs) p z.2.2 u.r))

end Update.Feed
