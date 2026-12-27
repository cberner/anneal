-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPrimitiveBuildSpec

namespace Direct.Primitive
open Spec TreeFlow PageLog TreeEdit TreeFlow.Grow TreeFlow.Cascade BuilderBudget
open TreeFlow.Rebuild (Grant)

-- A hit consumes one row of the suffix. A miss inserts in the gap
-- before that suffix. The index and hit bit come from the same reply.
def locate (a : Source) (right own : Bool) (xs : List Entry)
    (pos : Nat × Bool) : Action Tip :=
  let i := pos.1
  let l := xs.take i
  let rest := xs.drop i
  need (i ≤ xs.length) <|
    if pos.2 then
      fetch rest.head? fun kv => give ⟨a, right, own, true, kv, l, rest.tail⟩
    else give ⟨a, right, own, false, LeafCall.miss, l, rest⟩

def edge (pick : Separator) (t : Tip) :=
  let item := [(t.a.k, t.a.v)]
  if t.l.length = 0 then boundary pick item t.old else boundary pick t.old item

def beside (f : Feed) (pick : Separator) (d : Directory) (t : Tip)
    (ctor : Grant → Bytes → Reads.Leaf) : Action (Reads.Leaf × Nat) :=
  let g := f.reserve 0 (leafSize t.a.c [(t.a.k, t.a.v)])
  need (LeafCall.Alloc t.a d g.p g.buf) <|
  nextWith (edge pick t) fun k =>
    need (Key t.a.c k) (give (ctor g k, 1))

noncomputable def repack (f : Feed) (pick : Separator) (d : Directory)
    (t : Tip) : Action (Reads.Leaf × Nat) :=
  nextWith (buildLeaf f pick d t.a.c t.rows 0) fun z =>
    match z.1 with
    | .one g => give (.single g, z.2.2)
    | .two g h => give (.split g h z.2.1, z.2.2)

-- Follow the early large-value path before testing for an in-place
-- edit. A same-size replacement can use copy-on-write. An append
-- can allocate a new rightmost singleton without rewriting its peer.
noncomputable def editLeaf (f : Feed) (pick : Separator) (d : Directory)
    (t : Tip) : Action (Reads.Leaf × Nat) :=
  select (t.found = false ∧ LeafCall.large t.a)
    (beside f pick d t .large) <|
  select (t.x.CanEdit t.a) (give (.edit, 0)) <|
  select (t.found = true ∧ t.kv.2.length = t.a.v.length)
    (let g := f.reserve 0 t.a.page.length
     need (LeafCall.CopyStorage t.a d g.p g.buf) (give (.copy g, 1))) <|
  select (t.found = false ∧ t.x.Append t.a)
    (beside f pick d t .append) (repack f pick d t)

noncomputable def editParent (f : Feed) (d : Directory) (l : Lift.Layer)
    (r : Result) (n : Nat) : Action (Reads.BranchRead × Nat) :=
  match r.sibling with
  | none =>
    select (l.Same r) (give (.keep, n)) <|
    if f.owns l.p then give (.patch, n)
    else
      let g := f.reserve n l.a.page.length
      need (Lift.Copy l d g.p g.buf) (give (.copy g, n + 1))
  | some (k, y) =>
    nextWith (buildBranch f d l.c (Lift.Add.mk l r k y).parts n) fun z =>
      match z.1 with
      | .one g => give (.single k y g, z.2)
      | .two g h => give (.split k y g h, z.2)

def Authorized (f : Feed) (p : Page) : Reads.BranchRead → Prop
  | .patch => f.owns p = true
  | .copy _ => f.owns p = false
  | _ => True

def Inspected (f : Feed) : Reads.Path → Prop
  | .leaf t _ =>
    f.seek t.a.p t.a.page t.a.k false = some (t.l.length, t.found) ∧
    t.own = f.owns t.a.p
  | .branch l e sub =>
    (∃ hit, f.seek l.p l.a.page l.key true = some (l.i, hit)) ∧
    Authorized f l.p e ∧ Inspected f sub

-- Read before descending. Each parent acts on the result computed
-- by its own child. Freshness checks use the directory as adjusted
-- by those allocations and retirements.
noncomputable def push (f : Feed) (pick : Separator) (d : Directory) (s : Store) :
    Nat → Source → Bool → Action (Reads.Path × Nat)
  | 0, a, right =>
    fetch (leafAt d a.p) fun xs =>
    fetch (f.seek a.p a.page a.k false) fun pos =>
    nextWith (locate a right (f.owns a.p) xs pos) fun t =>
    need (Input a.c a.k a.v ∧ Pairs xs ∧ LeafEdit.gap a.c t.l t.r a.k ∧
          (t.found = true → t.kv.1 = a.k)) <|
    nextWith (editLeaf f pick d t) fun z => give (.leaf t z.1, z.2)
  | h + 1, a, right =>
    fetch (branchAt d a.p) fun b =>
    fetch (f.seek a.p a.page a.k true) fun pos =>
    fetch (b.1[pos.1]?) fun q =>
    fetch (s q) fun page =>
    let l : Lift.Layer := ⟨⟨a.c, a.p, a.page, b.1, b.2⟩, a.sum, a.k, a.v,
                          right, pos.1, q, page⟩
    need (Keys b.2 ∧ Spec.Located a.c b.2 a.k pos.1 pos.2) <|
    nextWith (push f pick d s h l.childSource l.rightmost) fun z =>
    need (a.p ∉ z.1.up.ids) <|
    nextWith (editParent f (final d z.1.up.rs) l z.1.up.r z.2) fun e =>
      give (.branch l e.1 z.1, e.2)

noncomputable def raiseRoot (f : Feed) (c : Config) (d : Directory)
    (u : Reads.Up) (n : Nat) : Action Grant :=
  match u.r.sibling with
  | none => give ⟨u.a.p, []⟩
  | some (k, y) =>
    let size := (fork u.r.left k y).size c
    let g := f.reserve n size
    need (Storage c (final d u.rs) g.p g.buf size) (give g)

noncomputable def insert (f : Feed) (pick : Separator) (d : Directory) (s : Store)
    (c : Config) (h : Nat) (p : Page) (sum : BitVec 128) (k v : Bytes) :
    Action (Reads.Path × Grant) :=
  fetch (s p) fun page =>
  nextWith (push f pick d s h ⟨c, p, page, sum, 0, k, v⟩ true) fun z =>
  nextWith (raiseRoot f c d z.1.up z.2) fun g => give (z.1, g)

def InsertLaw :=
  ∀ f pick d s c h p sum k v, Success (insert f pick d s c h p sum k v) →
    ∃ w g, Returns (insert f pick d s c h p sum k v) (w, g) ∧
      w.Allowed pick d s ∧ w.up.Space c g d ∧ w.up.a.c = c ∧ w.up.a.p = p ∧
      w.up.right = true ∧ w.up.a.k = k ∧ w.up.a.v = v ∧ w.up.a.sum = sum ∧
      Inspected f w

end Direct.Primitive
