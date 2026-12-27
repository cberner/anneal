-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryResponseSpec

namespace Direct.Cuts
open Spec Dispatch TreeFlow PageLog TreeEdit TreeFlow.Grow TreeFlow.Repair
open TreeFlow.RemovePath BuilderBudget
open TreeFlow.Rebuild (Grant)

-- Observe the parent arity and one-third occupancy test. The
-- controller either promotes its sole child, passes an underfull
-- group to the caller, or writes a complete branch in a fresh page.
inductive Size where
  | child (x : Child)
  | short
  | full (g : Grant)

def Size.Allowed (c : Config) (d : Directory) (b : Parts) : Size → Prop
  | .child x => b.nodes = [x]
  | .short => Parts.Under c b
  | .full g => b.keys ≠ [] ∧ Nat.div c.pageSize 3 ≤ b.size c ∧
      Lift.storage c d g b.keys

noncomputable def Size.finish (b : Parts) : Size → Reply × List Request
  | .child x => (.child x, [])
  | .short => (.branch b, [])
  | .full g => (.tree g.p, [Lift.single b g])

-- A sibling pair can split again. A branch promotes its own middle
-- key. Only a leaf calls the separator service.
inductive Buffers where
  | one (g : Grant)
  | two (g h : Grant)

def Buffers.Branch (c : Config) (d : Directory) (b : Parts) : Buffers → Prop
  | .one g => ¬split c b ∧ Lift.storage c d g b.keys
  | .two g h =>
    split c b ∧ Lift.storage c d g (Lift.leftKeys b) ∧
      Lift.storage c (PageLog.advance d (Lift.left b g)) h (Lift.rightKeys b)

noncomputable def Buffers.branch (b : Parts) : Buffers → Joined × List Request
  | .one g => (.one g.p, [Lift.single b g])
  | .two g h => (.two g.p (middle b) h.p, [Lift.left b g, Lift.right b h])

def Buffers.Leaf (pick : Separator) (c : Config) (d : Directory)
    (xs : List Entry) (k : Bytes) : Buffers → Prop
  | .one g => ¬Rebuild.divide c xs ∧ g.Fits c d xs
  | .two g h =>
    Rebuild.divide c xs ∧ g.Fits c d (left xs) ∧
      h.Fits c (PageLog.advance d (g.make (left xs))) (right xs) ∧
      Key c k ∧ Boundary pick (left xs) (right xs) k

noncomputable def Buffers.leaf (xs : List Entry) (k : Bytes) :
    Buffers → Joined × List Request
  | .one g => (.one g.p, [g.make xs])
  | .two g h => (.two g.p k h.p, [g.make (left xs), h.make (right xs)])

-- The incoming value for inner repair comes directly from the
-- recursive call. A child is a group of one with no separator.
inductive Group where
  | child (x : Child)
  | branch (b : Parts)

def Group.reply : Group → Reply
  | .child x => .child x
  | .branch b => .branch b

def Group.nodes : Group → Parts
  | .child x => Pair.root x
  | .branch b => b

inductive Read where
  | redirect (q : Page) (own : Bool) (g : Grant)
  | drop (f : Size)
  | inner (page : Bytes) (ps : List Page) (ks : List Bytes)
      (group : Group) (gs : Buffers) (f : Size)
  | spare (j : Job) (page : Bytes) (ys : List Entry) (buf : Bytes) (f : Size)
  | merge (j : Job) (page : Bytes) (ys : List Entry) (gs : Buffers) (k : Bytes) (f : Size)

def Read.Allowed (pick : Separator) (w : Parent) (p : Page)
    (d : Directory) (s : Store) (e : Directory) (r : Reply) : Read → Prop
  | .redirect q own g => r = .tree q ∧ copied (patch w p q g) e own g.buf
  | .drop f => r = .empty ∧ f.Allowed w.c e w.without
  | .inner page ps ks group gs f =>
    let b := (Pair.mk w page ps ks).join group.nodes
    let z := gs.branch b
    r = group.reply ∧ d (peer w) = some (.branch ps ks) ∧ s (peer w) = some page ∧
      Keys ks ∧ gs.Branch w.c e b ∧ f.Allowed w.c (final e z.2) (w.rebuilt z.1)
  | .spare j page ys buf f =>
    let l := neighbors w j page
    r = .leaf j ∧ d (peer w) = some (.leaf ys) ∧ s (peer w) = some page ∧
      l.large ∧ Storage l.c e l.q buf (keyStart l.c l.cut.kept + l.cut.bytes) ∧
      f.Allowed l.c (PageLog.advance e
        ⟨l.q, .buildLeaf buf (l.cut.survivorsOf j.xs)⟩) l.exchanged
  | .merge j page ys gs k f =>
    let l := neighbors w j page
    let xs := together l j.xs ys
    let z := gs.leaf xs k
    r = .leaf j ∧ d (peer w) = some (.leaf ys) ∧ s (peer w) = some page ∧
      ¬l.large ∧ Pairs j.xs ∧ Pairs ys ∧ ordered l.c (l.union j.xs ys) ∧
      gs.Leaf pick l.c e xs k ∧ f.Allowed l.c (final e z.2) (w.rebuilt z.1)

structure Step where
  r : Reply
  rs : List Request
  ids : List Page

noncomputable def combined (w : Parent) (z : Joined × List Request) (f : Size) : Step :=
  let u := f.finish (w.rebuilt z.1)
  ⟨u.1, completed w z.2 u.2, replaced w⟩

noncomputable def Read.apply (w : Parent) (p : Page) : Read → Step
  | .redirect q own g =>
    let a := patch w p q g
    ⟨.tree (a.returned own), updates a own g.buf, [w.parent]⟩
  | .drop f =>
    let u := f.finish w.without
    ⟨u.1, u.2 ++ releases [w.parent], [w.parent]⟩
  | .inner page ps ks group gs f =>
    combined w (gs.branch ((Pair.mk w page ps ks).join group.nodes)) f
  | .spare j page _ buf f =>
    let l := neighbors w j page
    let u := f.finish l.exchanged
    ⟨u.1, ⟨l.q, .buildLeaf buf (l.cut.survivorsOf j.xs)⟩ ::
      (u.2 ++ releases [w.parent]), [w.parent]⟩
  | .merge j page ys gs k f =>
    combined w (gs.leaf (together (neighbors w j page) j.xs ys) k) f

structure Up extends Step where
  t : Driver.Search
  hs : List Driver.Hop

inductive Path where
  | leaf
  | branch (w : Parent) (e : Read) (lower : Path)

noncomputable def Path.up (j : Job) : Path → Up
  | .leaf => ⟨⟨j.reply, j.immediate, [j.a.p]⟩, j.start, []⟩
  | .branch w e lower =>
    let v := lower.up j
    let u := e.apply w v.t.p
    ⟨⟨u.r, v.rs ++ u.rs, v.ids ++ u.ids⟩, above w v.t u.r, v.hs ++ [save w u.r]⟩

def Path.Allowed (pick : Separator) (j : Job) (d : Directory) (s : Store) :
    Path → Prop
  | .leaf => j.Open d s
  | .branch w e lower =>
    let v := lower.up j
    w.c = j.a.c ∧ Frame w d s v.t.p v.ids ∧ lower.Allowed pick j d s ∧
      e.Allowed pick w v.t.p d s (final d v.rs) v.r

def Space (c : Config) (e : Directory) (g : Grant) : Reply → Prop
  | .leaf j => g.p = j.a.q ∧
      Storage j.a.c e g.p g.buf (keyStart j.a.c j.a.kept + j.a.bytes)
  | .branch b => Storage c e g.p g.buf (b.size c)
  | _ => True

noncomputable def install (g : Grant) : Reply → Option Child × List Request
  | .empty => (none, [])
  | .tree p => (some (p, stale), [])
  | .child x => (some x, [])
  | .leaf j => (some (g.p, stale),
      [⟨g.p, .buildLeaf g.buf (j.a.survivorsOf j.xs)⟩])
  | .branch b => (some (g.p, stale), [Lift.single b g])

end Direct.Cuts
