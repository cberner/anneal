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
open Spec TreeFlow TreeEdit PageLog TreeFlow.Grow TreeFlow.Repair
open TreeFlow.RemovePath BuilderBudget

-- A single child is promoted. A larger group below the threshold
-- travels up one level, so it consumes no allocation here.
noncomputable def finish (f : Feed) (e : Directory) (c : Config)
    (b : Parts) (n : Nat) : Action (Cuts.Size × Nat) :=
  select (b.keys = [])
    (fetch b.nodes.head? fun x =>
     need (b.nodes.tail = []) (give (.child x, n))) <|
  select (b.size c < Nat.div c.pageSize 3) (give (.short, n)) <|
    let g := branchGrant f c b.keys n
    need (Lift.storage c e g b.keys) (give (.full g, n + 1))

noncomputable def inner (f : Feed) (d : Directory) (s : Store) (e : Directory)
    (w : Parent) (group : Cuts.Group) (n : Nat) : Action (Cuts.Read × Nat) :=
  fetch (s (peer w)) fun page =>
  fetch (branchAt d (peer w)) fun b =>
  need (Keys b.2) <|
  let joined := (Pair.mk w page b.1 b.2).join group.nodes
  nextWith (buildBranch f e w.c joined n) fun z =>
    let built := z.1.branch joined
    nextWith (finish f (final e built.2) w.c (w.rebuilt built.1) z.2) fun last =>
      give (.inner page b.1 b.2 group z.1 last.1, last.2)

-- An oversized peer stays intact. Only the retained rows of the
-- edited leaf need a page in that case. Otherwise stream the two
-- groups in order into a single builder, which may split again.
noncomputable def near (f : Feed) (pick : Separator) (d : Directory)
    (s : Store) (e : Directory) (w : Parent) (j : Job) (n : Nat) :
    Action (Cuts.Read × Nat) :=
  fetch (s (peer w)) fun page =>
  fetch (leafAt d (peer w)) fun ys =>
  let l := neighbors w j page
  select l.large
    (need (Storage l.c e l.q j.buffer (keyStart l.c l.cut.kept + l.cut.bytes)) <|
     let written := Request.mk l.q (.buildLeaf j.buffer (l.cut.survivorsOf j.xs))
     nextWith (finish f (PageLog.advance e written) l.c l.exchanged (n + 1)) fun last =>
       give (.spare j page ys j.buffer last.1, last.2)) <|
  need (Pairs j.xs ∧ Pairs ys ∧ ordered l.c (l.union j.xs ys)) <|
  let xs := together l j.xs ys
  nextWith (buildLeaf f pick e l.c xs n) fun z =>
    let built := z.1.leaf xs z.2.1
    nextWith (finish f (final e built.2) l.c (w.rebuilt built.1) z.2.2) fun last =>
      give (.merge j page ys z.1 z.2.1 last.1, last.2)

-- The recursive return selects the repair. The caller cannot supply
-- a merge, promoted separator, or replacement child.
noncomputable def repair (f : Feed) (pick : Separator) (d : Directory)
    (s : Store) (e : Directory) (w : Parent) (p : Page) (n : Nat) :
    Reply → Action (Cuts.Read × Nat)
  | .tree q =>
    let own := f.owns w.parent
    let g := branchGrant f w.c w.a.ks n
    let copy := (patch w p q g).copied own
    need (copy = true → Storage w.c e g.p g.buf (BranchBuild.size w.c.keyWidth w.a.ks))
      (give (.redirect q own g, if copy then n + 1 else n))
  | .empty =>
    nextWith (finish f e w.c w.without n) fun z => give (.drop z.1, z.2)
  | .leaf j => near f pick d s e w j n
  | .child x => inner f d s e w (.child x) n
  | .branch b => inner f d s e w (.branch b) n

end Direct.Primitive
