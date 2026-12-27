-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPrimitiveRepairSpec

namespace Direct.Primitive
open Spec TreeFlow TreeEdit PageLog TreeFlow.Grow TreeFlow.Repair
open TreeFlow.RemovePath BuilderBudget
open TreeFlow.Rebuild (Grant)

def cutSize (a : Cut) := keyStart a.c a.kept + a.bytes

-- The first possible allocation is sized by the retained rows.
-- The decision depends only on the old image and selector. In the
-- merge case the grant is still unused. An oversized peer or a root
-- collapse can consume it, otherwise the builder starts at slot zero.
def firstCut (f : Feed) (d : Directory) (c : Config) (p : Page)
    (page : Bytes) (xs : List Entry) (i : Nat) (allow : Bool) : Action (Job × Nat) :=
  let base : Cut := ⟨c, p, page, [i], p⟩
  let g := f.reserve 0 (cutSize base)
  let a := { base with q := g.p }
  let own := f.owns p
  let n := match a.choice with
    | .rebuild => if Cut.fast allow own a.choice then 0 else 1
    | _ => 0
  need (a.choice = .rebuild → Cut.fast allow own a.choice = false →
        Storage c d g.p g.buf (cutSize base)) <|
    give (⟨a, xs, true, allow, own, g.buf⟩, n)

noncomputable def pull (f : Feed) (pick : Separator) (d : Directory)
    (s : Store) (c : Config) (k : Bytes) (allow : Bool) :
    Nat → Page → Action (Job × Cuts.Path × Nat)
  | 0, p =>
    fetch (s p) fun page =>
    fetch (leafAt d p) fun xs =>
    fetch (f.seek p page k false) fun pos =>
    fetch (xs[pos.1]?) fun row =>
    need (pos.2 = true ∧ row.1 = k) <|
    nextWith (firstCut f d c p page xs pos.1 allow) fun z =>
      give (z.1, .leaf, z.2)
  | h + 1, p =>
    fetch (s p) fun page =>
    fetch (branchAt d p) fun b =>
    fetch (f.seek p page k true) fun pos =>
    fetch (b.1[pos.1]?) fun q =>
    let w : Parent := ⟨⟨c, p, page, b.1, b.2⟩, pos.1⟩
    nextWith (pull f pick d s c k allow h q) fun z =>
    let v := z.2.1.up z.1
    need (Keys b.2 ∧ p ∉ v.ids ∧ Other w d v.ids) <|
    nextWith (repair f pick d s (final d v.rs) w q z.2.2 v.r) fun r =>
      give (z.1, .branch w r.1 z.2.1, r.2)

-- Only a partial leaf or partial branch needs another page at the
-- root. The other replies ignore the grant.
noncomputable def lowerRoot (f : Feed) (c : Config) (e : Directory)
    (p : Page) (n : Nat) : Reply → Action Grant
  | .leaf j =>
    need (Storage j.a.c e j.a.q j.buffer (cutSize j.a)) (give ⟨j.a.q, j.buffer⟩)
  | .branch b =>
    let g := f.reserve n (b.size c)
    need (Storage c e g.p g.buf (b.size c)) (give g)
  | _ => give ⟨p, []⟩

noncomputable def delete (f : Feed) (pick : Separator) (d : Directory) (s : Store)
    (c : Config) (h : Nat) (p : Page) (k : Bytes) (allow : Bool) :
    Action (Job × Cuts.Path × Grant) :=
  nextWith (pull f pick d s c k allow h p) fun z =>
  let u := z.2.1.up z.1
  nextWith (lowerRoot f c (final d u.rs) p z.2.2 u.r) fun g =>
    give (z.1, z.2.1, g)

def DeleteLaw :=
  ∀ f pick d s c h p k allow, Success (delete f pick d s c h p k allow) →
    ∃ j w g, Returns (delete f pick d s c h p k allow) (j, w, g) ∧
      w.Allowed pick j d s ∧ Cuts.Space c (final d (w.up j).rs) g (w.up j).r ∧
      j.a.c = c ∧ (w.up j).t.p = p ∧ j.single = true ∧ j.allow = allow ∧
      j.own = f.owns j.a.p ∧
      (∃ i value, j.a.ids = [i] ∧ j.xs[i]? = some (k, value)) ∧
      Sought f k true (w.up j).t

end Direct.Primitive
