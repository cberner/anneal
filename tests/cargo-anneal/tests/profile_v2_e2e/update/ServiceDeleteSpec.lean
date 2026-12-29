-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ServiceInsertSpec
import EntryCutsSpec

namespace Update.Service
open Spec Dispatch TreeFlow PageLog TreeEdit TreeFlow.Grow TreeFlow.Repair
open TreeFlow.RemovePath BuilderBudget Direct.Cuts
open TreeFlow.Rebuild (Grant)

-- Inspect the arity before testing occupancy. A single child moves
-- up unchanged, even if its parent would have qualified as short.
def finish (c : Config) (e : Directory) (b : Parts) (next : Size → Prop) :=
  test (b.keys = [])
    (∃ x, b.nodes = [x] ∧ next (.child x))
    (test (b.size c < Nat.div c.pageSize 3) (next .short)
      (reserve (fun g => Lift.storage c e g b.keys) fun g => next (.full g)))

def packBranch (c : Config) (e : Directory) (b : Parts) (next : Buffers → Prop) :=
  test (RemovePath.split c b)
    (reserve (fun g => Lift.storage c e g (Lift.leftKeys b)) fun g =>
      reserve (fun h => Lift.storage c (PageLog.advance e (Lift.left b g))
        h (Lift.rightKeys b)) fun h => next (.two g h))
    (reserve (fun g => Lift.storage c e g b.keys) fun g => next (.one g))

def packLeaf (pick : Separator) (c : Config) (e : Directory) (xs : List Entry)
    (next : Buffers → Bytes → Prop) :=
  test (Rebuild.divide c xs)
    (reserve (fun g => g.Fits c e (left xs)) fun g =>
      reserve (fun h => h.Fits c (PageLog.advance e (g.make (left xs)))
        (right xs)) fun h =>
      separateAt c pick (left xs) (right xs) fun k => next (.two g h) k)
    (reserve (fun g => g.Fits c e xs) fun g => next (.one g) [])

-- The child supplies the group. The sibling supplies the other half.
-- Only after packing them may the parent reserve its own page.
def inner (w : Parent) (d : Directory) (s : Store) (e : Directory)
    (group : Group) (next : Read → Prop) :=
  ∃ page ps ks, d (peer w) = some (.branch ps ks) ∧ s (peer w) = some page ∧
    Keys ks ∧
    let b := (Pair.mk w page ps ks).join group.nodes
    packBranch w.c e b fun gs =>
      let z := gs.branch b
      finish w.c (final e z.2) (w.rebuilt z.1) fun f =>
        next (.inner page ps ks group gs f)

def nearby (pick : Separator) (w : Parent) (d : Directory) (s : Store)
    (e : Directory) (j : Job) (next : Read → Prop) :=
  ∃ page ys, d (peer w) = some (.leaf ys) ∧ s (peer w) = some page ∧
    let l := neighbors w j page
    test (l.n = 1 ∧ l.c.pageSize ≤ LeafEdit.total l.c l.peer)
      (∃ buf, Storage l.c e l.q buf (keyStart l.c l.cut.kept + l.cut.bytes) ∧
        finish l.c (PageLog.advance e
          ⟨l.q, .buildLeaf buf (l.cut.survivorsOf j.xs)⟩) l.exchanged fun f =>
          next (.spare j page ys buf f))
      (Pairs j.xs ∧ Pairs ys ∧ ordered l.c (l.union j.xs ys) ∧
        let xs := together l j.xs ys
        packLeaf pick l.c e xs fun gs k =>
          let z := gs.leaf xs k
          finish l.c (final e z.2) (w.rebuilt z.1) fun f =>
            next (.merge j page ys gs k f))

def unwind (pick : Separator) (w : Parent) (p : Page)
    (d : Directory) (s : Store) (e : Directory) (next : Read → Prop) :
    Reply → Prop
  | .tree q =>
    ∃ own g,
      ((patch w p q g).copied own = true →
        Storage w.c e g.p g.buf (BranchBuild.size w.c.keyWidth w.a.ks)) ∧
      next (.redirect q own g)
  | .empty => finish w.c e w.without fun f => next (.drop f)
  | .leaf j => nearby pick w d s e j next
  | .branch b => inner w d s e (.branch b) next
  | .child x => inner w d s e (.child x) next

def deleting (c : Config) (p : Page) (page : Bytes) (xs : List Entry)
    (i : Nat) (q : Page) (own : Bool) (buf : Bytes) : Job :=
  ⟨⟨c, p, page, [i], q⟩, xs, true, true, own, buf⟩

def baseCut (j : Job) : Up :=
  ⟨⟨j.reply, j.immediate, [j.a.p]⟩, j.start, []⟩

-- Both the key and the ownership answer belong to this invocation.
-- No input identifies the removed value, the disposition, the
-- sibling action, an installed root or the contents after release.
inductive Deletion (cmp : Compare) (pick : Separator) (d : Directory)
    (s : Store) (c : Config) (k : Bytes) : Job → Up → Prop where
  | hit (p page xs i q own buf)
      (opened : d p = some (.leaf xs)) (read : s p = some page)
      (slot : probe c cmp k page false = some (i, true))
      (room : (deleting c p page xs i q own buf).a.Grant d true own buf) :
    Deletion cmp pick d s c k (deleting c p page xs i q own buf)
      (baseCut (deleting c p page xs i q own buf))
  | rise (w : Parent) {j u} (cfg : w.c = c)
      (topology : Frame w d s u.t.p u.ids)
      (slot : ∃ hit, probe c cmp k w.a.page true = some (w.i, hit))
      (child : Deletion cmp pick d s c k j u) (step : Step)
      (calls : unwind pick w u.t.p d s (final d u.rs)
        (fun reply => reply.apply w u.t.p = step) u.r) :
    Deletion cmp pick d s c k j
      ⟨⟨step.r, u.rs ++ step.rs, u.ids ++ step.ids⟩, above w u.t step.r,
        u.hs ++ [save w step.r]⟩

-- The caller asks for a destination only for an unfinished group.
def collapse (c : Config) (e : Directory) (r : Reply)
    (next : Option Child → List Request → Prop) : Prop :=
  match r with
  | .empty => next none []
  | .tree p => next (some (p, stale)) []
  | .child x => next (some x) []
  | .leaf j =>
    ∃ buf, Storage j.a.c e j.a.q buf (keyStart j.a.c j.a.kept + j.a.bytes) ∧
      next (some (j.a.q, stale)) [⟨j.a.q, .buildLeaf buf (j.a.survivorsOf j.xs)⟩]
  | .branch b =>
    reserve (fun g => Storage c e g.p g.buf (b.size c))
      fun g => next (some (g.p, stale)) [Lift.single b g]

end Update.Service
