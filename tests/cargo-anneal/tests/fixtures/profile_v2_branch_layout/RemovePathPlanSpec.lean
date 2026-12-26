-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemovePathParentSpec

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

-- A merged sibling pair may split again. The parent finalizes with
-- exactly the pages and separator just produced by that operation.
def completed (w : Parent) (rs ts : List Request) :=
  rs ++ (ts ++ releases (replaced w))

inductive Inner (a : Pair) (e : Directory) : Reply → Reply → List Request → Prop where
  | child (x : Child) {z rs u ts}
      (grants : BranchGrants a.p.c e (a.join (Pair.root x)) z rs)
      (finish : Finalize a.p.c (final e rs) (a.p.rebuilt z) u ts) :
    Inner a e (.child x) u (completed a.p rs ts)
  | branch (b : Parts) {z rs u ts}
      (grants : BranchGrants a.p.c e (a.join b) z rs)
      (finish : Finalize a.p.c (final e rs) (a.p.rebuilt z) u ts) :
    Inner a e (.branch b) u (completed a.p rs ts)

def InnerLaw : Prop :=
  ∀ (a : Pair) d s e db m p r u ts, Current a.p d s e db p →
    d a.peer.p = some (.branch a.ps a.ks) → s a.peer.p = some a.page →
    Keys a.ks → Sound a.p.c d s m p e r → Inner a e r u ts →
    Repaired a.p e db r u ts (replaced a.p)

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

def neighbors (w : Parent) (j : Job) (page : Bytes) : Leaves :=
  ⟨w, j.a.page, page, j.a.ids, j.single, j.a.q⟩

def together (l : Leaves) (xs ys : List Entry) :=
  l.union (l.cut.survivorsOf xs) ys

-- The large singleton exception leaves its page in the directory.
-- The general path repacks the two sets of rows in subtree order.
inductive Near (l : Leaves) (e : Directory) (xs ys : List Entry) :
    Reply → List Request → List Page → Prop where
  | spare (large : l.large) (buf : Bytes)
      (space : Storage l.c e l.q buf (keyStart l.c l.cut.kept + l.cut.bytes))
      {u ts} (finish : Finalize l.c (PageLog.advance e
        ⟨l.q, .buildLeaf buf (l.cut.survivorsOf xs)⟩) l.exchanged u ts) :
    Near l e xs ys u
      (⟨l.q, .buildLeaf buf (l.cut.survivorsOf xs)⟩ :: (ts ++ releases [l.p.parent]))
      [l.p.parent]
  | merge (small : ¬l.large) (first : Pairs xs) (second : Pairs ys)
      (order : ordered l.c (l.union xs ys)) {z rs u ts}
      (grants : LeafGrants l.c e (together l xs ys) z rs)
      (finish : Finalize l.c (final e rs) (l.p.rebuilt z) u ts) :
    Near l e xs ys u (completed l.p rs ts) (replaced l.p)

def NearLaw : Prop :=
  ∀ w j page ys d s e db m p u ts ps, Inputs w.c d s → Current w d s e db p →
    d (peer w) = some (.leaf ys) → s (peer w) = some page →
    Sound w.c d s m p e (.leaf j) →
    Near (neighbors w j page) e j.xs ys u ts ps →
    Repaired w e db (.leaf j) u ts ps

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

def patch (w : Parent) (p q : Page) (g : Grant) : Redirect :=
  ⟨w.a, w.i, p, q, g.p⟩

def copied (a : Redirect) (d : Directory) (own : Bool) (old : Bytes) :=
  a.copied own = true →
    Storage a.a.c d a.q old (BranchBuild.size a.a.c.keyWidth a.a.ks)

def updates (a : Redirect) (own : Bool) (old : Bytes) :=
  a.requests own old ++ if a.copied own then [⟨a.a.p, .retire⟩] else []

inductive Local (w : Parent) (p : Page) (e : Directory) :
    Reply → Reply → List Request → Prop where
  | redirect (q : Page) (g : Grant) (own : Bool)
      (space : copied (patch w p q g) e own g.buf) :
    Local w p e (.tree q) (.tree ((patch w p q g).returned own))
      (updates (patch w p q g) own g.buf)
  | drop {u ts} (action : Finalize w.c e w.without u ts) :
    Local w p e .empty u (ts ++ releases [w.parent])

def LocalLaw : Prop :=
  ∀ w d s e db m p r u ts, Current w d s e db p →
    (r ≠ .empty → Sound w.c d s m p e r) →
    Local w p e r u ts → Repaired w e db r u ts [w.parent]

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

-- Five possible return tags. Child and Branch both merge with a
-- neighboring branch. A saved leaf consults its neighboring leaf.
inductive Action (w : Parent) (p : Page) (d : Directory) (s : Store)
    (e : Directory) : Reply → Reply → List Request → List Page → Prop where
  | simple {r u ts} (act : Local w p e r u ts) :
    Action w p d s e r u ts [w.parent]
  | inner (page : Bytes) (ps : List Page) (ks : List Bytes)
      (whereAt : d (peer w) = some (.branch ps ks))
      (saved : s (peer w) = some page) (keys : Keys ks)
      {r u ts} (act : Inner ⟨w, page, ps, ks⟩ e r u ts) :
    Action w p d s e r u ts (replaced w)
  | near (j : Job) (page : Bytes) (ys : List Entry)
      (whereAt : d (peer w) = some (.leaf ys)) (saved : s (peer w) = some page)
      {u ts ps} (act : Near (neighbors w j page) e j.xs ys u ts ps) :
    Action w p d s e (.leaf j) u ts ps

def ActionLaw : Prop :=
  ∀ w p d s e db m r u ts ps, Inputs w.c d s → Current w d s e db p →
    (r ≠ .empty → Sound w.c d s m p e r) → Action w p d s e r u ts ps →
    Repaired w e db r u ts ps

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

-- Both callers traverse the same sequence of pages. Search descends
-- from the root. A saved cursor enumerates the same frames in reverse.
def Job.start (j : Job) : Driver.Search :=
  .stop j.a.p j.a.page j.xs (j.a.ids.headD 0) j.a.q j.own

def above (w : Parent) (t : Driver.Search) (u : Reply) : Driver.Search :=
  .frame w.parent w.a.page w.a.ps w.a.ks w.i t u.arg

def save (w : Parent) (u : Reply) : Driver.Hop := ⟨w, u.arg⟩

inductive Plan (j : Job) (d : Directory) (s : Store) :
    Driver.Search → List Driver.Hop → Reply → List Request → List Page → Prop where
  | start (op : j.Open d s) : Plan j d s j.start [] j.reply j.immediate [j.a.p]
  | step (w : Parent) {t hs r rs ids u ts ps}
      (config : w.c = j.a.c) (openPage : Frame w d s t.p ids)
      (lower : Plan j d s t hs r rs ids)
      (action : Action w t.p d s (final d rs) r u ts ps) :
    Plan j d s (above w t u) (hs ++ [save w u]) u (rs ++ ts) (ids ++ ps)

inductive Walk (j : Job) (d : Directory) (s : Store) :
    Driver.Search → List Driver.Hop → Reply → List Request → List Page → Prop where
  | start (done : ResultAt j.a.c d s j.n j.a.p j.immediate [j.a.p] j.reply) :
    Walk j d s j.start [] j.reply j.immediate [j.a.p]
  | step (w : Parent) {t hs r rs ids u ts ps db}
      (config : w.c = j.a.c) (openPage : Frame w d s t.p ids)
      (lower : Walk j d s t hs r rs ids)
      (action : Action w t.p d s (final d rs) r u ts ps)
      (ran : PageLog.execute w.c s rs = some db)
      (current : Current w d s (final d rs) db t.p)
      (upper : Repaired w (final d rs) db r u ts ps) :
    Walk j d s (above w t u) (hs ++ [save w u]) u (rs ++ ts) (ids ++ ps)

def Checked (j : Job) (d : Directory) (s : Store) (t : Driver.Search)
    (hs : List Driver.Hop) (r : Reply) (rs : List Request) (ids : List Page) :=
  ResultAt j.a.c d s j.n t.p rs ids r ∧ Walk j d s t hs r rs ids ∧
    j.Open d s ∧ j.a.Execution ∧
    j.reply.arg = j.a.completed j.sel j.allow j.own j.a.choice ∧
    j.n ≤ j.xs.length ∧
    Driver.top hs j.reply.arg = r.arg ∧
    (∀ h, h ∈ hs → Driver.Returned h.after) ∧
    (j.single = true →
      t.Open d s true ∧ t.report j.a.c j.allow true = r.arg)

def PathLaw : Prop :=
  ∀ j d s t hs r rs ids, Inputs j.a.c d s → Plan j d s t hs r rs ids →
    Checked j d s t hs r rs ids

end TreeFlow.RemovePath
