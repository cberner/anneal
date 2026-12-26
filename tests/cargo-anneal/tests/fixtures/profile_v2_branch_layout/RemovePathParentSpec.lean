-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CascadeStepSpec
import NearLawSpec
import CursorSpec
import SpliceRunSpec

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

structure Job where
  a : Cut
  xs : List Entry
  single : Bool
  allow : Bool
  own : Bool
  buffer : Bytes

namespace Job

def n (j : Job) := j.a.ids.length
def sel (j : Job) := Finish.selector j.single j.a.ids

structure Open (j : Job) (d : Directory) (s : Store) : Prop where
  whereAt : d j.a.p = some (.leaf j.xs)
  saved : s j.a.p = some j.a.page
  nonempty : j.a.ids ≠ []
  legal : Legal j.xs.length j.a.ids
  one : j.single = true → ∃ i, j.a.ids = [i]
  space : j.a.Grant d j.allow j.own j.buffer

def requests (j : Job) :=
  j.a.requests j.xs j.single j.allow j.own j.buffer j.a.choice

-- A single in-place removal returns a value guard. The leaf still
-- contains the removed value until the guard drops after root repair.
-- Bulk removal erases immediately.
def delayed (j : Job) := j.single && Cut.fast j.allow j.own j.a.choice

def immediate (j : Job) := if j.delayed then [] else j.requests

def pending (j : Job) :=
  if j.delayed then [Request.mk j.a.p (.erase j.xs j.a.ids true)] else []

end Job

-- Keep the original leaf and selector for deferred repair. The
-- directory after an erase no longer has to contain the old image.
inductive Reply where
  | tree (p : Page)
  | empty
  | leaf (j : Job)
  | branch (b : Parts)
  | child (x : Child)

def Reply.arg : Reply → Data
  | .tree p => subtree p
  | .empty => gone
  | .leaf j => pendingLeaf j.a.page j.sel
  | .branch b => b.result
  | .child x => collapse x.1 x.2.toNat

def Job.reply (j : Job) : Reply :=
  match j.a.choice with
  | .delete => .empty
  | .merge => .leaf j
  | .rebuild =>
    .tree (if Cut.fast j.allow j.own .rebuild then j.a.p else j.a.q)

-- Check a return against the original store and the current directory.
-- The removed count and original page number are threaded through the
-- path so the root can recover the right length for a leaf.
def Sound (c : Config) (d : Directory) (s : Store) (m : Nat) (p : Page)
    (e : Directory) : Reply → Prop
  | .tree q => Held e q
  | .empty => ∃ xs, d p = some (.leaf xs) ∧ m = xs.length
  | .leaf j => j.a.c = c ∧ j.a.p = p ∧ j.n = m ∧ j.Open d s ∧
      j.a.choice = .merge ∧ j.a.kept = j.xs.length - m
  | .branch b => Parts.Fits c b ∧ Parts.Under c b
  | .child x => Held e x.1

def Inputs (c : Config) (d : Directory) (s : Store) :=
  Supported c ∧ Disjoint d ∧ Present c s d

def ResultAt (c : Config) (d : Directory) (s : Store) (m : Nat) (p : Page)
    (rs : List Request) (ids : List Page) (r : Reply) :=
  Verified c d s rs ∧ Protect d rs ids ∧ Sound c d s m p (final d rs) r

def LeafLaw : Prop :=
  ∀ (j : Job) d s, Inputs j.a.c d s → j.Open d s →
    j.a.Execution ∧ (∀ i, j.a.ids = [i] →
      Single.Execution ⟨j.a.c, j.a.p, j.a.page, i, j.a.q⟩) ∧
    j.reply.arg = j.a.completed j.sel j.allow j.own j.a.choice ∧
    j.n ≤ j.xs.length ∧
    ResultAt j.a.c d s j.n j.a.p j.requests [j.a.p] j.reply

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

-- Parent finalization first inspects a single child, then measures
-- a nontrivial branch. Only the third case writes a new page.
inductive Finalize (c : Config) (d : Directory) (b : Parts) :
    Reply → List Request → Prop where
  | child (x : Child) (only : b.nodes = [x]) :
    Finalize c d b (.child x) []
  | save (under : Parts.Under c b) :
    Finalize c d b (.branch b) []
  | build (more : b.keys ≠ []) (large : Nat.div c.pageSize 3 ≤ b.size c)
      (g : Grant) (space : Lift.storage c d g b.keys) :
    Finalize c d b (.tree g.p) [Lift.single b g]

def FinalCall (c : Config) (b : Parts) : Reply → Prop
  | .child x => Finish.Promote x c.pageSize
  | .branch _ => Finish.PartialResult b c
  | .tree p => Finish.FullResult b c p
  | _ => False

-- Discard the replaced pages only after writing the last branch.
-- A forwarded child must survive both the sibling and parent releases.
def releases (ps : List Page) := ps.map SpliceRun.retire

def Remains (d : Directory) (ps : List Page) (q : Page) :=
  Held d q ∧ q ∉ ps

def Produced (c : Config) (d : Directory) (s : Store) (rs : List Request) :=
  Verified c d s rs ∧ Protect d rs []

def Changed (c : Config) (d : Directory) (s : Store) (rs : List Request)
    (ps : List Page) (r : Reply) :=
  Verified c d s rs ∧ Protect d rs ps ∧
    ∀ d₀ s₀ m p, Sound c d₀ s₀ m p (final d rs) r

def FinalLaw : Prop :=
  ∀ c d s b ps r rs, Inputs c d s → Finalized c b →
    (∀ p, p ∈ ps → Held d p) → ps.Nodup →
    (∀ x, b.nodes = [x] → Remains d ps x.1) →
    Finalize c d b r rs →
    FinalCall c b r ∧ Changed c d s (rs ++ releases ps) ps r

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

-- Repacking a sibling pair can yield two pages again. A branch
-- promotes the middle key. A leaf uses the separator interface.
def middle (b : Parts) := (b.keys[Lift.mid b]?).getD []

def split (c : Config) (b : Parts) :=
  splitBranch c b.keys.length b.keys.flatten.length

inductive BranchGrants (c : Config) (d : Directory) (b : Parts) :
    Joined → List Request → Prop where
  | one (small : ¬split c b) (g : Grant) (space : Lift.storage c d g b.keys) :
    BranchGrants c d b (.one g.p) [Lift.single b g]
  | two (large : split c b) (g h : Grant)
      (left : Lift.storage c d g (Lift.leftKeys b))
      (right : Lift.storage c (PageLog.advance d (Lift.left b g))
        h (Lift.rightKeys b)) :
    BranchGrants c d b (.two g.p (middle b) h.p) [Lift.left b g, Lift.right b h]

noncomputable def left (xs : List Entry) := xs.take (Rebuild.cut xs)
noncomputable def right (xs : List Entry) := xs.drop (Rebuild.cut xs)

inductive LeafGrants (c : Config) (d : Directory) (xs : List Entry) :
    Joined → List Request → Prop where
  | one (small : ¬Rebuild.divide c xs) (g : Grant) (space : g.Fits c d xs) :
    LeafGrants c d xs (.one g.p) [g.make xs]
  | two (large : Rebuild.divide c xs) (g h : Grant)
      (first : g.Fits c d (left xs))
      (second : h.Fits c (PageLog.advance d (g.make (left xs))) (right xs))
      (k : Bytes) (key : Key c k) :
    LeafGrants c d xs (.two g.p k h.p) [g.make (left xs), h.make (right xs)]

def Built (c : Config) (d : Directory) (s : Store) (test : Prop) (z : Joined)
    (rs : List Request) :=
  Produced c d s rs ∧ Choose test z ∧ z.Good c ∧
    ∀ x, x ∈ z.nodes → Held (final d rs) x.1 ∧
      ∀ q, Held d q → x.1 ≠ q

def PackLaw : Prop :=
  (∀ c d s b z rs, Inputs c d s → Lift.Fits c b → Lift.Packed c b d s →
    BranchGrants c d b z rs → Built c d s (split c b) z rs) ∧
  (∀ c d s xs z rs, Inputs c d s → Rebuild.Packed c d s xs →
    LeafGrants c d xs z rs → Built c d s (Rebuild.divide c xs) z rs)

end TreeFlow.RemovePath

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

-- Input topology only. Other subtrees have live roots outside the
-- descent path. Keys are constrained by the caller's field limit.
def Other (w : Parent) (d : Directory) (ids : List Page) :=
  ∀ i q, i ≠ w.i → w.a.ps[i]? = some q →
    Held d q ∧ q ≠ w.parent ∧ q ∉ ids

structure Frame (w : Parent) (d : Directory) (s : Store) (p : Page)
    (ids : List Page) : Prop where
  whereAt : d w.parent = some (.branch w.a.ps w.a.ks)
  saved : s w.parent = some w.a.page
  child : w.a.ps[w.i]? = some p
  keys : Keys w.a.ks
  off : w.parent ∉ ids
  other : Other w d ids

def peer (w : Parent) := w.number w.neighbor
def replaced (w : Parent) := [peer w, w.parent]

def Same (d : Directory) (s : Store) (e : Directory) (db : Store) (q : Page) :=
  e q = d q ∧ db q = s q

-- Current store after the child returns. Both the parent and the
-- neighboring subtree are still available for the next read.
structure Current (w : Parent) (d : Directory) (s : Store)
    (e : Directory) (db : Store) (p : Page) : Prop where
  parent : w.Live e db
  child : w.a.ps[w.i]? = some p
  others : Other w e []
  peerSaved : Same d s e db (peer w)
  peerHeld : Held e (peer w)
  apart : peer w ≠ w.parent

def Apply (w : Parent) (r u : Reply) :=
  ∃ es, Trace body_0 (w.source r.arg) es (success u.arg)

def Repaired (w : Parent) (e : Directory) (db : Store)
    (r u : Reply) (ts : List Request) (ids : List Page) :=
  Apply w r u ∧ Changed w.c e db ts ids u

def JoinLaw : Prop :=
  ∀ w d s z test rs u ts, Inputs w.c d s →
    (∀ q, q ∈ replaced w → Held d q) → (replaced w).Nodup →
    Built w.c d s test z rs → w.Changed z →
    Finalize w.c (final d rs) (w.rebuilt z) u ts →
    FinalCall w.c (w.rebuilt z) u ∧
      Changed w.c d s (rs ++ (ts ++ releases (replaced w))) (replaced w) u

end TreeFlow.RemovePath
