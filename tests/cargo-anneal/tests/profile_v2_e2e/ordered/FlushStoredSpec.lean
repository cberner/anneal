-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushCloseSpec
import FlushSeekSpec
import SpliceTreeSpec

namespace TableProgress.Flush
open Spec Point PageLog
open Dispatch (Data unit)
open TreeFlow.SpliceRun (Batch path visited)
open TreeEdit.Flush (Cursor)

-- Ascending pushes append after the old prefix. Descending pushes
-- prepend in reverse order, and have not yet copied that prefix.
def Selected (xs : List Entry) (descending : Bool) (x : Entry) :=
  if descending then ∃ rest, xs = x :: rest else ∃ rest, xs = rest ++ [x]

def Prepared (b : Batch) (s : Store) (g : TreeEdit.Flush.Gap) (descending : Bool) :
    Option Place → Prop
  | none => b.source = none ∧ g.left = [] ∧ g.right = [] ∧ b.entries = g.run
  | some p =>
    let a := PlanDelete.view b.c p.page
    b.source = some p.old ∧ s p.old.leaf = some p.page ∧
    Fields.LeafFields b.c p.page (g.left ++ g.right) ∧ p.lo = g.left.length ∧
    p.hi = g.left.length + g.right.length ∧
    (if descending then Buffer.Completed a 0 p.lo false g.left g.run
     else Buffer.Completed a 0 p.lo true g.left []) ∧
    Buffer.Completed a p.lo p.hi true g.right (g.left ++ g.run)

-- The value projection passes a mutable buffer handle. Its contents at
-- the splice boundary must be the same bytes as the packed native input,
-- with the same prior path, old header, and increment (not total rows).
def Buffered (b : Batch) (s : Store) (g : TreeEdit.Flush.Gap)
    (p : Option Place) (r : Pending) :=
  Ready r ∧ Selected g.run r.descending r.edge ∧ Scan.LegalGap b.c r.gap ∧
  Prepared b s g r.descending p ∧ b.prior = prior p ∧ r.count ≠ 0 ∧
  b.add = r.count ∧ r.count = g.run.length ∧ b.entries = g.buffer ∧
  b.initial = Dispatch.pack [(1, PlanDelete.helper b.c), (2, prior p),
    (3, TreeFlow.Packing.buffer g.buffer), (4, .word r.count), (1000, b.before)]

def before (p : Option Place) (r : Pending) := state (position p) (present r.box) false

-- Interpret the exact release suffix of Batch.Installed. The allocator
-- decides whether to free each page immediately; its service contract
-- appends the others to this helper's queue before the next call.
inductive Retires (c : Config) (immediate : Page → Bool) :
    List Data → List Dispatch.Event → List Data → Prop where
  | done (q) : Retires c immediate q [] q
  | now {q es out} {p : Page} (free : immediate p = true)
      (tail : Retires c immediate q es out) :
      Retires c immediate q (TreeFlow.released c p :: es) out
  | later {q es out} {p : Page} (wait : immediate p = false)
      (tail : Retires c immediate (q ++ [TreeFlow.num p]) es out) :
      Retires c immediate q (TreeFlow.released c p :: es) out

def Retirement :=
  (∀ c (immediate : Page → Bool) q (ps : List Page),
    Retires c immediate q (ps.map (TreeFlow.released c))
      (q ++ (ps.filter fun p => !(immediate p)).map TreeFlow.num)) ∧
  ∀ (a : TreeFlow.SpliceRun.Frame) x k, (a.redir x).copied a.own = false →
    ∀ immediate q,
      Retires a.p.c immediate q ((a.direct x k).releases.map (TreeFlow.released a.p.c)) q

-- The Rust helper runs conditional_free only after the header store.
-- Retain the queue prefix and append exactly the deferred releases in
-- native order. In-place redirects are not among b.releases.
noncomputable def installed (a : Owner) (b : Batch) (q : Page) (immediate : Page → Bool) :
    Install :=
  let later := b.releases.filter fun p => !(immediate p)
  ⟨Point.present (TreeFlow.header q 999 (b.count + b.add)),
    a.pool.retired ++ later.map TreeFlow.num⟩

def Reject (b : Batch) (a : Owner) (p : Option Place) (r : Pending) :=
  ∀ e, TreeFlow.SpliceRun.Progress.Rejected b e ∧
    (∀ reseek, Applied a a.unchanged b.c p r (.rejected reseek e)) ∧
    Finalize a a.unchanged (before p r) absent absent true (some e)

-- Closing flushes without a seek. The threshold and reversal paths
-- re-seek on the image just committed by this very batch, even after
-- repeated root growth. A denied read does not roll back the splice.
def Published (f : Bool) (cmp : Compare) (b : Batch) (d : Directory) (s : Store)
    (g : TreeEdit.Flush.Gap) (a : Owner) (p : Option Place) (r : Pending) :=
  TreeFlow.SpliceRun.Progress.Complete b d s ∧
  g.original.length = b.count ∧ g.result.length = b.count + b.add ∧
  ∃ x, b.crown.nodes = [x] ∧ b.Installed x.p ∧
    TreeEdit.Commit b.c d s b.log (b.removed ++ visited b.below) fun db =>
      let h := TreeEdit.Flush.height b
      TreeEdit.Stored b.c (final d b.log) db h x.p g.result ∧
      ∃ t, t.root = x.p ∧ t.rows = g.result ∧ WellFormedTree b.c db h t ∧
        ∀ immediate,
          let u := installed a b x.p immediate
          Retires b.c immediate a.pool.retired (b.releases.map (TreeFlow.released b.c)) u.pages ∧
          u.root = rootAt t 999 ∧
          Applied a u b.c p r .finished ∧ Finalize a u (before p r) absent absent false none ∧
          ∀ allow fault,
            let w : Scan.World := ⟨b.c, db, cmp, Scan.probes f b.c cmp, allow⟩
            ∃ z, Refocus w (u.apply a).pool h t 999 r.gap fault z ∧ Applied a u b.c p r z

-- No selected tip, ancestor replies, successful allocation trace or
-- post-state is supplied. The cursor invariant describes the old tree,
-- pending rows and their order. Space includes all newly grown levels.
def Law :=
  Retirement ∧
  (∀ a, Reset a) ∧ (∀ a pos r, Quiet a pos r) ∧
  ∀ f cmp (b : Batch) d s g, Types f b.c → KeyOrder b.c cmp → Separates b.c b.sep →
    b.Inputs d s → Cursor b d s g → ∀ pool : Multi.Pool, pool.allocator = PlanDelete.allocator b.c →
    ∀ descending opening previous,
      let a : Owner := ⟨pool, b.before⟩
      ∃ p x, let r : Pending := ⟨descending, opening, previous, x, b.add⟩
             Buffered b s g p r ∧ Reject b a p r ∧
             (b.SupplyFits d → Published f cmp b d s g a p r)

end TableProgress.Flush
