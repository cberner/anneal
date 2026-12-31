-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceRunSpec

namespace TreeFlow.SpliceRun.Progress
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir
open Splice (Arm)
open Packing (Supply)

-- Consume a partition and its actual allocation log together. The rank is
-- the number of rows or children not yet committed to a group. The sparse
-- leaf tail contributes two writes even when built by one split call.
inductive Groups {α : Type} (write : Nat → List α → Request) :
    Nat → List (List α) → List Request → Prop where
  | done (i) : Groups write i [] []
  | step {i xs more rs}
      (less : more.flatten.length < (xs :: more).flatten.length)
      (next : Groups write (i + 1) more rs) :
      Groups write i (xs :: more) (write i xs :: rs)

-- makeLeaves iterates over the front, not the balanced partition. Its
-- changing offset must reach the optional split tail without overshoot.
namespace LeafPass
open Packing

def Advances (total : Nat) (tail : List Entry) :
    Nat → List (List Entry) → Prop
  | i, [] => i + tail.length = total
  | i, xs :: more =>
    let j := i + xs.length
    j ≤ total ∧ total - j < total - i ∧ Advances total tail j more

def Runs (b : Batch) :=
  let greedy := Splice.leaves b.c [] b.entries
  ∃ front tail es, Tail b.c b.entries greedy front tail es ∧
    b.plan = front ++ divided tail ∧
    Advances b.entries.length tail 0 front ∧
    (tail ≠ [] → 2 ≤ tail.length ∧ tail.length ≤ 131070) ∧
    Trace body_117 (replacementArgs b.c b.entries)
      (initialCalls b.c b.entries (ranges 0 greedy) ++ (es ++
        makeLeaves b.c b.entries tail b.first b.sep 0 0 front))
      (reply b.leaves)

end LeafPass

def Branches (c : Config) (xs : List Arm) (gs : Supply) :=
  Level.Build c xs gs ∧ (Level.batches c xs).flatten = xs ∧
  Groups (fun i => Level.write (gs i)) 0 (Level.batches c xs)
    (Level.changes c xs gs)

-- Redirect or rebuild consumes one saved frame, irrespective of how many
-- children the rebuild produces. Only rebuild packs new branch groups.
inductive Spine : List Frame → List Arm → Prop where
  | done (xs) : Spine [] xs
  | step {a : Frame} {fs : List Frame} {xs : List Arm}
      (less : fs.length < (a :: fs).length)
      (call : a.Called xs)
      (packed : (a.routeAt xs).2 = none →
        Branches a.p.c (Repack.children a.p xs) a.supply)
      (next : Spine fs (a.action xs).nodes) : Spine (a :: fs) xs

-- No fuel in this relation. Each edge names its builder, event and writes;
-- ending on a multi-node frontier or on an empty one is impossible.
inductive Root (c : Config) : Directory → Store → List Arm → Stage → Prop where
  | done {d s} (x : Arm) : Root c d s [x] ⟨[x], [], []⟩
  | step {d s db} {xs : List Arm} (gs : Supply) {t : Stage}
      (many : 1 < xs.length) (packed : Branches c xs gs)
      (less : (Level.parents c xs gs).length < xs.length)
      (grant : Level.Grants c gs d 0 (Level.batches c xs))
      (ran : Step c d s (Level.changes c xs gs) db)
      (next : Root c (final d (Level.changes c xs gs)) db
        (Level.parents c xs gs) t) :
      Root c d s xs ⟨t.nodes,
        Repack.packNodes c xs (Level.parents c xs gs) :: t.events,
        Level.changes c xs gs ++ t.writes⟩

def Complete (b : Batch) (d : Directory) (s : Store) :=
  b.Audit ∧ LeafPass.Runs b ∧ b.plan.flatten = b.entries ∧
  Groups (fun i => (b.first i).make) 0 b.plan b.requests ∧
  Spine b.below b.made ∧
  (∃ mid top, Step b.c d s b.requests mid ∧
    Step b.c (final d b.requests) mid b.spine.writes top ∧
    Root b.c (final (final d b.requests) b.spine.writes) top
      b.spine.nodes b.crown) ∧
  ∃ x db, b.crown.nodes = [x] ∧ b.Installed x.p ∧ Step b.c d s b.log db ∧
    ∃ node, final d b.log x.p = some node

-- At the caller boundary, an error reply from build_replacement_leaves
-- propagates with the original root. This does not model callee rollback.
def Rejected (b : Batch) (e : Data) :=
  Path body_13 (fun _ => False)
    (stores body_13 125 126 (present e) b.before) 0 b.initial
    [Packing.count b.entries, .call Site.replacement
      (Packing.replacementArgs b.c b.entries) (present e)]

-- The first assertion rejects an empty splice. Check the block reached
-- on failure, including the absence of a return or unwind continuation.
def Empty (b : Batch) :=
  Path body_13 (fun _ => False) (fun pc _ => pc = 3 ∧
    ∃ msg, body_13.basicBlocks[pc]? = some
      ⟨[.storageDead 7, .storageLive 9],
        .coreCall .panicAbort [.constant msg] ⟨9, []⟩ none .unreachable, false⟩)
    0 b.initial [Packing.count b.entries]

def Law : Prop :=
  (∀ (b : Batch) d s, b.Inputs d s → b.SupplyFits d → Complete b d s) ∧
  (∀ (b : Batch) e, b.entries ≠ [] → Rejected b e) ∧
  (∀ b : Batch, b.entries = [] → Empty b)

end TreeFlow.SpliceRun.Progress
