-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PreSweep

namespace MVCC.Isolation.Driver.Loops
open Flow Reclaim

-- Observe the actual call, Try operand and branch on each error
-- path. Failure of a later operation implies a successful sweep.
inductive Stage where
  | skipped | failed | finished

def stage : ReturnCode.Early → Stage
  | .data | .hold | .oldest => .skipped
  | .sweep | .pending => .failed
  | .allocated | .system | .delete | .repair | .checksum
  | .firstFlush | .store | .secondFlush | .finalize => .finished

def scanSite (branch : Nat) : Flow.Event → Bool
  | .call i name _ =>
    name == TableMir.durableSweep.path || name == TableMir.volatileSweep.path ||
      i == branch
  | .branch (.tag (.result i)) _ => i == branch
  | _ => false

def seen (e : ReturnCode.Early) (policy : ReturnCode.Repair) :=
  let test := match e.mode with
    | .immediate => 32
    | .deferred => 4
  (e.log policy).map (List.filter (scanSite test))

def atScan (m : Durability) (st : Stage) : List Flow.Event :=
  let armId := match st with
    | .failed => 1
    | _ => 0
  match st, m with
  | .skipped, _ => []
  | _, .immediate =>
    [.call 31 TableMir.durableSweep.path [.input 1, .result 30],
     tried 32 31, arm 32 armId]
  | _, .deferred =>
    [.call 3 TableMir.volatileSweep.path [.input 1, .result 2],
     tried 4 3, arm 4 armId]

-- Follow one range element. none rejects a malformed controller.
-- Skip means the system id was absent from the work set. Otherwise
-- retain whether the call to Vec::push occurred, independently of
-- whether a page will be freed.
inductive Report where
  | skip
  | accept (push : Bool)

def pushId (m : Durability) (f : Family) (pending different : Bool) :
    Option Report :=
  match m, f with
  | .immediate, _ =>
    match sectionEvents TableMir.extract 22 47 [1, 0, Slots.bit different, 0]
        [34, 36, 40] with
    | some [.call 34 _ _, .call 36 _ [.input 33, .result 30], .call 40 _ _,
        .stopped 47] => some (.accept true)
    | some [.call 34 _ _, .call 40 _ _, .stopped 47] => some (.accept false)
    | _ => none
  | .deferred, .system =>
    let path := if pending then [1, 0, 1, Slots.bit different] else [1, 0, 0]
    match (turn TableMir.systemSweep 23 path).map (List.filter (focus [33, 38, 40])) with
    | some [.call 33 _ _, .stopped 23] => some .skip
    | some [.call 33 _ _, .call 38 _ _, .stopped 23] => some (.accept false)
    | some [.call 33 _ _, .call 38 _ _, .call 40 _ [.input 33, .result 31],
        .stopped 23] => some (.accept true)
    | _ => none
  | .deferred, .data =>
    match (turn UnpersistedMir.process 9 [1]).map (List.filter (focus [14, 19, 21])) with
    | some [.call 14 _ _, .call 19 _ [.result 18, .field (.field (.result 9) 0) 0,
         .result 15], .call 21 _ [.input 14, .field (.field (.result 9) 0) 0],
         .stopped 9] => some (.accept true)
    | _ => none

-- A get miss finishes the whole id. Project the sequence of gets
-- needed to reach a given element of the ordered system range.
-- No later key can be reached through a missing pagination key.
def getPart (hit : Bool) : Option Bool :=
  let cut := if hit then 71 else 49
  let path := if hit then [0, 1, 0] else [0, 0]
  match sectionEvents TableMir.systemSweep 54 cut path [54, 62, 142] with
  | some [.call 54 _ [.input 21, .input 99], .call 62 _ _, .stopped 71] => some true
  | some [.call 54 _ [.input 21, .input 99], .call 142 _ [.input 4, .input 98],
      .stopped 49] => some false
  | _ => none

def gets (found : Nat → Bool) : Nat → Option Bool
  | 0 => getPart (found 0)
  | i + 1 => (gets found i).bind fun live =>
    if live then getPart (found (i + 1)) else some false

def fetch (m : Durability) (f : Family) (table : List Row) (k : Key) :=
  match m, f with
  | .deferred, .system => gets (fun i =>
      table.any fun r => r.key.id == k.id && r.key.part == i) k.part
  | _, _ => some true

-- Decode the callback argument on each iteration. For an in-memory
-- vector the filter negates the return from free_if_unpersisted.
-- A system row pushes that page onto the replacement on failure.
def freed (m : Durability) (f : Family) (hit tracked last : Bool) : Option Bool :=
  match m with
  | .immediate =>
    match turn TableMir.extract 47 [1], trace TableMir.durableRelease [0],
        trace CommitMir.afterRelease [0] with
    | some [_, _, .call 49 _ [.input 4, .op "tuple" [.field (.result 47) 0]],
        .stopped 47],
      some [_, _, .call 8 _ [_, .input 2, .result 7], _, _],
      some [.store (.field (.input 1) 0) (.lit 1), _, _,
        .call 8 _ [_, .input 2, .result 7], _, _] => some true
    | _, _, _ => none
  | .deferred =>
    (claimed hit tracked last).bind fun removed =>
      match f with
      | .system => (TableCode.keepPage removed).map (!·)
      | .data =>
        match trace UnpersistedMir.keep [], trace TableMir.volatileRelease [] with
        | some [.call 0 _ [_, .op "tuple" [.input 2]], .returned (.op "Not" [.result 0])],
          some [_, _, .call 2 _ [_, .input 2, .result 1], _, .returned (.result 2)] =>
          some (!(!removed))
        | _, _ => none

-- Presence of an allocation tracking entry and whether its vector is
-- now empty can vary at every claim without changing the return value.
abbrev Tracking := Nat → Bool × Bool

def drain (m : Durability) (f : Family) (hit : Nat → Bool) (info : Tracking) :
    List Nat → Option (List Nat)
  | [] => some []
  | p :: ps =>
    (freed m f (hit p) (info p).1 (info p).2).bind fun release =>
      (drain m f hit info ps).map fun rest => if release then p :: rest else rest

-- These loop-carried locals identify the receiver, closure, output
-- and iterator in the memory pass, and the receiver and iterator
-- while marking the concatenation of processed ids.
def Carry :=
  origins UnpersistedMir.process 0 9 [] [1, 4, 14, 20] =
    some [.input 1, .input 4, .result 6, .result 7] ∧
  turnOrigins UnpersistedMir.process 9 [1] [1, 4, 14, 20] =
    some [.input 1, .input 4, .input 14, .input 20] ∧
  origins TableMir.volatileSweep 0 17 [1, 0] [1, 52] = some [.input 1, .result 26] ∧
  turnOrigins TableMir.volatileSweep 17 [1] [1, 52] = some [.input 1, .input 52]

-- Distinguish a failed durable data extraction from a failed system
-- extraction. Deferred data has no Try edge. All three failures
-- return the actual residual without marking any id as processed.
open ReclaimCode TableMir in
def Breaks :=
  events durableSweep [1, 1] [7, 8, 12, 14, 15, 17, 18, 22] =
    some [TableCode.drainTable 7 6 data, tried 8 7, errorExit 12 8,
      .returned (.result 12)] ∧
  events durableSweep [1, 0, 1] [7, 8, 12, 14, 15, 17, 18, 22] =
    some [TableCode.drainTable 7 6 data, tried 8 7, TableCode.drainTable 14 29 system,
      tried 15 14, errorExit 18 15, .returned (.result 18)] ∧
  events volatileSweep [1, 1] [7, 8, 9, 12, 13, 21] =
    some [.call 7 UnpersistedMir.process.path
      [.result 6, .result 5, .input 2, .op volatileRelease.path [member 1 1]],
      .call 8 systemSweep.path [.input 1, .input 2, system],
      tried 9 8, errorExit 13 9, .returned (.result 13)]

-- A range service supplies the rows in order. The durable iterator
-- stops at (hi, 0). Both deferred ranges start at (oldest work, 0).
-- For system rows project two traversals in key order. First test
-- membership and deduplicate candidate ids. The get loop then reaches
-- the pages of this key exactly when it finds every part through it.
-- Missing parts do not undo the processed id.
inductive Step where
  | skip
  | visit (push : Bool) (pages : List Nat)

variable {M : Type}

def inWindow (x : World M) (m : Durability) (hi : Nat) (k : Key) :=
  match m with
  | .immediate => true
  | .deferred => decide (low x.window hi ≤ k.id)

def step (x : World M) (m : Durability) (f : Family) (table : List Row)
    (info : Tracking) (hi : Nat) (last : Option Nat) (r : Row) :=
  if r.key.id < hi ∧ inWindow x m hi r.key then
    let test := x.window.work.contains r.key.id
    (pushId m f test (decide (last ≠ some r.key.id))).bind fun response =>
      match response with
      | .skip => some Step.skip
      | .accept push =>
        (fetch m f table r.key).bind fun reached =>
          let args := if reached then r.pages else []
          (drain m f (claimable x m) info args).map (Step.visit push)
  else some Step.skip

-- Preserve PageList boundaries. The callback is infallible inside
-- a decoded list. A later get, extract or rewrite can still fail.
structure Batch where
  chunks : List (List Nat)
  ids : List Nat

def iterate (x : World M) (m : Durability) (f : Family) (table : List Row)
    (info : Tracking) (hi : Nat) (last : Option Nat) : List Row → Option Batch
  | [] => some ⟨[], []⟩
  | r :: rs =>
    (step x m f table info hi last r).bind fun action =>
      match action with
      | .skip => iterate x m f table info hi last rs
      | .visit push pages =>
        (iterate x m f table info hi (some r.key.id) rs).map fun out =>
          ⟨pages :: out.chunks, if push then r.key.id :: out.ids else out.ids⟩

def scan (x : World M) (m : Durability) (info : Tracking)
    (data system : List Row) :=
  (argument x.window ((Pass.normal m).phase x.db.clock)).bind fun hi =>
    (iterate x m .data data info hi none data).bind fun d =>
      (iterate x m .system system info hi none system).map fun s => (d, s)

def results (both : Batch × Batch) :=
  (both.1.chunks.flatten ++ both.2.chunks.flatten, both.1.ids ++ both.2.ids)

-- The epilogue calls the very same durable extraction loop. It changes
-- the upper bound and uses the closure that sets freed_any. The page
-- argument to PageAllocator::free must be unchanged in either closure.
def after (x : World M) (purge : Nat) (info : Tracking) (rows : List Row) :=
  (argument x.window (.after purge)).bind fun hi =>
    (iterate x .immediate .data rows info hi none rows).map fun out =>
      (out.chunks.flatten, out.ids)

def Executed (x : World M) (m : Durability) (b : Flush) :=
  ∃ data system info, Tables x m b data system ∧
    (scan x m info data system).map results = some (b.extracted, b.processed)

-- Deferred data processing has no failure edge. Only its system
-- helper can stop early. Neither method marks work until both scans
-- have succeeded. Processed ids here are the calls to the tracker.
def RowPrefix (m : Durability) (d s : Batch) (xs : List Nat) :=
  ∃ before after,
    match m with
    | .immediate => d.chunks ++ s.chunks = before ++ after ∧ xs = before.flatten
    | .deferred => s.chunks = before ++ after ∧ xs = d.chunks.flatten ++ before.flatten

def Stopped (x : World M) (e : ReturnCode.Early) (b : Flush) :=
  match stage e with
  | .skipped => b.extracted = [] ∧ b.processed = []
  | .failed =>
    b.processed = [] ∧ ∃ data system info d s, Tables x e.mode b data system ∧
      scan x e.mode info data system = some (d, s) ∧ RowPrefix e.mode d s b.extracted
  | .finished => Executed x e.mode b

def Cut (x : World M) (e : ReturnCode.Early) (b : Flush) :=
  match stage e with
  | .skipped => b.extracted = [] ∧ b.processed = []
  | .failed =>
    b.processed = [] ∧ ∃ data system, Tables x e.mode b data system ∧
      let d := callbacks x e.mode .data data
      let s := callbacks x e.mode .system system
      (∃ rest, d ++ s = b.extracted ++ rest) ∧
      (e.mode = Durability.deferred → ∃ rest, b.extracted = d ++ rest)
  | .finished => Complete x e.mode b ∧ Coverage x e.mode b

def Law :=
  Carry ∧ Breaks ∧
  (∀ (e : ReturnCode.Early) p, e.possible p = true → seen e p = some (atScan e.mode (stage e))) ∧
  ∀ M (x : World M),
    (∀ m info data system,
      (scan x m info data system).map results =
        some (callbacks x m .data data ++ callbacks x m .system system,
          processed x m .data data ++ processed x m .system system)) ∧
    (∀ purge info rows, after x purge info rows =
      some (pages x.window purge rows, transactions x.window purge rows)) ∧
    (∀ m b, Executed x m b ↔ Complete x m b) ∧
    ∀ e b, Stopped x e b → Cut x e b

end MVCC.Isolation.Driver.Loops
