-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeFlowSpec

namespace TreeFlow.Cut
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

def Rebuild (a : Cut) :=
  Trace body_101 [helper a.c, a.rd, .word a.kept, a.ix]
    [.call Site.keyWidth [] (width a.c.keyWidth), .call Site.valueWidth [] (width a.c.valueWidth),
     newLeaf a.c a.kept, .call Site.exceptIndexes [leafBuilder, a.rd, a.ix] unit,
     .call Site.buildLeaf [leafBuilder] (success (writable a.q)),
     .call Site.builtNumber [writable a.q] (num a.q)] (success (num a.q))

def Planned (a : Cut) :=
  let args := [helper a.c, a.rd, a.ix]
  let retain := retained a.kept a.bytes
  Trace body_99 args
    (.call Site.retained [a.rd, a.ix] retain ::
      if a.kept = 0 then [] else
        [.call Site.keyWidth [] (width a.c.keyWidth), .call Site.valueWidth [] (width a.c.valueWidth),
         .call Site.pageSize [allocator a.c] (.word a.c.pageSize),
         .call Site.below (budget a.c a.kept a.bytes ++ [.word a.c.pageSize])
           (below a.c a.kept a.bytes)]) (a.result a.choice)

def bulkChange (a : Cut) : List Event :=
  let buf := Data.page a.page
  let receiver := Data.fields [buf, width a.c.keyWidth, width a.c.valueWidth]
  [a.prepare, .call Site.memoryMut [writable a.p] buf, .call Site.keyWidth [] (width a.c.keyWidth),
   .call Site.valueWidth [] (width a.c.valueWidth),
   .call Site.leafMut [buf, width a.c.keyWidth, width a.c.valueWidth] receiver,
   .call Site.removeIndices [receiver, a.ix] unit]

def bulkMove (a : Cut) : Disposition → List Event
  | .delete => []
  | .merge => [a.shared, .call Site.copyIndices [a.ix] a.ix]
  | .rebuild => [a.rebuild]

def decision (a : Cut) (allow own : Bool) (d : Disposition) : List Event :=
  if allow then a.permission own :: (if own then [compare d] else []) else []

def bulkEvents (a : Cut) (allow own : Bool) (d : Disposition) :=
  opened a.c a.p a.page ++
  [.call Site.pairCount [a.rd] (.word a.n), a.decideCall d, a.readNumber] ++
  a.decision allow own d ++
  if fast allow own d then a.bulkChange
  else a.bulkMove d ++ [released a.c a.p]

def Bulk (a : Cut) (allow own : Bool) (d : Disposition) :=
  Trace body_5 [helper a.c, a.old, a.ix, boolean allow]
    (a.bulkEvents allow own d)
    (success (a.completed (many a.ids) allow own d))

def Execution (a : Cut) :=
  a.Planned ∧ (∀ allow own, a.Bulk allow own a.choice) ∧
  (a.choice = .rebuild → a.Rebuild) ∧
  Trace body_68 [helper a.c, num a.p]
    [.call Site.releaseIf [allocator a.c, num a.p, tracking, .token 5] unit] unit

end TreeFlow.Cut
