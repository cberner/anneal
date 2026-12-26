-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CompactSpec
import WriterWithin
import WriterSpillValues
import SharedSeed
import SharedFinish
import WriterLive

namespace Compact
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EraseMir PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open WriterEntry (byte slice)

abbrev body : Site → Body
  | .hole => body_17
  | .tail => body_18

noncomputable abbrev api (c : Site) := entryProgForBody program (fn c)

def loans (x : Heap) : SharedHeap.Loans :=
  ⟨x.tree, x.frame, x.next, fun i => (x.path i).active⟩

abbrev tags := [tag 4, tag 5, tag 6, TbTagVal.none]

noncomputable abbrev first (c : Site) (a : Input) (s : StateTb) (x : Heap) :=
  SharedFrame.first s {id := 1} (loans x) (fn c) (body c)
    (query c a).args tags

noncomputable abbrev run (c : Site) (post : TerminalOut → Prop)
    (s : StateTb) (x : Heap) (bb stmt : Nat) (ls : Slots) (ts : TbTrace.Tags) :=
  Runs (api c) tbProgramMeta post
    (SharedFrame.atFrame s {id := 1} (loans x) (fn c) bb stmt ls ts)

def result (c : Site) (a : Input) (o : TerminalOut) :=
  o = .returned ⟨.unit, output c a⟩

abbrev locks : List (Nat × Nat) := [(1, 4), (2, 5), (3, 6)]

-- All three arguments are protected. Only the page is reborrowed.
structure Running (a : Input) (page : Bytes) (src dst : Nat)
    (s : StateTb) (x : Heap) : Prop where
  caller : s.callerMem = memory a.page a.src a.dst
  allocs : s.mem.allocations = (memory page src dst).allocations
  clean : s.memTags = []
  valid : Valid s.mem x
  frames : x.tree.frames = [⟨1, locks⟩]
  pageRoot : (x.path 1).writer 4
  source : (x.path 2).tip = 5
  dest : (x.path 3).tip = 6

variable {a : Input} {page : Bytes} {src dst : Nat} {s : StateTb} {x y : Heap}

theorem Running.extend (h : Running a page src dst s x)
    (ok : Valid s.mem y) (more : Preserves x y) :
    Running a page src dst s y :=
  { h with valid := ok, frames := more.stack.trans h.frames
           pageRoot := more.writer _ _ h.pageRoot
           source := (more.tip _).trans h.source
           dest := (more.tip _).trans h.dest }

theorem Running.backing (h : Running a page src dst s x) :
    findAllocation 1 s.mem.allocations =
      some ⟨1, 0, .mut, storage page, true⟩ := by rw [h.allocs]; rfl

theorem Running.left (h : Running a page src dst s x) :
    findAllocation 2 s.mem.allocations = some (cell 2 src) := by
  rw [h.allocs]
  rfl

theorem Running.right (h : Running a page src dst s x) :
    findAllocation 3 s.mem.allocations = some (cell 3 dst) := by
  rw [h.allocs]
  rfl

end Compact
