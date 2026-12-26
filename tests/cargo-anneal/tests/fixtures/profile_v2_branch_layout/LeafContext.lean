-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafRecord
import LeafTypesEntry
import LeafExecSpec
import WriterSteps
import SharedMethod

namespace LeafContext
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)

structure Data where
  layout : Layout
  state : LeafBuild.State
  bs : List AllocByte

abbrev Data.page (d : Data) := d.state.page
abbrev Data.index (d : Data) := d.state.written
abbrev Data.count (d : Data) := d.layout.count
abbrev Data.budget (d : Data) := d.layout.keyBytes
abbrev Data.c (d : Data) := d.layout.config

-- Allow the backing bytes and stack temporaries to change between
-- field accesses. Only the final counter store changes the receiver.
structure Ready (d : Data) (s : StateTb) : Prop where
  stored : LeafRecord.Stored d.layout d.state d.bs
  found : findAllocation 2 s.mem.allocations = some ⟨2, 3, .mut, d.bs, true⟩
  tagged : tbLookupMemTag 2 32 s.memTags = some 2

structure Backing (d : Data) (s : StateTb) : Prop extends Ready d s where
  page : findAllocation 1 s.mem.allocations =
    some ⟨1, 0, .mut, storage d.page, true⟩

structure Live (s : StateTb) (x : Heap) (t : Nat) : Prop where
  valid : Valid s.mem x
  builder : (x.path 2).active t
  page : (x.path 1).active 2

variable {d : Data} {s : StateTb} {x y : Heap} {t : Nat}

theorem Live.extend (live : Live s x t) (ok : Valid s.mem y)
    (growth : Preserves x y) : Live s y t :=
  ⟨ok, growth.keep live.builder, growth.keep live.page⟩

theorem Ready.recordAlloc (h : Ready d s) : Found s.mem 2 72 :=
  ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans h.found,
    rfl, h.stored.length⟩

theorem Backing.pageAlloc (h : Backing d s) : Found s.mem 1 d.page.length :=
  ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans h.page, rfl, List.length_map _⟩

def loans (x : Heap) : SharedHeap.Loans :=
  ⟨x.tree, x.frame, x.next, fun i => (x.path i).active⟩

abbrev atFrame (s : StateTb) (c : Stack) (x : Heap) :=
  SharedFrame.atFrame s c (loans x)

noncomputable abbrev first (s : StateTb) (c : Stack) (x : Heap) :=
  SharedFrame.first s c (loans x)

end LeafContext
