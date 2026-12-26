-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CountRoots
import RawShape
import WriterSteps
import SharedMethod

namespace RawContext
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)

noncomputable abbrev api (root : Nat) := entryProgForBody program root

-- The receiver may change after the counter store. Keep the original
-- bytes for projecting back onto the caller's allocation list.
structure Data where
  kind : Kind
  page : Bytes
  bs : List AllocByte
  original : List AllocByte

-- Allow the backing bytes and stack temporaries to change between
-- field accesses. Only the final counter store changes the receiver.
structure Ready (d : Data) (s : StateTb) : Prop where
  stored : RawShape.Stored d.kind d.page d.bs
  found : findAllocation 2 s.mem.allocations = some ⟨2, 3, .mut, d.bs, true⟩
  tagged : tbLookupMemTag 2 d.kind.offset s.memTags = some 2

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

theorem Ready.recordAlloc (h : Ready d s) : Found s.mem 2 d.kind.size :=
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

end RawContext
