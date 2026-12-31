-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-assumes the pinned scan projection preserves values and control flow.
-- anneal-assumes the auxiliary extractor resolves fields and call identities.
-- anneal-assumes keys and bounds have the stated lawful encodings and sizes.
-- anneal-assumes a stable root and one pinned snapshot for both directions.
-- anneal-assumes ancestor pages stay live during traversal and leaf crossings.
-- anneal-assumes advancing a cursor preserves the leases of returned guards.
-- anneal-assumes resolver outcomes match the stated store or storage failure.
-- anneal-assumes successful allocation and growth of path and bound vectors.
-- anneal-assumes core and alloc calls have the effects in ScanBlockSpec.
-- anneal-assumes clones, loans and drops preserve values and do not overflow.
-- anneal-assumes no extra observable retag, release or cleanup effects.
-- anneal-assumes exclusive replacement drops at the original field address.
-- anneal-assumes drop effects depend on the handle and store, never its slot.

prelude
import ScanReadSpec
import PointSpec
import ScanProgramSpec

namespace Scan
open Spec Trusted.MirSemantics

-- The fixture driver emits ScanMir from the original no_std redb crate
-- at c64caaa41b960e0daa5bb3e06e91f88387c39dda, using rustc
-- f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1 on x86_64-unknown-linux-gnu.
-- The Anneal unit covers the layout fixture. The scan proof checks the
-- additional Runtime(PostCleanup) projection for the range closure
-- against both native programs.
-- Cursor peeks and the multimap layouts are projection-only. Resolve
-- fixed_width separately for K and V there. For the native layouts the
-- two types coincide and the two operands have the same value.
-- Site classification, local types, drop effects and the provenance of
-- the staged inputs remain review obligations. The additional judgments
-- concern values and control flow, without extending the layout unit's
-- Rust memory-safety claim to the entire cursor.
--
-- Each specialization has 57 reachable instances. Share the transition
-- proofs for the 50 bodies only where all projected blocks agree.
def Shared (instances : List Instance) :=
  instances.length = 57 ∧
    instances.map Instance.arguments = instances.map (fun v => Mir.arity v.method) ∧
    instances.map Instance.blocks = instances.map (fun v => Mir.code v.method)

def Named (instances : List Instance) (i : Nat) (m : Method) (name : String) :=
  ∃ v, instances[i]? = some v ∧ v.name = name ∧ v.method = m ∧
    v.blocks = Mir.code m ∧ v.arguments = Mir.arity m

def Subjects : Prop :=
  Shared Mir.words ∧ Shared Mir.slices ∧
  Mir.words.map Instance.method = Mir.slices.map Instance.method ∧
  Named Mir.words 55 .peekNext
    "tree_store::btree_cursor::Cursor::<u64, u64>::peek_next" ∧
  Named Mir.words 56 .peekPrev
    "tree_store::btree_cursor::Cursor::<u64, u64>::peek_prev" ∧
  Named Mir.words 50 .rangeBounds "tree_store::btree::Btree::<u64, u64>::range_bounds" ∧
  Named Mir.words 43 .seek "tree_store::btree_cursor::Cursor::<u64, u64>::seek_to" ∧
  Named Mir.words 2 .inner
    "tree_store::btree_cursor_range::BtreeCursorRange::<u64, u64>::next_from_inner" ∧
  Named Mir.words 49 .next
    "<tree_store::btree_cursor_range::BtreeCursorRange<u64, u64> as core::iter::Iterator>::next" ∧
  Named Mir.words 8 .ranges "tree_store::btree_base::LeafAccessor::<'_>::entry_ranges" ∧
  Named Mir.words 7 .guard "tree_store::btree_iters::EntryGuard::<u64, u64>::new" ∧
  Named Mir.words 37 .keyBytes "tree_store::btree_iters::EntryGuard::<u64, u64>::key_bytes" ∧
  Named Mir.words 0 .nextBack
    "<tree_store::btree_cursor_range::BtreeCursorRange<u64, u64> as core::iter::DoubleEndedIterator>::next_back" ∧
  Named Mir.slices 55 .peekNext
    "tree_store::btree_cursor::Cursor::<&[u8], &[u8]>::peek_next" ∧
  Named Mir.slices 56 .peekPrev
    "tree_store::btree_cursor::Cursor::<&[u8], &[u8]>::peek_prev" ∧
  Named Mir.slices 50 .rangeBounds
    "tree_store::btree::Btree::<&[u8], &[u8]>::range_bounds" ∧
  Named Mir.slices 43 .seek "tree_store::btree_cursor::Cursor::<&[u8], &[u8]>::seek_to" ∧
  Named Mir.slices 2 .inner
    "tree_store::btree_cursor_range::BtreeCursorRange::<&[u8], &[u8]>::next_from_inner" ∧
  Named Mir.slices 49 .next
    "<tree_store::btree_cursor_range::BtreeCursorRange<&[u8], &[u8]> as core::iter::Iterator>::next" ∧
  Named Mir.slices 8 .ranges "tree_store::btree_base::LeafAccessor::<'_>::entry_ranges" ∧
  Named Mir.slices 7 .guard
    "tree_store::btree_iters::EntryGuard::<&[u8], &[u8]>::new" ∧
  Named Mir.slices 37 .keyBytes
    "tree_store::btree_iters::EntryGuard::<&[u8], &[u8]>::key_bytes" ∧
  Named Mir.slices 0 .nextBack
    "<tree_store::btree_cursor_range::BtreeCursorRange<&[u8], &[u8]> as core::iter::DoubleEndedIterator>::next_back"

-- Primitive contracts for applying these value traces to Rust follow.
--
-- * A successful resolver fetch pins the requested page in a stable
--   snapshot. Memory, identity, equality, page hints and clones refer to
--   those same bytes throughout the scan and the returned guard's life.
--   A denied fetch produces a storage error. The projection records its
--   page and propagation, abstracting away the backend-specific payload.
-- * Accessor constructors, counts, child reads and individual column
--   boundaries have the field semantics in ScanBlockSpec and ScanRunSpec.
--   Fields checks the physical slices. The two search calls require
--   each captured Point trace in addition to its position in the
--   model. The combined receipt establishes both sets of laws.
-- * Key comparison and widths follow the selected codec. Rust inputs
--   have valid encodings, references and moves. Allocation, including
--   path growth, succeeds. Handle cloning cannot overflow. Retagging,
--   drops and deallocation have no further observable effect here.
--   Core and alloc operations have the primitive effects in ScanBlockSpec.
--
-- The claims cover a missing root and every Snapshot with Legal bounds.
-- The step proof also works in the larger mathematical model where the
-- key comparator is total on byte lists. All cursor and range methods
-- reached by these calls execute their own projected blocks.
def Client (c : Config) (cmp : Compare) (q : Queries) :=
  ∀ store allow, Laws ⟨c, store, cmp, q, allow⟩

def probes (fixed : Bool) (c : Config) (cmp : Compare) : Queries :=
  ⟨Point.Leaf fixed c cmp, Point.Branch fixed c cmp⟩

def Family (fixed : Bool) (c : Config) (cmp : Compare) :=
  KeyOrder c cmp ∧ Routing c cmp (probes fixed c cmp) ∧
  Client c cmp (probes fixed c cmp) ∧ Routing c cmp (model cmp) ∧
  Client c cmp (model cmp) ∧ (∀ q, Routing c cmp q → Client c cmp q)

def words (c : Config) := wordKeys { c with valueWidth := some 8 }

noncomputable def slices (c : Config) :=
  byteKeys { c with keyWidth := none, valueWidth := none }

-- Check all accessors and comparison implementations behind the
-- cursor probes against the complete point-search programs.
def scanSlots : List Nat :=
  [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 99, 100,
   101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 117, 123,
   124, 125, 126, 127, 128, 114, 129, 130, 118, 131, 115, 132,
   133, 134, 116, 156, 157, 144, 169, 170, 120, 121, 122, 158,
   179, 180, 119, 187, 188, 189]

def scanReaders :=
  Dispatch.Embedded scanSlots []
    GetSeq.program RangeSeq.program ∧
  Dispatch.Embedded scanSlots []
    GetMir.program RangeMir.program

def Claim : Prop :=
  ((Subjects ∧ ∀ tb, Read.Linked tb) ∧ Read.Law) ∧ (NativeView.Both ∧ scanReaders) ∧
  (∀ fixed c cmp, Point.Types fixed c → KeyOrder c cmp → Family fixed c cmp) ∧
  (∀ c, Family true (words c) compareWords) ∧
  (∀ c, Family false (slices c) compareBytes)

-- Preserve the whole original property, including both trusted captures
-- of Position and the map, codec, ordering, and endpoint laws.
noncomputable def specs : SpecsV2 :=
  { Point.specs with property := fun p => Point.specs.property p ∧ Claim }

end Scan
