-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-assumes a 64-bit successful projection of the auxiliary read bodies.
-- anneal-assumes the original executable, projections and pinned sources agree.
-- anneal-assumes copy, move, retag, reference and drop effects preserve values.
-- anneal-assumes well-formed page layouts, order and a correct root and count.
-- anneal-assumes lawful comparison of encoded keys with no encoding collisions.
-- anneal-assumes little-endian u64 or identical byte slices in the captures.
-- anneal-assumes the resolver supplies a requested snapshot or reported error.
-- anneal-assumes child pointers and page numbers name the same immutable pages.
-- anneal-assumes clones retain the same allocation, contents and byte range.
-- anneal-assumes each last owner releases its lease only after the last read.
-- anneal-assumes valid Rust loans, bounded counts and no concurrent change.
-- anneal-assumes no panic or failure beyond the storage errors in the model.

prelude
import LookupFieldsSpec
import OffsetSpec
import SeparatorSpec

namespace Point
open Spec Trusted.MirSemantics

-- A shortened separator need not occur in either leaf. Searching for
-- the separator itself must still choose the child just to its left.
def Shortened : Prop :=
  ∀ a b, compareBytes a b = .less →
    let k := byteSeparator none a b
    ∀ c l r ks js, Partition (byteKeys c) l ks →
    Partition (byteKeys c) r js → live (l ++ r) →
    (∀ x, x ∈ contents l → x.1 = a ∨ compareBytes x.1 a = .less) →
    (∀ y, y ∈ contents r → b = y.1 ∨ compareBytes b y.1 = .less) →
    ∀ p page used,
    Fields.BranchFields (byteKeys c) page used
      ((l ++ r).map View.root) (ks ++ k :: js) →
    ∃ v, (l ++ r)[ks.length]? = some v ∧
      Branch false (byteKeys c) compareBytes p page (ks ++ k :: js)
        k ks.length true v.root ∧
      lookup k (contents (l ++ r)) = v.get k

-- GetMir captures both specializations from the same pinned sources
-- as ByteMir. Dispatch projects executed MIR blocks to branch decisions,
-- arithmetic, calls, reads and drops. This claim concerns the map and
-- the returned bytes. It does not establish UB freedom of GetMir.
--
-- The abstract comparison events assume a lawful Key, and encoding
-- and decoding assume the identical slice or little-endian u64 codec.
-- For a valid Fields layout, the offset proofs follow both fixed-size
-- arithmetic and the checked u32 reads from the offset table. The page
-- store must supply the stated root snapshot, resolve a child to the
-- same store or signal the stated error, and pin each cloned page while
-- held. A last drop may release the page. Unreachable external calls
-- in GetMir (e.g. mutable page memory) have no such role in a read.
def Production : Prop :=
  Code ∧ (Accessors ∧ Offsets ∧ Comparators ∧ ChildDecoder) ∧ Shortened ∧
  (∀ fixed c cmp, Types fixed c → KeyOrder c cmp → Lookup fixed c cmp) ∧
  (∀ c : Config, Lookup true (wordKeys { c with valueWidth := some 8 }) compareWords) ∧
  (∀ c : Config, Lookup false
    (byteKeys { c with keyWidth := none, valueWidth := none }) compareBytes)

-- Tie the service events in get to the very implementations covered
-- by CodecLaw, WordLaw and the primary exact-outcome specifications.
-- Only the two from_bytes calls in the comparator change callee id.
def SharedBodies (p : Trusted.MirAst.Program) :=
  p.bodies[3]? = some GetSeq.body_45 ∧
  p.bodies[5]? = some GetSeq.body_46 ∧
  p.bodies[8]? = some GetSeq.body_21 ∧
  p.bodies[6]? = some
    (Dispatch.renumber (fun i => if i = 21 then 8 else i) GetSeq.body_38)

noncomputable def specs : SpecsV2 :=
  { Separator.specs with property := fun p =>
      Separator.specs.property p ∧ SharedBodies p ∧ Production }

end Point
