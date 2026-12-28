-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LookupSpec

namespace Point
open Spec Dispatch

-- The #160 offset contracts use the original allocation, count and
-- widths. Follow the accessor wrappers to check how they consume each
-- offset. An unchecked leaf key still requires a successful slice.
def LeafRead (a : Data) (i : Nat) (k : Bytes) (ks ke vs ve : Nat) :=
  let args := [a, Data.word i]
  Trace GetMir.body_40 args
    [.call 41 args (present (.word ks)), .call 30 args (present (.word ke))]
    (.bytes k) ∧
  Trace GetMir.body_25 args
    [.call 27 args (present (.word vs)), .call 28 args (present (.word ve))]
    (present (.fields [.word vs, .word ve]))

def OpenLeaf (c : Config) (page : Bytes) (xs : List Entry) :=
  let n := xs.length
  let a := leafArgs c page n
  let k := Fields.boundary page c.keyWidth 4 (keyStart c n)
  let v := Fields.boundary page c.valueWidth (Fields.valueTable c n)
    (Fields.valueStart c page n)
  Trace GetMir.body_14 [.page page, widthValue c.keyWidth, widthValue c.valueWidth]
    [] a ∧
  Trace GetMir.body_29 [a] [] (.word n) ∧
  ∀ i (hi : i < n),
    Fields.Slice page (v i) (v (i + 1)) (xs[i]'hi).2 ∧
    LeafRead a i (xs[i]'hi).1 (k i) (k (i + 1)) (v i) (v (i + 1))

def BranchKey (a : Data) (r : Snapshot) (n i lo hi : Nat) (k : Bytes) :=
  let args := [a, Data.word i]
  Trace GetMir.body_43 args
    [.call 42 [a] (.word n), .call 48 args (.word lo),
     .call 49 args (present (.word hi)), memory r]
    (present (.bytes k))

-- The child decoder masks out the index bits that a higher page
-- order makes redundant. Use the same body on both profiles.
def ChildDecoder :=
  GetMir.body_45 = GetSeq.body_45 ∧ GetMir.body_46 = GetSeq.body_46 ∧
  Trace GetMir.body_45 [] [] (.word 8) ∧
  ∀ p : Page, p.valid → Trace GetMir.body_46 [.bytes p.encode] [] (number p)

def BranchChild (a : Data) (r : Snapshot) (n i : Nat) (p : Page) :=
  let count := Event.call 50 [a] (.word (n + 1))
  let size := Event.call 45 [] (.word 8)
  Trace GetMir.body_44 [a, .word i]
    [count, count, size, memory r, size,
      .call 46 [.bytes p.encode] (number p)]
    (present (number p))

def OpenBranch (c : Config) (r : Snapshot) (children : List Page)
    (ks : List Bytes) :=
  let n := ks.length
  let a := branchArgs c r.page r.image n
  let key := Fields.boundary r.image c.keyWidth (Fields.branchTable n)
    (Fields.branchKeyStart c n)
  Trace GetMir.body_32 [r.handle, widthValue c.keyWidth] [memory r] a ∧
  Trace GetMir.body_42 [a] [] (.word n) ∧
  Trace GetMir.body_50 [a] [.call 42 [a] (.word n)] (.word (n + 1)) ∧
  (∀ i (hi : i < n), BranchKey a r n i (key i) (key (i + 1)) (ks[i]'hi)) ∧
  ∀ i, i ≤ n → ∃ p, children[i]? = some p ∧ BranchChild a r n i p

def Accessors : Prop :=
  (∀ c page xs, Fields.LeafFields c page xs → OpenLeaf c page xs) ∧
  (∀ c r used ps ks, Fields.BranchFields c r.image used ps ks →
    OpenBranch c r ps ks) ∧
  Trace GetMir.body_45 [] [] (.word 8) ∧
  Trace GetMir.body_13 [] [] absent ∧
  Trace GetMir.body_17 [] [] (present (.word 8))

end Point
