-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchMir
import BranchInputSpec
import ReaderSpec

namespace BranchReader
open Trusted.MirAst Trusted.MirSemantics Spec BranchInput Fields

def method (name : String) :=
  stringAppend
    "rust-path-v1::tree_store::btree_base::BranchAccessor::<'_, BorrowedPage<'_>>::"
    name

abbrev Result (fn : Nat) (name : String) :=
  Reader.Checked BranchMir.program BranchMir.tbProgramMeta fn (method name)

def keySlice (l r : Nat) :=
  Val.adtVal 1 (.tuple [
    .slicePtr ⟨some 1, UInt64.ofNat l, .isize⟩ (UInt64.ofNat (r - l))])

def sum (n : Nat) :=
  Val.optionVal (some (.scalar ⟨.i128, false, BitVec.ofNat 128 n⟩))

-- All queries share the same encoded receiver, wrapper and backing
-- page. The checksum is the word at this child index. It need not
-- authenticate the child for the reader to return it.
structure Reads (c : Config) (page used : Bytes) (ps : List Page)
    (ks : List Bytes) (ws bs : List AllocByte) : Prop where
  fields : BranchFields c page used ps ks
  keys : Result 5 "num_keys" (query page ws bs none) (word ks.length)
  children : Result 2 "count_children" (query page ws bs none)
    (word ps.length)
  key : ∀ i, i < ks.length →
    let k := boundary page c.keyWidth (branchTable ks.length)
      (branchKeyStart c ks.length)
    Result 3 "key" (query page ws bs (some i)) (keySlice (k i) (k (i + 1)))
  noSeparator : Result 3 "key" (query page ws bs (some ks.length))
    (.adtVal 0 (.tuple []))
  child : ∀ i, i ≤ ks.length → ∃ p, ps[i]? = some p ∧
    Result 1 "child_page" (query page ws bs (some i))
      (.adtVal 1 (.tuple [pageVal p]))
  checksum : ∀ i, i ≤ ks.length →
    Result 0 "child_checksum" (query page ws bs (some i))
      (sum (readNat 16 ((checksums used ks.length).drop (16 * i))))

-- Instantiate redb's generic Page with a borrowed byte slice. Construct
-- its representation and pass the encoded result of new to every reader.
def Law : Prop :=
  ∀ c s id ps ks used page, branch c s id ps ks used → s id = some page →
    (∀ p, p ∈ ps → p.valid) →
    page.length < 9223372036854775808 → PageInput.fits c.keyWidth →
    ∃ ws bs, encodeValV2 profileV2TargetEndian BranchMir.ty_0
        (.tuple [PageInput.view page]) = .ok ws ∧
      Result 4 "new" (input page ws c.keyWidth)
        (record ks.length c.keyWidth) ∧
      encodeValV2 profileV2TargetEndian BranchMir.ty_2
        (record ks.length c.keyWidth) = .ok bs ∧
      Reads c page used ps ks ws bs

end BranchReader
