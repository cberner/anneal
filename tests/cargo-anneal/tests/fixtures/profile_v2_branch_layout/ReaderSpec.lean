-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FieldsSpec
import CountSpec

namespace Reader
open Trusted.MirAst Trusted.MirSemantics Spec

-- The receiver and its backing slice occupy the same two allocations
-- for each reader. The indexed methods take a second, by-value argument.
def query (page : Bytes) (bs : List AllocByte) (index : Option Nat) : Query :=
  let q := Count.receiver page bs
  match index with
  | none => q
  | some i => { q with args := [.ptr Count.ptr, word i] }

def Exact (p : Program) (mi : TbProgramMeta) (fn : Nat) (q : Query)
    (v : Val) : Prop :=
  let ep := entryProgForBody p fn
  let ret := TerminalOut.returned ⟨v, q.callerMem⟩
  WellFormedTbWith ep mi q ∧ ¬ DivergesTbWith ep mi q ∧
    BehaviorTbWith ep mi q ret ∧
    ∀ out, BehaviorTbWith ep mi q out → out = ret

-- The selected methods and their internal callees share one capture.
-- The proof of each result includes entry validity and the exact
-- terminal outcome. A failed slice, conversion or assertion cannot
-- produce that outcome.
structure Checked (p : Program) (mi : TbProgramMeta)
    (fn : Nat) (name : String) (q : Query) (v : Val) : Prop where
  admitted : ∃ b, Trusted.MirSemantics.getElem? p.bodies fn =
    some b ∧ b.identity = name ∧ BodyStaticAdmittedTb p b = true ∧
      ValidEntryArgsTb b q
  returns : Exact p mi fn q v

abbrev Result := Checked ReadMir.program ReadMir.tbProgramMeta

-- For an in-range row both tables and both payloads must agree with
-- the column boundaries. The pair returned by value_range contains
-- words, while entry_ranges carries two Rust ranges. The two slices
-- returned by entry point into the original page allocation.
structure Row (q : Query) (ks ke vs ve : Nat) : Prop where
  keyStart : Result 9
    "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::key_start" q
    (.optionVal (some (word ks)))
  keyEnd : Result 1
    "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::key_end" q
    (.optionVal (some (word ke)))
  valueStart : Result 8
    "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::value_start" q
    (.optionVal (some (word vs)))
  valueEnd : Result 2
    "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::value_end" q
    (.optionVal (some (word ve)))
  valueRange : Result 4
    "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::value_range" q
    (.adtVal 1 (.tuple [.tuple [word vs, word ve]]))
  ranges : Result 6
    "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::entry_ranges" q
    (.adtVal 1 (.tuple [.tuple [
      .range (UInt64.ofNat ks) (UInt64.ofNat ke),
      .range (UInt64.ofNat vs) (UInt64.ofNat ve)]]))
  entry : Result 5
    "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::entry" q
    (.adtVal 1 (.tuple [.tuple [
      .slicePtr ⟨some 1, UInt64.ofNat ks, .isize⟩ (UInt64.ofNat (ke - ks)),
      .slicePtr ⟨some 1, UInt64.ofNat vs, .isize⟩ (UInt64.ofNat (ve - vs))]]))

structure Leaf (c : Config) (page : Bytes) (rows : List Entry)
    (bs : List AllocByte) : Prop where
  fields : Fields.LeafFields c page rows
  keySection : Result 7
    "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::key_section_start"
    (query page bs none) (word (keyStart c rows.length))
  row : ∀ i, i < rows.length →
    let k := Fields.boundary page c.keyWidth 4 (keyStart c rows.length)
    let v := Fields.boundary page c.valueWidth (Fields.valueTable c rows.length)
      (Fields.valueStart c page rows.length)
    Row (query page bs (some i)) (k i) (k (i+1)) (v i) (v (i+1))

end Reader
