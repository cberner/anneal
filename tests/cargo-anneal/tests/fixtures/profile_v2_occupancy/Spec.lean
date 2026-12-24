-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirAst
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

-- The size model counts bytes in unbounded naturals. A variable-width
-- column has one four-byte end offset for each entry. The payload already
-- includes the bytes of both columns, even for fixed-width entries.
def offsets (n : Nat) (fixed : Option Val) : Nat :=
  if fixed.isSome then 0 else n * 4

def size (n payload : Nat) (key value : Option Val) : Nat :=
  4 + offsets n key + offsets n value + payload

-- On this 64-bit target overflow aborts, even if a later comparison
-- would otherwise rule out a split. Both outcomes preserve caller memory.
def outcome (cm : CallerMemory) (bytes : Nat) (ret : Val) : TerminalOut :=
  if bytes < 18446744073709551616 then .returned ⟨ret, cm⟩ else .aborted cm

def required (q : Query) : Option TerminalOut :=
  match q.args with
  | [.scalar n, .scalar payload, .optionVal key, .optionVal value] =>
    let bytes := size n.bits.toNat payload.bits.toNat key value
    some (outcome q.callerMem bytes
      (.scalar ⟨.isize, false, BitVec.ofNat 128 bytes⟩))
  | _ => none

-- A leaf must fit both the page and the 16-bit entry count. A single
-- oversized entry stays in one leaf. Merging uses a strict comparison
-- with the rounded-down one-third threshold.
def fits (n bytes page : Nat) : Bool :=
  decide (bytes ≤ page) && decide (n < 65536)

def split (n bytes page : Nat) : Bool :=
  !fits n bytes page && decide (1 < n)

def merge (_n bytes page : Nat) : Bool :=
  decide (bytes < page / 3)

def decision (rule : Nat → Nat → Nat → Bool) (q : Query) : Option TerminalOut :=
  match q.args with
  | [.scalar n, .scalar payload, .optionVal key, .optionVal value, .scalar page] =>
    let bytes := size n.bits.toNat payload.bits.toNat key value
    some (outcome q.callerMem bytes (.bool (rule n.bits.toNat bytes page.bits.toNat)))
  | _ => none

-- Check the identities as well as the body indices. Every valid input
-- must match the model and have exactly its specified terminal behavior.
def exactResult (p : Program) (id : DefId) (name : String)
    (model : Query → Option TerminalOut) : Prop :=
  ∃ body, Trusted.MirSemantics.getElem? p.bodies id = some body ∧
    body.identity = name ∧
    ∀ q, ValidEntryArgsV2 body q →
      ∃ out, model q = some out ∧
        BehaviorV2 (entryProgForBody p id) q out ∧
        ¬ DivergesV2 (entryProgForBody p id) q ∧
        SatisfiesPostV2 (entryProgForBody p id) q (fun o => o = out)

def specs : SpecsV2 :=
  { property := fun p =>
      p.pointerWidthBits = 64 ∧
      exactResult p 0 "rust-path-v1::tree_store::btree_base::leaf_split_required"
        (decision split) ∧
      exactResult p 1 "rust-path-v1::tree_store::btree_base::leaf_fits_one_page"
        (decision fits) ∧
      exactResult p 2
        "rust-path-v1::tree_store::btree_base::leaf_below_merge_threshold"
        (decision merge) ∧
      exactResult p 3
        "rust-path-v1::tree_store::btree_base::RawLeafBuilder::<'a>::required_bytes"
        required }

end Spec
