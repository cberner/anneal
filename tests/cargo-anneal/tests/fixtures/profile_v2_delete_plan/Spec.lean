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
-- would otherwise change the result. Both outcomes preserve caller memory.
def outcome (cm : CallerMemory) (bytes : Nat) (ret : Val) : TerminalOut :=
  if bytes < 18446744073709551616 then .returned ⟨ret, cm⟩ else .aborted cm

def required (q : Query) : Option TerminalOut :=
  match q.args with
  | [.scalar n, .scalar payload, .optionVal key, .optionVal value] =>
    let bytes := size n.bits.toNat payload.bits.toNat key value
    some (outcome q.callerMem bytes
      (.scalar ⟨.isize, false, BitVec.ofNat 128 bytes⟩))
  | _ => none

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

-- The reduced receiver holds a page-size word. The accessor carries the
-- pair count and combined key/value bytes that survive the specified
-- removals. Both are read at the argument pointer, including any offset.
def pair : MirTy := .struct_ ⟨1987414035, 16, 3, [0, 8]⟩
  [.int .isize false, .int .isize false]

noncomputable def read (cm : CallerMemory) (ty : MirTy) : Val → Option Val
  | .ptr ⟨some id, off, _⟩ =>
    match loadIndirectV2 (entryMemoryWithCaller cm) ty ⟨id, off.toNat⟩ with
    | .ok x => x
    | .error _ => none
  | _ => none

def disposition : EnumTy :=
  ⟨1713722902, .isize, true, .scalar .i8 false, [0, 1, 2]⟩

def planValue (count : BitVec 128) (which : Nat) : Val :=
  .tuple [.scalar ⟨.isize, false, count⟩, .enumVal disposition which]

-- Tags 0, 1 and 2 denote deletion, merge and rebuild. An empty leaf
-- needs no space calculation. Otherwise include the checked header and
-- offsets, and rebuild on equality with the rounded-down threshold.
def result (cm : CallerMemory) (width : Option Val) (n a z : BitVec 128) :
    TerminalOut :=
  if n.toNat = 0 then .returned ⟨planValue n 0, cm⟩
  else
    let used := size n.toNat a.toNat width width
    outcome cm used (planValue n (if used < z.toNat / 3 then 1 else 2))

noncomputable def plan (width : Option Val) (q : Query) : Option TerminalOut :=
  match q.args with
  | [helper, access, _] =>
    match read q.callerMem pair access, read q.callerMem (.int .isize false) helper with
    | some (.tuple [.scalar n, .scalar a]), some (.scalar z) =>
      some (result q.callerMem width n.bits a.bits z.bits)
    | _, _ => none
  | _ => none

noncomputable def retained (q : Query) : Option TerminalOut :=
  match q.args with
  | [access, _] =>
    match read q.callerMem pair access with
    | some v => some (.returned ⟨v, q.callerMem⟩)
    | none => none
  | _ => none

def knownWidth : Option Val := some (.scalar ⟨.isize, false, BitVec.ofNat 128 8⟩)

def fixed (w : Option Val) (q : Query) : Option TerminalOut :=
  match q.args with
  | [] => some (.returned ⟨.optionVal w, q.callerMem⟩)
  | _ => none

def pageSize (q : Query) : Option TerminalOut :=
  match q.args with
  | [v] => some (.returned ⟨v, q.callerMem⟩)
  | _ => none

noncomputable def specs : SpecsV2 :=
  { property := fun p =>
    p.pointerWidthBits = 64 ∧
    exactResult p 0
      "rust-path-v1::tree_store::btree_mutator::MutateHelper::<'_, '_, &[u8], &[u8]>::plan_leaf_delete"
      (plan none) ∧
    exactResult p 1
      "rust-path-v1::tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u64>::plan_leaf_delete"
      (plan knownWidth) ∧
    exactResult p 2 "rust-path-v1::tree_store::btree_base::retained_after_removals" retained ∧
    exactResult p 3 "rust-path-v1::<&[u8] as types::Value>::fixed_width" (fixed none) ∧
    exactResult p 4
      "rust-path-v1::<usize as tree_store::btree_mutator::PageAllocator>::get_page_size"
      pageSize ∧
    exactResult p 5 "rust-path-v1::tree_store::btree_base::leaf_below_merge_threshold"
      (decision merge) ∧
    exactResult p 6 "rust-path-v1::<u64 as types::Value>::fixed_width" (fixed knownWidth) ∧
    exactResult p 7 "rust-path-v1::tree_store::btree_base::RawLeafBuilder::<'a>::required_bytes"
      required }

end Spec
