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

/-- Read a redb u64 at the supplied offset. For a valid slice, a length
other than eight selects the abort outcome. -/
noncomputable def readKey (cm : CallerMemory) : Val → Option (Option (List UInt8))
  | .slicePtr p n =>
    if Nat.beq n.toNat 8 then
      match p.allocId with
      | none => none
      | some aid =>
        match findAllocation aid cm.allocations with
        | none => none
        | some a =>
          match initBytes? ((a.bytes.drop p.offsetBytes.toNat).take 8) with
          | none => none
          | some xs => some (some xs)
    else some none
  | _ => none

def rank (xs : List UInt8) : Nat :=
  xs.foldr (fun x n => x.toNat + 256 * n) 0

noncomputable def fromBytes (q : Query) : Option TerminalOut :=
  match q.args with
  | [v] =>
    match readKey q.callerMem v with
    | none => none
    | some none => some (.aborted q.callerMem)
    | some (some xs) =>
      some (.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (rank xs)⟩, q.callerMem⟩)
  | _ => none

noncomputable def compareKeys (q : Query) : Option TerminalOut :=
  match q.args with
  | [x, y] =>
    match readKey q.callerMem x, readKey q.callerMem y with
    | none, _ | _, none => none
    | some none, _ | _, some none => some (.aborted q.callerMem)
    | some (some xs), some (some ys) =>
      let o := if decide (Int.ofNat (rank xs) < Int.ofNat (rank ys)) then OrderingVal.less
        else if decide (Int.ofNat (rank xs) = Int.ofNat (rank ys)) then .equal
        else .greater
      some (.returned ⟨.ordering o, q.callerMem⟩)
  | _ => none

def correct (p : Program) (id : DefId) (name : String)
    (model : Query → Option TerminalOut) : Prop :=
  ∃ b, Trusted.MirSemantics.getElem? p.bodies id = some b ∧
    b.identity = name ∧
    ∀ q, ValidEntryArgsV2 b q →
      ∃ out, model q = some out ∧
        BehaviorV2 (entryProgForBody p id) q out ∧
        ¬ DivergesV2 (entryProgForBody p id) q ∧
        SatisfiesPostV2 (entryProgForBody p id) q (fun o => o = out)

/-- u64 always has an eight-byte representation. -/
def width (q : Query) : Option TerminalOut :=
  match q.args with
  | [] => some (.returned
      ⟨.optionVal (some (.scalar ⟨.isize, false, BitVec.ofNat 128 8⟩)), q.callerMem⟩)
  | _ => none

/-- A fixed-width separator borrows the entire left key. This preserves
its allocation, offset and width, even when the input slices overlap. -/
def borrowedLeft (q : Query) : Option TerminalOut :=
  match q.args with
  | [left, _] => some (.returned ⟨.adtVal 0 (.tuple [left]), q.callerMem⟩)
  | _ => none

def specs : SpecsV2 :=
  { property := fun p =>
    correct p 0 "rust-path-v1::<u64 as types::Key>::compare" compareKeys ∧
    correct p 1 "rust-path-v1::<u64 as types::Value>::from_bytes" fromBytes ∧
    correct p 2 "rust-path-v1::tree_store::btree_base::branch_separator::<u64>" borrowedLeft ∧
    correct p 3 "rust-path-v1::<u64 as types::Value>::fixed_width" width ∧
    correct p 4 "rust-path-v1::<u64 as types::Key>::separator" borrowedLeft }

end Spec
