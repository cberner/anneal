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

/-- The release constructor preserves the borrowed page and width options.
The upper bound for lookup is a little-endian pair count at page[2..4].
Short pages abort when taking this subslice. -/
noncomputable def model (q : Query) : Option TerminalOut :=
  match q.args with
  | [.slicePtr p n, k, v] =>
    if Nat.ble 4 n.toNat then do
      let id ← p.allocId
      let a ← findAllocation id q.callerMem.allocations
      let xs ← initBytes? ((a.bytes.drop (p.offsetBytes.toNat + 2)).take 2)
      let count := xs.foldr (fun b x => b.toNat + 256 * x) 0
      return .returned ⟨.tuple [.slicePtr p n, k, v,
        .scalar ⟨.isize, false, BitVec.ofNat 128 count⟩], q.callerMem⟩
    else some (.aborted q.callerMem)
  | _ => none

def specs : SpecsV2 :=
  { property := fun p =>
    ∃ b, Trusted.MirSemantics.getElem? p.bodies 0 = some b ∧
      b.identity = "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::new" ∧
      ∀ q, ValidEntryArgsV2 b q →
        ∃ out, model q = some out ∧
          BehaviorV2 (entryProgForBody p 0) q out ∧
          ¬ DivergesV2 (entryProgForBody p 0) q ∧
          SatisfiesPostV2 (entryProgForBody p 0) q (fun o => o = out) }

end Spec
