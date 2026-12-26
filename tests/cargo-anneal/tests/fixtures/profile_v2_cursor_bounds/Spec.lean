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

/-- In the position enum, 0 and 1 are start and end. A key can be
immediately before the gap (3) or immediately after it (2). -/
def gap (upper : Bool) (q : Query) : Option TerminalOut :=
  match q.args with
  | [.adtVal 0 (.tuple [key])] =>
    some (.returned ⟨.adtVal (if upper then 3 else 2) (.tuple [key]), q.callerMem⟩)
  | [.adtVal 1 (.tuple [key])] =>
    some (.returned ⟨.adtVal (if upper then 2 else 3) (.tuple [key]), q.callerMem⟩)
  | [.adtVal 2 (.tuple [])] =>
    some (.returned ⟨.adtVal (if upper then 1 else 0) (.tuple []), q.callerMem⟩)
  | _ => none

def correct (p : Program) (id : DefId) (name : String) (upper : Bool) : Prop :=
  ∃ body, Trusted.MirSemantics.getElem? p.bodies id = some body ∧
    body.identity = name ∧
    ∀ q, ValidEntryArgsV2 body q →
      ∃ out, gap upper q = some out ∧
        BehaviorV2 (entryProgForBody p id) q out ∧
        ¬ DivergesV2 (entryProgForBody p id) q ∧
        SatisfiesPostV2 (entryProgForBody p id) q (fun o => o = out)

def specs : SpecsV2 :=
  { property := fun p =>
      p.pointerWidthBits = 64 ∧
      correct p 0 "rust-path-v1::tree_store::btree_cursor::Position::<'a>::from_lower_bound" false ∧
      correct p 1 "rust-path-v1::tree_store::btree_cursor::Position::<'a>::from_upper_bound" true }

end Spec
