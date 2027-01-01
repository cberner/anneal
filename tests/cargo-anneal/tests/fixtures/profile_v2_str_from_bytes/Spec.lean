-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- The caller's byte that `p` points to. -/
noncomputable def byteAt (cm : CallerMemory) (p : PtrVal) : Option UInt8 :=
  match p.allocId with
  | none => none
  | some id =>
    match findAllocation id cm.allocations with
    | none => none
    | some a =>
      match Trusted.MirSemantics.getElem? a.bytes p.offsetBytes.toNat with
      | some (.init b _) => some b
      | _ => none

/-- `text` returns the byte as a `str` if it is less than 0x80. -/
def specs : SpecsV2 :=
  { safety := fun _ _ => True
    property := fun prog =>
      ∃ body, Trusted.MirSemantics.getElem? prog.bodies 0 = some body ∧
        body.identity = "rust-path-v1::text" ∧
        ∀ q, ValidEntryArgsV2 body q →
          ∃ p b, q.args = [.ptr p] ∧ byteAt q.callerMem p = some b ∧
            BehaviorV2 (entryProgForBody prog 0) q (.returned
              ⟨.optionVal (if Nat.blt b.toNat 0x80 then some (.slicePtr p 1)
                else none), q.callerMem⟩) }

end Spec
