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

/-- Decoding a borrowed byte key returns the original slice with its
allocation, offset and length intact and leaves caller memory unchanged. -/
def fromBytes (q : Query) : Option TerminalOut :=
  match q.args with
  | [.slicePtr p n] => some (.returned ⟨.slicePtr p n, q.callerMem⟩)
  | _ => none

def specs : SpecsV2 :=
  { property := fun p =>
    ∃ b, Trusted.MirSemantics.getElem? p.bodies 0 = some b ∧
      b.identity = "rust-path-v1::<&[u8] as types::Value>::from_bytes" ∧
      ∀ q, ValidEntryArgsV2 b q →
        ∃ out, fromBytes q = some out ∧
          BehaviorV2 (entryProgForBody p 0) q out ∧
          ¬ DivergesV2 (entryProgForBody p 0) q ∧
          SatisfiesPostV2 (entryProgForBody p 0) q (fun o => o = out) }

end Spec
