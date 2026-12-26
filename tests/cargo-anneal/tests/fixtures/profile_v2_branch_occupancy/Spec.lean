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

-- The header takes eight bytes. Each of the n + 1 child pointers has an
-- eight-byte page number and a 16-byte checksum. Only variable-width keys
-- need the extra array of four-byte end offsets.
def size (n payload : Nat) (width : Option Val) : Nat :=
  payload + (8 + 24 * (n + 1) + if width.isSome then 0 else 4 * n)

-- Give both the checked arithmetic and the serialized-size dependency
-- exact outcomes for every valid query, including the caller's memory.
def result (cm : CallerMemory) (bytes : Nat) : TerminalOut :=
  if bytes < 18446744073709551616 then
    .returned ⟨.scalar ⟨.isize, false, BitVec.ofNat 128 bytes⟩, cm⟩
  else
    .aborted cm

def required (q : Query) : Option TerminalOut :=
  match q.args with
  | [.scalar n, .scalar payload, .optionVal width] =>
    some (result q.callerMem (size n.bits.toNat payload.bits.toNat width))
  | _ => none

def serialized (q : Query) : Option TerminalOut :=
  match q.args with
  | [] => some (result q.callerMem 8)
  | _ => none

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
      exactResult p 0
        "rust-path-v1::tree_store::btree_base::RawBranchBuilder::<'b>::required_bytes"
        required ∧
      exactResult p 1
        "rust-path-v1::tree_store::page_store::base::PageNumber::serialized_size"
        serialized }

end Spec
