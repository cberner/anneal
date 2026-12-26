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

-- Pinned x86_64 layout. One stores its index at byte 8. Many owns a
-- Vec<usize> at byte 0, with the unused capacity value u64::MAX marking One.
def layout : AdtEnumLayout :=
  { id := 871576213, size := 24, alignLog2 := 3,
    discrWidth := .isize, discrSigned := true, discriminants := [0, 1],
    tagOffset := 0, tagWidth := .i64, tagSigned := false,
    tagValidStart := 18446744073709551615, tagValidEnd := 9223372036854775807,
    encoding := .niche 1 0 0 18446744073709551615 }

def pairs : MirTy :=
  .adtEnum layout
    [.struct_ ⟨3853038211, 24, 3, [8]⟩ [.int .isize false],
     .struct_ ⟨2824719081, 24, 3, [0]⟩ [.vec (.int .isize false)]]

-- A single index deletes one pair regardless of its value. A batch
-- deletes as many pairs as its length, including zero for an empty batch.
def count : Val → Option Nat
  | .adtVal 0 (.tuple [_]) => some 1
  | .adtVal 1 (.tuple [.vec _ _ len]) => some len.toNat
  | _ => none

def result (cm : CallerMemory) (n : Nat) : TerminalOut :=
  .returned ⟨.scalar ⟨.isize, false, BitVec.ofNat 128 n⟩, cm⟩

noncomputable def model (q : Query) : Option TerminalOut :=
  match q.args with
  | [.ptr ⟨some aid, off, .isize⟩] =>
    match loadIndirectV2 (entryMemoryWithCaller q.callerMem) pairs ⟨aid, off.toNat⟩ with
    | .ok (some v) => (count v).map (result q.callerMem)
    | _ => none
  | _ => none

-- Every valid receiver must decode. The exact return preserves the
-- caller's memory, including both the header and any vector storage.
def specs : SpecsV2 :=
  { property := fun p =>
      p.pointerWidthBits = 64 ∧
      ∃ b, Trusted.MirSemantics.getElem? p.bodies 0 = some b ∧
        b.identity = "rust-path-v1::tree_store::btree_mutator::DeletedPairs::len" ∧
        (∀ q, ValidEntryArgsV2 b q →
          ∃ out, model q = some out ∧
            BehaviorV2 (entryProgForBody p 0) q out ∧
            ¬ DivergesV2 (entryProgForBody p 0) q ∧
            SatisfiesPostV2 (entryProgForBody p 0) q (fun o => o = out)) }

end Spec
