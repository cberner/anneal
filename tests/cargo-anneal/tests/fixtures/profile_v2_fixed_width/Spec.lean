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

/-- `n ^ (n >> k)` on the bits of an unsigned integer. -/
def xorshift (n k : Nat) : Nat := Nat.xor n (Nat.shiftRight n k)

/-- xxh3's avalanche step on the bits of a `u64`. -/
def avalanche (n : Nat) : Nat :=
  xorshift (xorshift n 37 * 0x165667919E3779F9 % 2 ^ 64) 32

/-- `xxh3_avalanche` returns the `u64` whose bits are `avalanche` of its
argument's bits, and leaves the caller's memory as it was. -/
def property (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    body.identity = "rust-path-v1::xxh3_avalanche" ∧
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∀ x : BitVec 128, q.args = [.scalar ⟨.i64, false, x⟩] →
        BehaviorV2 (entryProgForBody p 0) q
          (.returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (avalanche x.toNat)⟩,
            q.callerMem⟩)

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
