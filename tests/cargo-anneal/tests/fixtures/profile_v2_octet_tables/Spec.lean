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

/-- `fused_addassign_mul_scalar_fallback` is declared `unsafe`: `other` must be
at least as long as `octets`. The other functions are safe and have no
precondition. -/
def safety (identity : String) (q : Query) : Prop :=
  identity = "rust-path-v1::fused_addassign_mul_scalar_fallback" →
    ∀ (octets other : PtrVal) (n k : UInt64) (scalar : Val),
      q.args = [.slicePtr octets n, .slicePtr other k, scalar] →
        n.toNat ≤ k.toNat

/-- The claim is that no function has undefined behavior on valid arguments
that meet its precondition. -/
def specs : SpecsV2 := ⟨safety, fun _ => True⟩

end Spec
