-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.List.Basic
import Trusted.Framework.Bridge

namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

def byte (x : UInt8) : Val :=
  .scalar ⟨.i8,false,BitVec.ofNat 128 x.toNat⟩

-- The top five bits encode the order, the middle twenty encode the
-- region, and the index loses one bit per order. Reserved bits vanish.
def result (xs : List UInt8) : Val :=
  let n := xs.foldr (fun b n => b.toNat + 256 * n) 0
  let order := Nat.div n 576460752303423488
  let region := Nat.mod (Nat.div n 1048576) 1048576
  let index := Nat.mod n (Nat.div 1048575 (Nat.pow 2 order) + 1)
  .tuple [
    .scalar ⟨.i32,false,BitVec.ofNat 128 region⟩,
    .scalar ⟨.i32,false,BitVec.ofNat 128 index⟩,
    .scalar ⟨.i8,false,BitVec.ofNat 128 order⟩]

noncomputable def specs : MirEnvelopeSpec :=
  { entries := [{
      identity := "rust-path-v1::tree_store::page_store::base::PageNumber::from_le_bytes"
      sig := ⟨false, .rust, [.array (.int .i8 false) 8],
        .struct_ ⟨54299340,12,2,[0,4,8]⟩ [.int .i32 false,.int .i32 false,.int .i8 false]⟩
      contract := {
        postReturn := fun q v m => m = q.callerMem ∧
          ∃ xs : List UInt8, q.args = [.array (xs.map byte)] ∧ xs.length = 8 ∧ v = result xs
        effects := ⟨true,true,true⟩
      }
    }]
    stubs := []
    claimShapes := [.forallSafety, .termination]
    gaps := .selectedUnitScope ::
      .unbridgedSemantics "mir_profile_v3_tb" ::
      .callerMemoryThreadIsolation "mir_profile_v3_tb" ::
      mirProfileV3ModelGaps
    laws := []
  }

end Spec
