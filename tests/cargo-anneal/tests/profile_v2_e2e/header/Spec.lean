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

def field (w : IntWidth) (x : Nat) : Val :=
  .scalar ⟨w,false,BitVec.ofNat 128 x⟩

def packed (r i o : Nat) : Nat :=
  Nat.mod i 1048576 + Nat.mod r 1048576 * 1048576 +
    Nat.mod o 32 * 576460752303423488

-- The serialized word uses the low 20 bits of index and region and the
-- low 5 bits of order. Bits 40 to 58 are zero even for unnormalized input.
def wire (r i o : Nat) : Val :=
  .array (([0,1,2,3,4,5,6,7] : List Nat).map (fun j =>
    field .i8 (Nat.mod (Nat.div (packed r i o) (Nat.pow 256 j)) 256)))

noncomputable def specs : MirEnvelopeSpec :=
  { entries := [{
      identity := "rust-path-v1::tree_store::btree_base::BtreeHeader::new"
      sig := ⟨false, .rust, [
        .struct_ ⟨54299340,12,2,[0,4,8]⟩ [.int .i32 false,.int .i32 false,.int .i8 false],
        .int .i128 false,.int .i64 false],
        .struct_ ⟨1031389284,48,4,[24,0,16]⟩ [
          .struct_ ⟨54299340,12,2,[0,4,8]⟩ [.int .i32 false,.int .i32 false,.int .i8 false],
          .int .i128 false,.int .i64 false]⟩
      contract := {
        postReturn := fun q v m => m = q.callerMem ∧ v = .tuple q.args
        effects := ⟨true,true,true⟩
      }
    },{
      identity := "rust-path-v1::tree_store::page_store::base::PageNumber::new"
      sig := ⟨false, .rust, [.int .i32 false,.int .i32 false,.int .i8 false],
        .struct_ ⟨54299340,12,2,[0,4,8]⟩ [.int .i32 false,.int .i32 false,.int .i8 false]⟩
      contract := {
        postReturn := fun q v m => m = q.callerMem ∧ v = .tuple q.args
        effects := ⟨true,true,true⟩
      }
    },{
      identity := "rust-path-v1::tree_store::page_store::base::PageNumber::to_le_bytes"
      sig := ⟨false, .rust, [
        .struct_ ⟨54299340,12,2,[0,4,8]⟩ [.int .i32 false,.int .i32 false,.int .i8 false]],
        .array (.int .i8 false) 8⟩
      contract := {
        postReturn := fun q v m => m = q.callerMem ∧
          ∃ r i o : Nat, r < 4294967296 ∧ i < 4294967296 ∧ o < 256 ∧
            q.args = [.tuple [field .i32 r,field .i32 i,field .i8 o]] ∧
            v = wire r i o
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
