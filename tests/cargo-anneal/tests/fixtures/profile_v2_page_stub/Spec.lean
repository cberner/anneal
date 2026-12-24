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

-- A page is a leaf exactly when its tag is 1. On this little-endian
-- target the low byte of the store base is at the start of the object.
-- The page number advances the tag modulo 256.
noncomputable def leaf (q : Query) : Bool :=
  match q.args with
  | [.ptr p, .scalar n] =>
    match p.allocId with
    | some id =>
      match findAllocation id q.callerMem.allocations with
      | some a =>
        match a.bytes.drop p.offsetBytes.toNat with
        | .init base _ :: _ => Nat.beq ((base.toNat + n.bits.toNat) % 256) 1
        | _ => false
      | none => false
    | none => false
  | _ => false

def allowedTag (tagIsLeaf expected : Bool) : Prop := tagIsLeaf = expected

noncomputable def specs : MirEnvelopeSpec :=
  let store := MirTy.ref .shared
    (.struct_ ⟨551915374, 8, 3, [0]⟩ [.int .isize false])
  let sig : MirSignature :=
    ⟨false, .rust, [store, .int .i32 false], .bool⟩
  let total : EffectMask := ⟨true, true, true⟩
  { entries := [{
      identity := "rust-path-v1::is_leaf"
      sig := sig
      contract := {
        postReturn := fun q v m => v = .bool (leaf q) ∧ m = q.callerMem
        effects := total
      }
    }]
    stubs := [{
      identity := "rust-path-v1::Store::page_byte"
      sig := { sig with ret := .int .i8 false }
      contract := {
        -- Permit every non-leaf byte for a non-leaf page.
        postReturn := fun q v _ =>
          match v with
          | .scalar x => allowedTag (x.bits.toNat == 1) (leaf q)
          | _ => False
        effects := total
      }
      footprint := some (fun q m => m = q.callerMem)
    }]
    claimShapes := [.forallSafety, .termination]
    gaps := .selectedUnitScope ::
      .unbridgedSemantics "mir_profile_v2" ::
      .callerMemoryThreadIsolation "mir_profile_v2" ::
      .unverifiedDownstream "uninspected_stub_body" ::
      .assumedExternalCallee "rust-path-v1::Store::page_byte" ::
      .unverifiedDownstream "stub_no_provenance_exposure" ::
      mirProfileV2ModelGaps
    laws := []
  }
end Spec
