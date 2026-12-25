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

-- The first eight bytes of the opaque logical token name the caller's
-- backing allocation. They do not encode the physical layout of an Arc.
-- The page view covers all the bytes of that allocation.
noncomputable def pageId (q : Query) : Option AllocId :=
  match q.args with
  | [.ptr p] =>
    match p.allocId with
    | none => none
    | some id =>
      match findAllocation id q.callerMem.allocations with
      | none => none
      | some a =>
        match initBytes? ((a.bytes.drop p.offsetBytes.toNat).take 8) with
        | none => none
        | some bs => some (decodeUInt .little bs)
  | _ => none

def view (id : AllocId) (len : UInt64) : Val := .slicePtr ⟨some id, 0, .isize⟩ len

-- Resolve a readable, nonempty page with a plain byte tag. Other tokens
-- stand for empty slices, for which indexing at zero aborts.
noncomputable def page (q : Query) : Option (AllocId × UInt64 × UInt8) :=
  match pageId q with
  | none => none
  | some id =>
    match findAllocation id q.callerMem.allocations with
    | none => none
    | some a =>
      let n := UInt64.ofNat a.bytes.length
      match a.bytes with
      | .init b none :: _ =>
        if a.live && Nat.beq n.toNat a.bytes.length && Nat.blt 0 n.toNat &&
          refsValidInMem (entryMemoryWithCaller q.callerMem)
            (.ref .shared (.slice (.int .i8 false))) (view id n)
        then some (id, n, b) else none
      | _ => none

noncomputable def memory (q : Query) : Val :=
  match page q with
  | some (id, n, _) => view id n
  | none => .slicePtr ⟨none, 1, .isize⟩ 0

def allowed (actual expected : Val) : Prop := actual = expected

noncomputable def specs : MirEnvelopeSpec :=
  let handle := MirTy.ref .shared (.opaqueHandle ⟨1025490107, 24, 3, []⟩)
  let sig : MirSignature := ⟨false, .rust, [handle], .bool⟩
  { entries := [{
      identity := "rust-path-v1::is_leaf"
      sig := sig
      contract := {
        postReturn := fun q v m => m = q.callerMem ∧
          ∃ id n b, page q = some (id, n, b) ∧ v = .bool (Nat.beq b.toNat 1)
        postAbort := fun q m => m = q.callerMem ∧ page q = none
        effects := ⟨false, true, false⟩
      }
    }]
    stubs := [{
      identity := "rust-path-v1::PageImpl::memory"
      sig := { sig with ret := .ref .shared (.slice (.int .i8 false)) }
      contract := {
        postReturn := fun q v _ => allowed v (memory q)
        effects := ⟨true, true, true⟩
      }
      footprint := some (fun q m => m = q.callerMem)
    }]
    claimShapes := [.forallSafety]
    gaps := .selectedUnitScope ::
      .unbridgedSemantics "mir_profile_v2" ::
      .callerMemoryThreadIsolation "mir_profile_v2" ::
      .unverifiedDownstream "uninspected_stub_body" ::
      .assumedExternalCallee "rust-path-v1::PageImpl::memory" ::
      .unverifiedDownstream "stub_no_provenance_exposure" ::
      mirProfileV2ModelGaps
    laws := []
  }

end Spec
