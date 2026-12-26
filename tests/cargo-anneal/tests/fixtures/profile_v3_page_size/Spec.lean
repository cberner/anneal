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

-- This reduced page store has a single page size. The only assumed
-- behavior is a total observation with no change to caller memory.
def size : Val := .scalar ⟨.isize,false,BitVec.ofNat 128 4096⟩

def allowed (actual expected : Val) : Prop := actual = expected

noncomputable def specs : MirEnvelopeSpec :=
  let handle := MirTy.ref .shared (.opaqueHandle ⟨2961469070,16,3,[]⟩)
  let sig : MirSignature := ⟨false,.rust,[handle],.int .isize false⟩
  { entries := [{
      identity := "rust-path-v1::page_size"
      sig := sig
      contract := {
        postReturn := fun q v m => m = q.callerMem ∧ v = size
        effects := ⟨true,true,true⟩
      }
    }]
    stubs := [{
      identity := "rust-path-v1::Storage::size"
      sig := sig
      contract := {
        postReturn := fun _ v _ => allowed v size
        effects := ⟨true,true,true⟩
      }
      footprint := some (fun q m => m = q.callerMem)
    }]
    claimShapes := [.forallSafety,.termination]
    gaps := .selectedUnitScope ::
      .unbridgedSemantics "mir_profile_v3_tb" ::
      .callerMemoryThreadIsolation "mir_profile_v3_tb" ::
      .unverifiedDownstream "uninspected_stub_body" ::
      .assumedExternalCallee "rust-path-v1::Storage::size" ::
      .unverifiedDownstream "stub_read_only_query_tb" ::
      mirProfileV3ModelGaps
    laws := []
  }

end Spec
