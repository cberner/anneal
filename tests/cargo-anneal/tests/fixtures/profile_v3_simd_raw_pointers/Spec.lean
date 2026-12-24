-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.UInt.Basic
import Trusted.Framework.Bridge

namespace Spec

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

def array32 (m : Mutability) : MirTy := .ref m (.array (.int .i8 false) 32)

/-- Memory has the 32 bytes `bs` at `off` in allocation `aid`. The read needs no
alignment, which is the last argument of `readBytes`. -/
def Holds (m : MemoryState) (aid : AllocId) (off : UInt64) (bs : List UInt8) :
    Prop :=
  ∃ span, readBytes m ⟨aid, off.toNat⟩ 32 0 = .ok span ∧
    initBytes? span = some bs

/-- Every byte of the second array becomes the xor of the two bytes. Nothing
else in the memory of the caller changes. The write needs no alignment. -/
def xored (q : Query) (r : Val) (after : CallerMemory) : Prop :=
  let before := entryMemoryWithCaller q.callerMem
  ∃ (aid₁ aid₂ : AllocId) (off₁ off₂ : UInt64) (a b : List UInt8)
      (mem : MemoryState),
    q.args = [.ptr ⟨some aid₁, off₁, .isize⟩, .ptr ⟨some aid₂, off₂, .isize⟩] ∧
    Holds before aid₁ off₁ a ∧ Holds before aid₂ off₂ b ∧
    writeBytes before ⟨aid₂, off₂.toNat⟩ 0
      ((List.zipWith (fun x y => x ^^^ y) a b).map fun x => .init x none) =
        .ok mem ∧
    r = .unit ∧ after = extractCallerMemory q.callerMem mem

/-- Every function returns, and has no other effect than its postcondition
says. -/
def total (identity : String) (params : List MirTy) (ret : MirTy)
    (post : Query → Val → CallerMemory → Prop) : MirVerifiedEntry :=
  { identity
    sig := { isUnsafe := false, abi := .rust, params, ret }
    contract := {
      postReturn := post
      effects := { terminates := true, noUnwind := true, noAbort := true } } }

def specs : MirEnvelopeSpec := {
  entries := [
    total "rust-path-v1::tf_avx2" [.int .i64 false] (.int .i64 false)
      (fun q r after => q.args = [r] ∧ after = q.callerMem),
    total "rust-path-v1::xor32" [array32 .shared, array32 .mut] .unit xored,
    total "rust-path-v1::det_avx2" [] .bool
      (fun q r after => (∃ b, r = .bool b) ∧ after = q.callerMem)]
  claimShapes := [.forallSafety, .termination]
  gaps := .unbridgedSemantics "mir_profile_v3_tb" ::
    .callerMemoryThreadIsolation "mir_profile_v3_tb" ::
    .callerRawPtrAliasing "mir_profile_v3_tb" :: mirProfileV3ModelGaps
  laws := []
}

end Spec
