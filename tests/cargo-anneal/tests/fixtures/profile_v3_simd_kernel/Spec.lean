-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.Framework.Bridge

namespace Spec

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

/-- `Octet`, which has one `u8`. -/
def octet : MirTy := .struct_ ⟨2902668017, 1, 0, [0]⟩ [.int .i8 false]

/-- None of the `n` bytes at `p` is part of a pointer. The model does not know
the address in a pointer, so it cannot load such a byte as an integer. -/
def Plain (cm : CallerMemory) (p : PtrVal) (n : Nat) : Prop :=
  ∀ aid a, p.allocId = some aid → findAllocation aid cm.allocations = some a →
    tbBytesHaveNoProv ((a.bytes.drop p.offsetBytes.toNat).take n) = true

/-- No byte of the slice or of the scalar is part of a pointer. -/
def plainArgs (q : Query) : Prop :=
  ∃ slice len scalar, q.args = [.slicePtr slice len, .ptr scalar] ∧
    Plain q.callerMem slice len.toNat ∧ Plain q.callerMem scalar 1

/-- Only the bytes of the slice change. A slice whose pointer has no allocation
is empty. The write needs no alignment, which is the third argument of
`writeBytes`. -/
def changesSlice (q : Query) (r : Val) (after : CallerMemory) : Prop :=
  ∃ (p : PtrVal) (len : UInt64) (scalar : Val),
    q.args = [.slicePtr p len, scalar] ∧ r = .unit ∧
      match p.allocId with
      | none => after = q.callerMem
      | some aid => ∃ (bytes : List UInt8) (mem : MemoryState),
        bytes.length = len.toNat ∧
        writeBytes (entryMemoryWithCaller q.callerMem)
          ⟨aid, p.offsetBytes.toNat⟩ 0 (bytes.map fun x => .init x none) =
            .ok mem ∧
        after = extractCallerMemory q.callerMem mem

/-- The function returns the byte of the `Octet`, and memory stays as it is. -/
def returnsByte (q : Query) (r : Val) (after : CallerMemory) : Prop :=
  ∃ (aid : AllocId) (off : UInt64) (b : UInt8),
    q.args = [.ptr ⟨some aid, off, .isize⟩] ∧
    readBytes (entryMemoryWithCaller q.callerMem) ⟨aid, off.toNat⟩ 1 0 =
      .ok [.init b none] ∧
    r = .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩ ∧ after = q.callerMem

/-- Every function returns, and has no other effect than its postcondition
says. The caller of an unsafe one must ensure `pre`. -/
def total (identity : String) (sig : MirSignature) (pre : Query → Prop)
    (post : Query → Val → CallerMemory → Prop) : MirVerifiedEntry :=
  { identity, sig
    contract := {
      safetyPre := pre
      postReturn := post
      effects := { terminates := true, noUnwind := true, noAbort := true } } }

def kernelSig : MirSignature := {
  isUnsafe := true, abi := .rust
  params := [.ref .mut (.slice (.int .i8 false)), .ref .shared octet]
  ret := .unit }

def byteSig : MirSignature := {
  isUnsafe := false, abi := .rust, params := [.ref .shared octet]
  ret := .int .i8 false }

/-- For every valid call in which no byte of the slice or of the scalar is part
of a pointer, the kernel returns and changes only the bytes of the slice. The
claim does not say which bytes it writes. -/
def specs : MirEnvelopeSpec := {
  entries := [
    total "rust-path-v1::mulassign_scalar_gfni" kernelSig plainArgs
      changesSlice,
    total "rust-path-v1::Octet::byte" byteSig (fun _ => True) returnsByte]
  claimShapes := [.forallSafety, .termination]
  gaps := .selectedUnitScope :: .unbridgedSemantics "mir_profile_v3_tb" ::
    .callerMemoryThreadIsolation "mir_profile_v3_tb" ::
    .callerRawPtrAliasing "mir_profile_v3_tb" :: mirProfileV3ModelGaps
  laws := []
}

end Spec
