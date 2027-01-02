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

/-- `Slab { data: Vec<u8>, size: usize }`, whose `rustc` layout has 32 bytes
with alignment `2^3` and the fields at the offsets 0 and 24. -/
def slab : MirTy :=
  .struct_ ⟨2103388645, 32, 3, [0, 24]⟩
    [.vec (.int .i8 false), .int .isize false]

def slice (m : Mutability) : MirTy := .ref m (.slice (.int .i8 false))

noncomputable def usize (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- `self` points to a `Slab` with the size `n` and a vector that has the buffer
pointer `buf` and the length `len`. -/
def Holds (cm : CallerMemory) (self buf : PtrVal) (len n : Nat) : Prop :=
  ∃ (aid : AllocId) (cap len' : UInt64),
    self.allocId = some aid ∧ len'.toNat = len ∧ n < 2 ^ 64 ∧
      loadIndirectV2 (entryMemoryWithCaller cm) slab
        ⟨aid, self.offsetBytes.toNat⟩ =
          .ok (some (.tuple [.vec buf cap len', usize n]))

/-- `v` is the slice of the `n` bytes at `buf + off`, which are in the
allocation of the buffer. A vector without a buffer only has empty slices. -/
def IsSlice (cm : CallerMemory) (buf : PtrVal) (off n : Nat) (v : Val) : Prop :=
  v = .slicePtr ⟨buf.allocId, UInt64.ofNat (buf.offsetBytes.toNat + off),
    .isize⟩ (UInt64.ofNat n) ∧
  match buf.allocId with
  | some b => ∃ a, findAllocation b cm.allocations = some a ∧
      buf.offsetBytes.toNat + off + n ≤ a.bytes.length
  | none => n = 0

/-- The ranges `i` and `j` of `n` bytes each are different, and are in a vector
of the length `len`. -/
def Fits (len n i j : Nat) : Prop :=
  i ≠ j ∧ i * n + n ≤ len ∧ j * n + n ≤ len

/-- The ranges fit, and the function returns their slices, which are disjoint.
The memory of the caller does not change. -/
def paired (q : Query) (r : Val) (after : CallerMemory) : Prop :=
  ∃ (self buf : PtrVal) (len n i j : Nat) (v₁ v₂ : Val),
    q.args = [.ptr self, usize i, usize j] ∧ i < 2 ^ 64 ∧ j < 2 ^ 64 ∧
    Holds q.callerMem self buf len n ∧ Fits len n i j ∧
    (i * n + n ≤ j * n ∨ j * n + n ≤ i * n) ∧
    r = .tuple [v₁, v₂] ∧ IsSlice q.callerMem buf (i * n) n v₁ ∧
    IsSlice q.callerMem buf (j * n) n v₂ ∧ after = q.callerMem

/-- The ranges do not fit, and the memory of the caller does not change. -/
def refused (q : Query) (after : CallerMemory) : Prop :=
  ∃ (self buf : PtrVal) (len n i j : Nat),
    q.args = [.ptr self, usize i, usize j] ∧ i < 2 ^ 64 ∧ j < 2 ^ 64 ∧
    Holds q.callerMem self buf len n ∧ ¬ Fits len n i j ∧
    after = q.callerMem

/-- `pair_mut` has no undefined behavior for any valid entry, returns only as
`paired` says, and aborts only as `refused` says. This does not claim that it
terminates: an abort runs a panic hook, which the model does not describe. -/
def pairMut : MirVerifiedEntry :=
  { identity := "rust-path-v1::Slab::pair_mut"
    sig := {
      isUnsafe := false, abi := .rust
      params := [.ref .mut slab, .int .isize false, .int .isize false]
      ret := .tuple [slice .mut, slice .shared] }
    contract := {
      postReturn := paired
      postAbort := refused
      effects := { terminates := false, noUnwind := true, noAbort := false } } }

def specs : MirEnvelopeSpec := {
  entries := [pairMut]
  claimShapes := [.forallSafety]
  gaps := .unbridgedSemantics "mir_profile_v3_tb" ::
    .callerMemoryThreadIsolation "mir_profile_v3_tb" ::
    .callerRawPtrAliasing "mir_profile_v3_tb" ::
    .callerNestedRefAliasing "mir_profile_v3_tb" :: mirProfileV3ModelGaps
  laws := []
}

end Spec
