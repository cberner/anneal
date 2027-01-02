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

/-- `SymbolSlab { data: Vec<u8>, count: usize, symbol_size: usize }`, whose
`rustc` layout has 40 bytes with alignment `2^3` and the fields at the offsets
0, 24, and 32. -/
def slab : MirTy :=
  .struct_ ⟨1901281674, 40, 3, [0, 24, 32]⟩
    [.vec (.int .i8 false), .int .isize false, .int .isize false]

def slice (m : Mutability) : MirTy := .ref m (.slice (.int .i8 false))

noncomputable def usize (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- `q` is the call `get_pair_mut(self, dest, src)`. The slab has the fields
`count` and `symbol_size = size`, and a vector that has the buffer pointer `buf`
and the length `len`. -/
def Called (q : Query) (self buf : PtrVal) (len count size dest src : Nat) :
    Prop :=
  q.args = [.ptr self, usize dest, usize src] ∧ dest < 2 ^ 64 ∧ src < 2 ^ 64 ∧
  ∃ (aid : AllocId) (cap len' : UInt64),
    self.allocId = some aid ∧ len'.toNat = len ∧ count < 2 ^ 64 ∧
      size < 2 ^ 64 ∧
      loadIndirectV2 (entryMemoryWithCaller q.callerMem) slab
        ⟨aid, self.offsetBytes.toNat⟩ =
          .ok (some (.tuple [.vec buf cap len', usize count, usize size]))

/-- None of the `n` bytes at `p + off` is part of a pointer. The model does not
know the address in a pointer, so it cannot load such a byte as an integer. -/
def Plain (cm : CallerMemory) (p : PtrVal) (off n : Nat) : Prop :=
  ∀ aid a, p.allocId = some aid → findAllocation aid cm.allocations = some a →
    tbBytesHaveNoProv ((a.bytes.drop (p.offsetBytes.toNat + off)).take n) = true

/-- The integers of the slab are not part of a pointer. They are the capacity
and the length of the vector, `count`, and `symbol_size`. -/
def plainIntegers (q : Query) : Prop :=
  ∃ self rest, q.args = .ptr self :: rest ∧
    ∀ off, off ∈ [0, 16, 24, 32] → Plain q.callerMem self off 8

/-- If the vector has no buffer, its pointer does not lead into the memory of
something else. `Vec::from_raw_parts` permits that, but the model cannot tell
whether a run uses this memory through the pointer. -/
def plainPointer (q : Query) : Prop :=
  emptyVecsPlainTb [.ref .mut slab, .int .isize false, .int .isize false]
    q.args q.callerMem = true

/-- What every method of the slab maintains and its type does not say, so that
the caller must ensure it: the vector has all the symbols. -/
def invariant (q : Query) : Prop :=
  ∀ self buf len count size dest src,
    Called q self buf len count size dest src → count * size ≤ len

/-- The assertions of the function hold. -/
def InRange (q : Query) : Prop :=
  ∃ self buf len count size dest src,
    Called q self buf len count size dest src ∧
      dest ≠ src ∧ dest < count ∧ src < count

/-- `v` is the slice of the `n` bytes at `buf + off`, which are in the
allocation of the buffer. A vector without a buffer only has empty slices. -/
def IsSlice (cm : CallerMemory) (buf : PtrVal) (off n : Nat) (v : Val) : Prop :=
  v = .slicePtr ⟨buf.allocId, UInt64.ofNat (buf.offsetBytes.toNat + off),
    .isize⟩ (UInt64.ofNat n) ∧
  match buf.allocId with
  | some b => ∃ a, findAllocation b cm.allocations = some a ∧
      buf.offsetBytes.toNat + off + n ≤ a.bytes.length
  | none => n = 0

/-- The function returns the slices of the two symbols, which are disjoint. The
memory of the caller does not change. -/
def paired (q : Query) (r : Val) (after : CallerMemory) : Prop :=
  ∃ self buf len count size dest src v₁ v₂,
    Called q self buf len count size dest src ∧
    (dest * size + size ≤ src * size ∨ src * size + size ≤ dest * size) ∧
    r = .tuple [v₁, v₂] ∧ IsSlice q.callerMem buf (dest * size) size v₁ ∧
    IsSlice q.callerMem buf (src * size) size v₂ ∧ after = q.callerMem

/-- `get_pair_mut` has no undefined behavior if the slab has its invariant, and
its integers and the pointer of an empty vector are plain. It returns the two
symbols if its assertions hold. -/
def getPairMut : MirVerifiedEntry :=
  { identity := "rust-path-v1::SymbolSlab::get_pair_mut"
    sig := {
      isUnsafe := true, abi := .rust
      params := [.ref .mut slab, .int .isize false, .int .isize false]
      ret := .tuple [slice .mut, slice .shared] }
    contract := {
      safetyPre := fun q => plainIntegers q ∧ plainPointer q ∧ invariant q
      behaviorPre := InRange
      postReturn := paired
      effects := { terminates := true, noUnwind := true, noAbort := true } } }

def specs : MirEnvelopeSpec := {
  entries := [getPairMut]
  claimShapes := [.forallSafety, .termination]
  gaps := .unbridgedSemantics "mir_profile_v3_tb" ::
    .callerMemoryThreadIsolation "mir_profile_v3_tb" ::
    .callerRawPtrAliasing "mir_profile_v3_tb" ::
    .callerNestedRefAliasing "mir_profile_v3_tb" :: mirProfileV3ModelGaps
  laws := []
}

end Spec
