-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetIndex

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Anneal.Redb.LeafField Search.Caller

variable {cm : CallerMemory} {aid : Nat} {off : UInt64} {p q : PtrVal} {len l : UInt64}
  {fmt : Layout} {raw : Bytes} {xs : List Entry} {ids : List Nat} {n : Nat}

variable {m : MemoryState} {target r : Nat}

/-- The accessor's page pointer is the sole memory tag contributed
by the two trailing arguments, regardless of any receiver fields. -/
theorem tailSeed (h : Image m aid off fmt raw n p len)
    (roots : List (AllocId × Nat)) (acc : List MemPtrTag) (fuel : Nat)
    (q : PtrVal) (l : UInt64) (alloc : p.allocId = some target)
    (found : tbLookupRootTag target roots = some r) :
    tbSeedEntryMemTagsList [] roots m (fuel+1) (args aid off q l) Kind.indices.types acc =
      ⟨aid,off.toNat+32,r⟩ :: acc := by
  let ⟨a,base,dec⟩ := h.decode
  have reduce : tbSeedEntryMemTagsList [] roots m (fuel+1) (args aid off q l)
      Kind.indices.types acc =
      tbSeedDecodedPointeeAt roots m (fuel+1) [] aid off.toNat leaf acc := rfl
  rw [reduce,tbSeedDecodedPointeeAt,base.find]
  change (match decodeValV2 .little leaf ((a.bytes.drop off.toNat).take 56) with
    | .ok (some v) => tbSeedPointeePtrTags roots
        (tbSeedDecodedPointeeAt roots m fuel [(aid,off.toNat)]) aid off.toNat v leaf acc
    | _ => acc) = _
  rw [dec]
  dsimp only
  unfold Search.Caller.contents
  cases x : fmt.keyWidth <;> cases y : fmt.valueWidth <;> (
    have copied : tbSeedPointeePtrTags roots
        (tbSeedDecodedPointeeAt roots m fuel [(aid,off.toNat)]) aid (off.toNat+32)
          (.slicePtr p len) Search.slice acc = ⟨aid,off.toNat+32,r⟩ :: acc := by
      rw [tbSeedPointeePtrTags,alloc]
      dsimp only
      rw [found]
    exact copied)

end Removals.Plan
