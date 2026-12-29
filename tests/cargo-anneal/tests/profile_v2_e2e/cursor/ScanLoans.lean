-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RangeSeq
import RangeMir
import Trusted.MirSemantics

namespace Scan.Loans
open Trusted.MirAst Trusted.MirSemantics RangeSeq

private def address (i : Nat) : PtrVal := ⟨some i, 0, .isize⟩

private noncomputable def encode (t : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian t v with
  | .ok bs => bs
  | .error _ => []

-- The seek closure holds a root, a path with a spare slot, an absent
-- leaf, a resolver, a hint and the requested position. The last slot
-- in turn borrows a key for either keyed position.
private noncomputable def input (key : Nat) (cap : UInt64 := 1)
    (tag : Nat := 2) (live : Bool := true) : Query :=
  let zero := AllocByte.init 0 none
  let args := [1, 2, 3, 4, 5, 6].map (fun i => Val.ptr (address i))
  let pos := Val.adtVal tag (.tuple
    (if tag < 2 then [] else [.slicePtr (address key) 1]))
  { args := [.ptr (address 7)]
    callerMem := ⟨[
      ⟨1, 2, .shared, List.replicate 12 zero, true⟩,
      ⟨2, 3, .mut, encode (.vec ty_0) (.vec (address 8) cap 0), true⟩,
      ⟨3, 3, .mut, encode ty_53 (.adtVal 0 (.tuple [])), true⟩,
      ⟨4, 3, .mut, List.replicate 8 zero, live⟩,
      ⟨5, 0, .mut, [zero], true⟩,
      ⟨6, 3, .shared, encode ty_22 pos, true⟩,
      ⟨7, 3, .mut, encode ty_167 (.tuple args), true⟩,
      ⟨8, 3, .mut, List.replicate 40 zero, true⟩,
      ⟨9, 0, .shared, [zero], true⟩]⟩ }

theorem seek : ValidEntryArgsV2 body_144 (input 9) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem unbounded : ValidEntryArgsV2 body_144 (input 5 1 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- The hint and the key have conflicting permissions on the same byte.
theorem overlap : ¬ValidEntryArgsV2 body_144 (input 5) := by
  intro entry
  have clash : false = true := entry.2.2.2.1
  cases clash

-- The key aliases the spare part of the path allocation.
theorem spare : ¬ValidEntryArgsV2 body_144 (input 8 1 3) := by
  intro entry
  have clash : false = true := entry.2.2.2.1
  cases clash

theorem missing : ¬ValidEntryArgsV2 body_144 (input 9 1 1 false) := by
  intro entry
  have dead : false = true := entry.2.2.1
  cases dead

-- Use the captured entry metadata, including the implicit-write
-- setting. Disjointness applies to split cursor loans on both profiles.
private def accepts (q : Query) :=
  ValidEntryArgsTbWith
    (lookupBodyTbMeta 144 RangeMir.body_144.tbMeta RangeMir.tbProgramMeta.bodyMeta)
    RangeMir.body_144 q

theorem seekTb : accepts (input 9) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩

theorem unboundedTb : accepts (input 5 1 0) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩

theorem overlapTb : ¬accepts (input 5) := by
  intro entry
  have clash : false = true := entry.2.2.2.1 rfl
  cases clash

theorem spareTb : ¬accepts (input 8 1 3) := by
  intro entry
  have clash : false = true := entry.2.2.2.1 rfl
  cases clash

-- The zero-capacity path touches no bytes but still has provenance.
-- A borrowed key may not refer to that same allocation.
theorem emptyPath : ValidEntryArgsV2 body_144 (input 9 0 3) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem emptyAlias : ¬ValidEntryArgsV2 body_144 (input 8 0 3) := by
  intro entry
  have clash : false = true := entry.2.2.2.2
  cases clash

private noncomputable def fetching (hint : UInt8) : Query :=
  let page := Val.tuple [.scalar ⟨.i32, false, 0⟩, .scalar ⟨.i32, false, 9⟩,
    .scalar ⟨.i8, false, 0⟩]
  let env := Val.tuple [.ptr (address 1), .ptr (address 2)]
  { args := [.ptr (address 3), page]
    callerMem := ⟨[
      ⟨1, 3, .shared, List.replicate 8 (.init 0 none), true⟩,
      ⟨2, 0, .shared, [.init hint none], true⟩,
      ⟨3, 3, .shared, encode ty_158 env, true⟩]⟩ }

theorem fetch : ValidEntryArgsV2 body_161 (fetching 2) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem invalidHint : ¬ValidEntryArgsV2 body_161 (fetching 3) := by
  intro entry
  have invalid : false = true := entry.2.2.1
  cases invalid

end Scan.Loans
