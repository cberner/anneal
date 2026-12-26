-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import RedbTb

/-!
Use the same representation of 256 and 255 in each key domain.
Lexicographic order on bytes reverses their little-endian order.
Only the open end carries a bound. An accidental read of the other
field would always select Unbounded. Page values lie after the key.
-/

namespace RangeView

open Trusted.MirAst Trusted.MirSemantics Captured RedbTb

private def number : Val :=
  .tuple [.scalar ⟨.i32, false, 5⟩, .scalar ⟨.i32, false, 17⟩, .scalar ⟨.i8, false, 0⟩]

private def byte (n : UInt8) : AllocByte := .init n none

private def key (equal : Bool) : List AllocByte :=
  (if equal then [byte 0, byte 1] else [byte 255, byte 0]) ++ List.replicate 6 (byte 0)

private def field (tag : Nat) : Val :=
  if tag == 2 then .adtVal 2 (.tuple [])
  else .adtVal tag (.tuple [.vec (ptr 4) 8 8])

noncomputable def query (word back : Bool) (tag : Nat) (equal : Bool) : Query :=
  let hint := match ty_9 with
    | .enum e => Val.enumVal e 1
    | _ => Val.unit
  let side := match ty_16 with
    | .enum e => Val.enumVal e (if back then 1 else 0)
    | _ => Val.unit
  let owner := encode (if word then ty_28 else ty_12)
    (.tuple [.adtVal 1 (.tuple [number]), field (if back then tag else 2),
      field (if back then 2 else tag), .tuple [], hint, .tuple [], .tuple [], .bool false])
  let page := Val.tuple [.tuple [.slicePtr (ptr 3) 9], number]
  let entry := encode (if word then ty_29 else ty_15)
    (.tuple [page, .range 0 8, .range 8 9, .unit, .unit])
  let count := encode (.int .isize false) (usizeScalarVal 1)
  let data := count ++ count ++ key true ++ [byte 42] ++ List.replicate 7 .uninit
  { args := [.ptr (ptr 1), .ptr (ptr 2), side]
    callerMem := ⟨[⟨1, 3, .mut, owner, true⟩, ⟨2, 3, .mut, entry, true⟩,
      ⟨3, 3, .mut, data, true⟩, ⟨4, 0, .mut, key equal, true⟩]⟩ }

noncomputable def check (word back : Bool) (tag : Nat) (equal accept : Bool) : Bool :=
  let q := query word back tag equal
  match run (if word then 1 else 0) q 325 with
  | .done (.returned ⟨.bool b, _⟩) => b == accept
  | _ => false

end RangeView
