-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdatePathSpec

namespace Update
open Spec Dispatch TreeFlow PageLog Trusted.MirAst

-- Check the constructors that the controller calls on a hit. The
-- reader comes from the same revision in the point lookup capture.
def GuardCode : Prop :=
  let names := fun fmt method => stringAppend
    (stringAppend "rust-path-v1::tree_store::btree_base::AccessGuard::<'_, " fmt)
    (stringAppend ">::" method)
  let bytes := names "&[u8]"
  let word := names "u64"
  let selected := fun (p : Program) =>
    [158, 147, 160, 169, 153, 171, 211, 218].filterMap (fun i => p.bodies[i]?)
  let bodies := selected WriteMir.program
  bodies = [WriteMir.body_158, WriteMir.body_147, WriteMir.body_160,
    WriteMir.body_169, WriteMir.body_153, WriteMir.body_171,
    WriteMir.body_211, WriteMir.body_218] ∧
  bodies.map (fun b => b.identity) = [
    bytes "with_owned_value", bytes "with_page", bytes "with_arc_page",
    word "with_owned_value", word "with_page", word "with_arc_page",
    bytes "remove_on_drop", word "remove_on_drop"] ∧
  Dispatch.Agree bodies (selected WriteSeq.program)

def oldGuard (backing : Data) (lo size : Nat) (drop : Data) :=
  Data.fields [backing, .word lo, .word size, drop, unit]

def oldRead (fixed : Bool) (backing : Data) (es : List Event) (image : Bytes)
    (lo size : Nat) (drop : Data) (v : Bytes) :=
  Trace GetMir.body_19 [backing] es (.page image) ∧
  Trace (Point.valueBody fixed) [oldGuard backing lo size drop]
    [.call 19 [backing] (.page image),
      .call (if fixed then 21 else 20) [.bytes v] (Point.asValue fixed v)]
    (Point.asValue fixed v)

-- Use the same slot, page and guard across the constructor and the
-- eventual read. Values copied before a write start at zero. Only the
-- mutable case installs a removal action, visible until guard drop.
def Returned (fixed : Bool) (c : Config) (p : Page) (image : Bytes)
    (i : Nat) (v : Bytes) :=
  let lo := LeafEdit.valueAt c image i
  let hi := LeafEdit.valueAt c image (i + 1)
  let size := hi - lo
  let handle := Point.immutable p image
  let raw := Data.page image
  let own := Data.tagged 2 [.page v]
  let shared := Data.tagged 3 [raw]
  let retained := Data.tagged 0 [handle]
  let loan := Data.tagged 1 [writable p]
  let action := Data.tagged 1 [.word i, .column c.keyWidth]
  Fields.Slice image lo hi v ∧
  Trace (if fixed then WriteMir.body_169 else WriteMir.body_158)
    [.page v] [] (oldGuard own 0 v.length Point.absent) ∧
  oldRead fixed own [] v 0 v.length Point.absent v ∧
  Trace (if fixed then WriteMir.body_153 else WriteMir.body_147)
    [handle, .range lo hi] [] (oldGuard retained lo size Point.absent) ∧
  oldRead fixed retained [.call 12 [handle] raw] image lo size Point.absent v ∧
  Trace (if fixed then WriteMir.body_171 else WriteMir.body_160)
    [raw, .range lo hi] [] (oldGuard shared lo size Point.absent) ∧
  oldRead fixed shared [.call 52 [raw] raw] image lo size Point.absent v ∧
  Trace (if fixed then WriteMir.body_218 else WriteMir.body_211)
    [writable p, .word lo, .word size, .word i, .column c.keyWidth] []
    (oldGuard loan lo size action) ∧
  oldRead fixed loan [.call 22 [writable p] raw] image lo size action v ∧
  Trace (if fixed then GetMir.body_21 else GetMir.body_20)
    [.bytes v] [] (Point.asValue fixed v)

-- The execution chooses the source of the old value. All four
-- constructors deliver the same bytes at the matching slot while
-- that source is pinned. Evidence identifies the one used by the edit.
def OldReads (fixed : Bool) (c : Config) (cmp : Compare) :=
  ∀ d s k v save root ids,
    Path fixed c cmp d s k (some v) save root ids →
    ∃ p image i, p ∈ ids ∧ s p = some image ∧ save p image i v ∧
      Returned fixed c p image i v

end Update
