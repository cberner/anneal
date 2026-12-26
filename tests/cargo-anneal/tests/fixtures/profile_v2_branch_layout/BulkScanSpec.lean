-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BulkRouteSpec

namespace EraseRoute
open Spec Dispatch LeafErase

-- Every variable-column call consumes exactly one patch. The position
-- is the original slot of the same row. Fixed-column calls in the
-- single-deletion path consume no patches and leave the page alone.
inductive Aligned (c : Config) (n : Nat) (m : Data) :
    List Dispatch.Event → List Shift → Prop where
  | done : Aligned c n m [] []
  | step {k i d es ss} :
    i < n → d < 2 ^ 63 →
    Aligned c n m es ss →
    Aligned c n m (writeEnd k m i d :: es)
      (shifts (if k then c.keyWidth else c.valueWidth)
        (if k then 4 else valueTable c n) i d ++ ss)

namespace Bulk.Args

def callIf (a : Args) (key : Bool) (i d : Nat) :=
  if (if key then a.c.keyWidth else a.c.valueWidth).isSome then []
  else [writeEnd key a.m i d]

def scanCalls (a : Args) :
    Nat → Nat → List Removal → Nat → Nat → List Dispatch.Event
  | 0, _, _, _, _ => []
  | n + 1, i, ds, k, v =>
    match nextRemoval i ds with
    | some d =>
      a.scanCalls n (i + 1) ds.tail (k + d.key.len) (v + d.value.len)
    | none =>
      a.callIf true i k ++ a.callIf false i v ++
        a.scanCalls n (i + 1) ds k v

def events (a : Args) :=
  a.scanCalls a.n 0 a.ds a.pointer (a.pointer + total Removal.key a.ds)

def Patched (a : Args) :=
  Trace EraseMir.body_16 [a.m, .word a.pointer, a.record] a.events Dispatch.unit ∧
    Aligned a.c a.n a.m a.events (LeafErase.updates a.c a.n a.ds)

end Bulk.Args
inductive Applied (c : Config) (m : Data) :
    List Dispatch.Event → Bytes → Bytes → Prop where
  | done (page) : Applied c m [] page page
  | step {k i d es page next out} :
    EditExec.Update k c.keyWidth c.valueWidth i (-Int.ofNat d) page next →
    Applied c m es next out → Applied c m (writeEnd k m i d :: es) page out

namespace Single
open RemoveTail

def Executed : Prop :=
  ∀ c s p xs page i, leaf c s p xs → s p = some page →
    page.length < 2 ^ 63 → PageInput.fits c.keyWidth → PageInput.fits c.valueWidth →
    1 < xs.length → i < xs.length →
    let d : Removal := ⟨i, field (keyStart c xs.length) (xs.map Prod.fst) i,
      field (valueStart c xs) (xs.map Prod.snd) i⟩
    let a := Plan.mk c xs.length (leafSize c xs) d
    let m := arg c page
    let es := updates m (first a) (middle a) 0 a.i ++ back a page
    Applied c m es page (patch page (LeafErase.updates c xs.length [d]))

end Single

namespace Bulk.Args

def Executed (a : Args) :=
  PageInput.fits a.c.keyWidth → PageInput.fits a.c.valueWidth →
    Applied a.c a.m a.events a.page (patch a.page (LeafErase.updates a.c a.n a.ds))

end Bulk.Args

end EraseRoute
