-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanRangeSpec
import ScanProgramSpec
import GuardSpec

namespace Scan.Read
open Spec Trusted.MirAst

-- Execute both public accessors using the actual three live fields.
-- The two phantom fields carry no data. In particular, the receiver
-- supplied to value() is identical to the one supplied to key().
def receiver (g : Guard) (page : Bytes) :=
  Dispatch.Data.fields [Point.immutable g.page page,
    .range g.keyLo g.keyHi, .range g.valueLo g.valueHi, .fields [], .fields []]

def field (tb fixed key : Bool) : Body :=
  if tb then
    if key then (if fixed then RangeMir.body_84 else RangeMir.body_83)
    else if fixed then RangeMir.body_92 else RangeMir.body_91
  else
    if key then (if fixed then RangeSeq.body_84 else RangeSeq.body_83)
    else if fixed then RangeSeq.body_92 else RangeSeq.body_91

def decoder (tb fixed : Bool) : Body :=
  if tb then (if fixed then RangeMir.body_111 else RangeMir.body_110)
  else if fixed then RangeSeq.body_111 else RangeSeq.body_110

def Linked (tb : Bool) :=
  let p := if tb then RangeMir.program else RangeSeq.program
  let atSite := fun (i : Nat) (body : Body) (path : String) =>
    p.bodies[i]? = some body ∧ NativeView.Dependency p i false path
  atSite 83 (field tb false true)
    "tree_store::btree_iters::EntryGuard::<&[u8], &[u8]>::key" ∧
  atSite 84 (field tb true true)
    "tree_store::btree_iters::EntryGuard::<u64, u64>::key" ∧
  atSite 91 (field tb false false)
    "tree_store::btree_iters::EntryGuard::<&[u8], &[u8]>::value" ∧
  atSite 92 (field tb true false)
    "tree_store::btree_iters::EntryGuard::<u64, u64>::value" ∧
  atSite 110 (decoder tb false) "<&[u8] as types::Value>::from_bytes" ∧
  atSite 111 (decoder tb true) "<u64 as types::Value>::from_bytes"

def Returns (tb fixed key : Bool) (g : Guard) (page data : Bytes) :=
  let out := Point.asValue fixed data
  Dispatch.Trace (field tb fixed key) [receiver g page]
    [.call 101 [Point.immutable g.page page] (.page page),
     .call (if fixed then 111 else 110) [.bytes data] out] out ∧
  Dispatch.Trace (decoder tb fixed) [.bytes data] [] out

def Pair (fixed : Bool) (w : World) (g : Guard) (e : Entry) :=
  ∃ page, w.store g.page = some page ∧
    ∀ tb, Returns tb fixed true g page e.1 ∧ Returns tb fixed false g page e.2

-- Every successful public iterator call, indexed among all the calls
-- including failures and exhaustion, returns a readable guard.
def Law : Prop :=
  ∀ fixed w, Point.Types fixed w.cfg →
    ∀ v log ds rs raw, Executes w v log ds rs → Calls w v log ds raw →
      ∀ (i : Nat) (e : Entry), rs[i]? = some (.item e) →
        ∃ g, raw[i]? = some (returnedItem g) ∧ Pair fixed w g e

end Scan.Read
