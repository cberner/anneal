-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryAtSpec

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.LeafCall PlanDelete

def viewPage (b : Bool) (a : Source) (p : Page) (page : Bytes) :=
  Event.call (if b then 11 else 6) [writable p] (.page page) ::
    (widths b a ++
    [.call 49 [.page page, width a.c.keyWidth, width a.c.valueWidth]
      (view a.c page)])

def protect (p : Page) (off n : Nat) :=
  Event.call 25 [writable p, .word off, .word n] (guard 0)

def current (b : Bool) (a : Source) (i : Nat) (out : Bytes) :=
  let off := LeafEdit.valueAt a.c out i
  viewPage b a a.p out ++
    [.call 64 [view a.c out, .word i] (present (.word off)),
     protect a.p off a.v.length]

def get (a : Source) (i : Nat) (kv : Entry) :=
  Event.call 59 [rd a, .word i] (present (entryPair kv))

def value (a : Source) (i : Nat) (kv : Entry) :=
  [get a i kv, Event.call 47 [entryPair kv] (.bytes kv.2)]

def acquire (b : Bool) (a : Source) (x : Slot) :=
  let m := Data.fields [.page a.page, width a.c.keyWidth, width a.c.valueWidth]
  let op := if x.found then Event.call 87 [m, .word x.i, .bytes a.v] unit
    else Event.call 85 [m, .word x.i, .bytes a.k, .bytes a.v] unit
  [Path.release a.p a.page,
    Event.call 171 [allocator a.c, num a.p] (success (writable a.p)),
    .call 130 [writable a.p] (.page a.page)] ++ widths b a ++
    [.call 79 [.page a.page, width a.c.keyWidth, width a.c.valueWidth] m, op]

-- The same constructor reply flows into the old-value field on
-- all four successful replacement paths. A miss carries no guard.
def withPrior (prior : Data) (x : Slot) (p : Page)
    (extra : Option (Bytes × Child)) : Result :=
  ⟨(p, stale), extra, guard 0, if x.found then some prior else none⟩

-- A hit copies the previous value before releasing the immutable
-- page. The value offset is read again from the post-write image.
def Fast (prior : Data) (b : Bool) (a : Source) (x : Slot) (kv : Entry) (out : Bytes) :=
  let r := withPrior prior x a.p none
  let body := Path.insert b
  let done := acquire b a x ++ current b a x.i out
  if x.found then
    let v := Data.bytes kv.2
    let copy := Data.page kv.2
    Resume.untilCall body (number b a :: value a x.i kv)
      (Resume.core body (.vec (.fromSlice (.int .i8 false) true)) [v] copy
        (Resume.returned body (.call 23 [copy] prior :: done) (success r.arg)))
      54 (init a x)
  else Run body (success r.arg) 54 (init a x) (number b a :: done)

end Direct.AtLeaf
