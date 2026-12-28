-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LookupSpec
import FlowVerify

namespace Point
open Spec Dispatch

def slot (owned : Bool) (r : Snapshot) := if owned then present r.handle else absent
def original (fallback r : Snapshot) (owned : Bool) :=
  if owned then fallback else r

-- The loop tests a different Option on the first iteration. The
-- original page is always the second argument, even on later iterations.
def liveSlots (tree : List Data) (fallback : Snapshot) (q : Bytes)
    (r : Snapshot) (owned : Bool) (i : Nat) :=
  [(1, Data.fields tree), (2, (original fallback r owned).handle),
    (3, .bytes q), (4, slot owned r), (8, .range i 128)]

abbrev Loop (fixed : Bool) (tree : List Data) (fallback : Snapshot)
    (q : Bytes) (r : Snapshot) (owned : Bool) (i : Nat) (out : Data) :=
  Flow (helper fixed) readMask out 2 (pack (liveSlots tree fallback q r owned i))

theorem start (fixed : Bool) (tree : List Data) (q : Bytes)
    (r : Snapshot) (out : Data) (es : List Event)
    (loop : Loop fixed tree r q r false 0 out es) :
    Route (helper fixed) readMask [.fields tree, r.handle, .bytes q] es out := by
  cases fixed <;>
    exact .tick rfl .jump (.tick rfl .jump loop)

def active (tree : List Data) (fallback : Snapshot) (q : Bytes)
    (r : Snapshot) (owned : Bool) (i : Nat) :=
  (16, r.handle) :: liveSlots tree fallback q r owned (i + 1)

-- The input of get_page will come from registers 1 and 20. Register
-- 16 carries the borrowed page on either arm. Register 21 is its memory.
private theorem advanceLoop (fixed : Bool) (tree : List Data)
    (fallback : Snapshot) (q : Bytes) (r : Snapshot) (owned : Bool)
    {i : Nat} (room : i < 128) {out : Data} {es : List Event}
    (read : Flow (helper fixed) readMask out 9
      (pack ((21, .page r.image) :: active tree fallback q r owned i)) es) :
    Loop fixed tree fallback q r owned i out (memory r :: es) := by
  cases fixed <;> cases owned <;>
    exact .tick rfl (.more room) (.tick rfl .jump (.tick rfl .jump (.tick rfl .jump
      (.tick rfl .call read))))

theorem leafStep (fixed : Bool) (tree : List Data)
    (fallback : Snapshot) (q : Bytes) (r : Snapshot) (owned : Bool)
    {i : Nat} (room : i < 128) (kind : r.image.head? = some 1)
    {out : Data} {es : List Event}
    (next : Flow (helper fixed) readMask out 13
      (pack [(16, r.handle), (3, .bytes q), (4, slot owned r)]) es) :
    Loop fixed tree fallback q r owned i out (memory r :: es) := by
  refine advanceLoop fixed tree fallback q r owned room ?_
  cases r with
  | mk p image =>
    cases image with
    | nil => cases kind
    | cons b bs =>
      cases kind
      cases fixed <;>
        exact .tick rfl (.check (Nat.succ_pos _)) (.tick rfl .jump next)

theorem branchStep (fixed : Bool) (tree : List Data)
    (fallback : Snapshot) (q : Bytes) (r : Snapshot) (owned : Bool)
    {i : Nat} (room : i < 128) (kind : r.image.head? = some 2)
    {out : Data} {es : List Event}
    (next : Flow (helper fixed) readMask out 12
      (pack (active tree fallback q r owned i)) es) :
    Loop fixed tree fallback q r owned i out (memory r :: es) := by
  refine advanceLoop fixed tree fallback q r owned room ?_
  cases r with
  | mk p image =>
    cases image with
    | nil => cases kind
    | cons b bs =>
      cases kind
      cases fixed <;>
        exact .tick rfl (.check (Nat.succ_pos _))
          (.tick rfl .jump next)

-- Every return path drops the last descended page and spares the
-- borrowed root. This follows the actual discriminant of the slot.
theorem finish (fixed : Bool) (r : Snapshot) (owned : Bool) (out : Data) :
    Flow (helper fixed) readMask out 31 (pack [(0, out), (4, slot owned r)])
      (release owned r) := by
  cases fixed <;> cases owned
  all_goals
    first
    | exact .tick rfl .jump (.tick rfl .jump (.done rfl rfl))
    | exact .tick rfl .jump (.tick rfl .call (.tick rfl .jump (.done rfl rfl)))

end Point
