-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryFastSpec

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.LeafCall PlanDelete

def memory (b : Bool) (a : Source) :=
  Event.call (Path.memory b) [old a] (.page a.page)

def rangeAt (a : Source) (i : Nat) :=
  Event.call 66 [rd a, .word i]
    (present (.fields [.word (lo a i), .word (hi a i)]))

def patch (b : Bool) (a : Source) (i : Nat) (q : Page) (buf : Bytes) :=
  [Event.call 158 [allocator a.c, .word a.page.length, tracking]
      (success (writable q)),
    .call 130 [writable q] (.page buf), memory b a,
    .copy buf 0 buf.length a.page, .call 130 [writable q] (.page a.page),
    .copy a.page (lo a i) (hi a i) a.v, Repair.numberOf b q,
    protect q (lo a i) a.v.length]

def previous (prior : Data) (a : Source) (i : Nat) :=
  Event.call 24 [old a, .range (lo a i) (hi a i)] prior

-- An equal-length replacement without permission to edit allocates
-- the original capacity, copies the whole page and patches one range.
-- The old page stays live for the returned guard.
def Copy (prior : Data) (b : Bool) (a : Source) (x : Slot) (kv : Entry)
    (q : Page) (buf : Bytes) :=
  let body := Path.insert b
  let r : Result := ⟨(q, stale), none, guard 0, some prior⟩
  let before := value a x.i kv ++ [number b a, rangeAt a x.i, memory b a]
  Resume.untilCall body before (Resume.borrow body
    (Resume.untilCall body (patch b a x.i q buf)
      (Resume.queue body a.p
        (Resume.returned body [previous prior a x.i] (success r.arg))))) 89 (init a x)

def Proceed (b : Bool) (a : Source) (x : Slot) (kv : Entry) :=
  let es := if x.found then value a x.i kv else []
  Before (Path.insert b) 126 0 (saved a x) 89 (init a x) es

end Direct.AtLeaf
