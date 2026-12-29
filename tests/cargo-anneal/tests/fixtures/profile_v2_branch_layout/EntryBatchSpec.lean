-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryFeedSpec

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.LeafCall PlanDelete
open Trusted.MirAst

def cut (a : Source) (xs : List Entry) :=
  Event.call 174 [leafBuilder] (.test (Rebuild.divide a.c xs))

def restored (a : Source) (x : Slot) :=
  [(1, helper a.c), (2, old a), (5, .bytes a.v), (13, rd a),
    (19, .word x.i), (20, boolean x.found)]

def onePage (a : Source) (x : Slot) (p : Page) :=
  restored a x ++ [(408, writable p), (417, num a.p)]

def twoPages (a : Source) (x : Slot) (p q : Page) (k : Bytes) :=
  restored a x ++
    [(479, writable p), (480, .bytes k), (481, writable q), (491, .bytes k),
      (495, num a.p), (904, boolean true), (905, boolean true)]

def Whole (b : Bool) (a : Source) (x : Slot) (xs : List Entry) (p : Page) :=
  Before (Path.insert b) 208 0 (onePage a x p) 199
    (Dispatch.pack (values a x))
    [cut a xs, .call 162 [leafBuilder] (success (writable p)), number b a]

def Halves (b : Bool) (a : Source) (x : Slot) (xs : List Entry)
    (p q : Page) (k : Bytes) :=
  let body := Path.insert b
  let both := success (.fields [writable p, .bytes k, writable q])
  Resume.untilCall body [cut a xs, .call 161 [leafBuilder] both]
    (Resume.copyBytes body k
      (Before body 243 0 (twoPages a x p q k) · · [number b a]))
    199 (Dispatch.pack (values a x))

-- On a miss the original page is released. For a hit the old
-- value is returned with either a snapshot or a page guard.
def release (prior : Data) (b : Bool) (a : Source) (x : Slot) (next : Resume.Next) :=
  let body := Path.insert b
  let drop := Path.release a.p a.page
  let own := Event.call 179 [allocator a.c, num a.p] (boolean x.own)
  let check := [rangeAt a x.i, own]
  let span := Data.range (lo a x.i) (hi a x.i)
  let share := Event.call 129 [old a] (.page a.page)
  let free := Event.call 166 [allocator a.c, num a.p, tracking] unit
  let saved := Event.call 22 [.page a.page, span] prior
  if x.found then
    if x.own then Resume.untilCall body (check ++ [share, drop])
      (Resume.borrow body (Resume.untilCall body [free, saved] next))
    else Resume.untilCall body check
      (Resume.queue body a.p (Resume.untilCall body [previous prior a x.i] next))
  else Resume.untilCall body [drop, Repair.close a.c a.p] next

def wholeEnd (prior : Data) (a : Source) (x : Slot) (p : Page) :=
  [(5, Data.bytes a.v), (19, .word x.i), (408, writable p),
    (419, (withPrior prior x p none).saved)]

def splitEnd (prior : Data) (a : Source) (x : Slot) (p q : Page) (k : Bytes) :=
  [(5, Data.bytes a.v), (19, .word x.i), (479, writable p), (480, .bytes k),
    (481, writable q), (491, .bytes k), (497, (withPrior prior x p none).saved),
    (904, boolean true), (905, boolean true)]

def readValue (b : Bool) (a : Source) (p : Page) (page : Bytes) (i : Nat) :=
  let off := LeafEdit.valueAt a.c page i
  viewPage b a p page ++
    [.call 64 [view a.c page, .word i] (present (.word off)),
     protect p off a.v.length]

def Single (prior : Data) (b : Bool) (a : Source) (x : Slot) (p : Page) (page : Bytes) :=
  let body := Path.insert b
  let saved := wholeEnd prior a x p
  release prior b a x (Saved body 226 0 saved) 208 (Dispatch.pack (onePage a x p)) ∧
    Run body (success (withPrior prior x p none).arg) 226 (Dispatch.pack saved)
      (Repair.numberOf b p :: readValue b a p page x.i)

def guarded (b : Bool) (a : Source) (x : Slot) (p q : Page) (l r : Bytes) :=
  let j := LeafEdit.count l
  [Repair.numberOf b p, Repair.numberOf b q] ++ viewPage b a p l ++
  Event.call 50 [view a.c l] (.word j) ::
    if x.i < j then readValue b a p l x.i ++ [Repair.drop q]
    else readValue b a q r (x.i - j) ++ [Repair.drop p]

def Double (prior : Data) (b : Bool) (a : Source) (x : Slot) (p q : Page) (k l r : Bytes) :=
  let body := Path.insert b
  let saved := splitEnd prior a x p q k
  let out := withPrior prior x p (some (k, q, stale))
  release prior b a x (Saved body 261 0 saved) 243
    (Dispatch.pack (twoPages a x p q k)) ∧
    Run body (success out.arg) 261 (Dispatch.pack saved)
      (guarded b a x p q l r)

end Direct.AtLeaf
