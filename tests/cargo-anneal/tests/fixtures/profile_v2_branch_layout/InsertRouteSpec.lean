-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditRouteSpec

namespace InsertRoute
open Spec Dispatch LeafEdit EditRoute

structure Args where
  c : Config
  page : Bytes
  i : Nat
  k : Bytes
  v : Bytes

namespace Args

def inputs (a : Args) :=
  [receiver a.c a.page, Data.word a.i, .bytes a.k, .bytes a.v]

def n (a : Args) := count a.page

def between (a : Args) := extra a.c + a.k.length

def growth (a : Args) := a.between + a.v.length

def scan (a : Args) :=
  let rd := reader a.c a.page
  let endKey := keyAt a.c a.page a.n
  let endVal := total a.c a.page
  [Event.call 2 [.page a.page, width a.c.keyWidth, width a.c.valueWidth] rd,
   .call 8 [rd] (.word endVal), .call 3 [rd] (.word a.n),
   .call 3 [rd] (.word a.n), .call 10 [rd, .word (a.n - 1)] (someWord endKey),
   .call 3 [rd] (.word a.n), .call 4 [rd, .word (a.n - 1)] (someWord endVal),
   .call 11 [rd, .word a.i] (someWord (keyAt a.c a.page a.i)),
   .call 5 [rd, .word a.i] (someWord (valueAt a.c a.page a.i))]

def shifts (a : Args) (dk dv i : Nat) : Nat → List Dispatch.Event
  | 0 => []
  | r + 1 =>
    let m := receiver a.c a.page
    .call 12 [m, .word i, .signed (Int.ofNat dk)] Dispatch.unit ::
    .call 9 [m, .word i, .signed (Int.ofNat dv)] Dispatch.unit ::
    a.shifts dk dv (i + 1) r

def suffix (a : Args) :=
  a.shifts a.between a.growth a.i (a.n - a.i)

def start (a : Args) :=
  [(1, receiver a.c a.page), (2, Data.word a.i),
   (3, .bytes a.k), (4, .bytes a.v)]

def ends (a : Args) :=
  a.start ++ [(88, Data.word a.n), (90, .word (keyAt a.c a.page a.n)),
    (97, .word (total a.c a.page)), (104, .word (keyAt a.c a.page a.i)),
    (109, .word (valueAt a.c a.page a.i))]

-- These are the live inputs of InsertTail.resume.
def saved (a : Args) :=
  a.ends ++ [(114, Data.word (slot a.c.keyWidth)),
    (117, .word (slot a.c.valueWidth))]

abbrev Reach (a : Args) := Before EditMir.body_1 81 7 a.saved

def Inserting (a : Args) :=
  a.Reach 0 (init a.inputs)
    (a.scan ++ (a.shifts (extra a.c) a.between 0 a.i ++ a.suffix))

end Args

def InsertLaw : Prop :=
  ∀ c s p page l r k v, leaf c s p (l ++ r) → s p = some page →
    page.length < 2 ^ 63 → accepts c.keyWidth k → accepts c.valueWidth v →
    sufficientInsert c p l.length k v page →
    Args.Inserting ⟨c, page, l.length, k, v⟩

end InsertRoute
