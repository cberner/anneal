-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchSpec
import EditTraceSpec
import PatchMir

namespace EditRoute
open Spec Dispatch LeafEdit Trusted.MirAst

def receiver (c : Config) (page : Bytes) :=
  Data.fields [.page page, width c.keyWidth, width c.valueWidth]

def reader (c : Config) (page : Bytes) :=
  Data.fields [.page page, width c.keyWidth, width c.valueWidth,
    .word (count page)]

def someWord (n : Nat) := Data.tagged 1 [.word n]

def range (lo hi : Nat) := Data.fields [.word lo, .word hi]

-- The separate root for the page wrapper adds three earlier targets.
def body (nested : Bool) :=
  if nested then PatchMir.body_3 else EditMir.body_0

def id (nested : Bool) (i : Nat) := if nested then i + 3 else i

-- Only the wrapper and its writable-page adapter are new. The capture
-- omits the insert-only key helpers.
def nestedBody := renumber (fun i => if i = 13 then 14 else i + 3)

def Shared : Prop :=
  PatchMir.body_3 = nestedBody EditMir.body_0 ∧
  PatchMir.body_5 = nestedBody EditMir.body_2 ∧
  PatchMir.body_6 = nestedBody EditMir.body_3 ∧
  PatchMir.body_7 = nestedBody EditMir.body_4 ∧
  PatchMir.body_8 = nestedBody EditMir.body_5 ∧
  PatchMir.body_9 = nestedBody EditMir.body_6 ∧
  PatchMir.body_10 = nestedBody EditMir.body_7 ∧
  PatchMir.body_11 = nestedBody EditMir.body_8 ∧
  PatchMir.body_12 = nestedBody EditMir.body_9 ∧
  PatchMir.body_13 = nestedBody EditMir.body_10 ∧
  PatchMir.body_14 = nestedBody EditMir.body_13

def shifts (nested : Bool) (m : Data) (d : Int) (i : Nat) :
    Nat → List Dispatch.Event
  | 0 => []
  | n + 1 =>
    .call (id nested 9) [m, .word i, .signed d] Dispatch.unit ::
    shifts nested m d (i + 1) n

def queries (nested : Bool) (c : Config) (page : Bytes) (i : Nat) :=
  let a := reader c page
  let n := count page
  let lo := valueAt c page i
  let hi := valueAt c page (i + 1)
  let fn := id nested
  [Event.call (fn 2) [.page page, width c.keyWidth, width c.valueWidth] a,
   .call (fn 3) [a] (.word n),
   .call (fn 4) [a, .word (n - 1)] (someWord (total c page)),
   .call (fn 5) [a, .word (i + 1)] (someWord hi),
   .call (fn 6) [a, .word i] (.tagged 1 [range lo hi]),
   .call (fn 7) [Dispatch.unit, range lo hi] (.word (hi - lo)),
   .call (fn 8) [a] (.word (total c page))]

def old (c : Config) (page : Bytes) (i : Nat) :=
  valueAt c page (i + 1) - valueAt c page i

-- Live inputs of EditTail.resume at block 38 after iterator cleanup.
def saved (c : Config) (page : Bytes) (i : Nat) (v : Bytes) :=
  [(1, receiver c page), (2, Data.word i), (3, .bytes v),
   (31, .word (count page)), (33, .word (total c page)),
   (39, .word (valueAt c page (i + 1))), (46, .word (old c page i)),
   (52, .signed (delta (old c page i) v.length))]

def Replacing (nested : Bool) (c : Config) (page : Bytes) (i : Nat)
    (v : Bytes) :=
  let lo := valueAt c page i
  let hi := valueAt c page (i + 1)
  let m := receiver c page
  let len := old c page i
  let d := delta len v.length
  Before (body nested) 38 7 (saved c page i v) 0
    (init [m, .word i, .bytes v])
    (queries nested c page i ++ shifts nested m d i (count page - i)) ∧
  Trace (if nested then PatchMir.body_10 else EditMir.body_7)
    [Dispatch.unit, range lo hi] [] (.word len)

-- Follow LeafPageMut through the modeled writable buffer to the
-- mutator, including its check of the leaf tag.
def Wrapped (c : Config) (p : Page) (page : Bytes) (i : Nat) (v : Bytes) :=
  let num := Data.fields [.word p.region, .word p.index, .word p.order]
  let cache := Data.fields [.page page]
  let core := Data.fields [cache, num, .fields [.fields []]]
  let args := [Data.page page, width c.keyWidth, width c.valueWidth]
  let m := receiver c page
  let holder := Data.fields [core, width c.keyWidth, width c.valueWidth]
  Trace PatchMir.body_0 [holder, .word i, .bytes v]
    [.call 1 [core] (.page page), .call 2 args m,
     .call 3 [m, .word i, .bytes v] Dispatch.unit] Dispatch.unit ∧
  Trace PatchMir.body_1 [core] [.call 4 [cache] (.page page)] (.page page) ∧
  Trace PatchMir.body_4 [cache] [] (.page page) ∧
  Trace PatchMir.body_2 args [] m ∧ Replacing true c page i v

open PageInput EditExec

def ReplaceLaw : Prop :=
  ∀ c s p page l r k prev v,
    leaf c s p (l ++ (k, prev) :: r) → s p = some page →
    page.length < 2 ^ 63 → accepts c.valueWidth v →
    sufficientReplace c l.length v page → Replacing false c page l.length v

def PatchLaw : Prop :=
  Shared ∧ ∀ c s p page l r k prev v,
    let xs := l ++ (k, prev) :: r
    leaf c s p xs → s p = some page →
    page.length < 2 ^ 63 → fits c.keyWidth → fits c.valueWidth →
    v.length = prev.length →
    let out := write page (valuePos c xs l.length) v
    Wrapped c p page l.length v ∧
    (∃ bs, Encoded c.keyWidth c.valueWidth page bs ∧
      Started 0 replaceName (EditInput.replace page bs l.length v) ∧
      Replacement c l.length v page out) ∧
    Edited c p page out xs (l ++ (k, v) :: r) l.length v

end EditRoute
