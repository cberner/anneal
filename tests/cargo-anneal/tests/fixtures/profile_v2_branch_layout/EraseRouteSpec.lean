-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchSpec
import EraseTraceSpec

namespace EraseRoute
open Spec Dispatch LeafErase Trusted.MirAst

def fromRead : DefId → DefId
  | 0 => 2
  | 1 => 5
  | 2 => 7
  | 3 => 3
  | 6 => 11
  | 7 => 14
  | 8 => 6
  | 9 => 4
  | i => i

def FromRead : Prop :=
  EraseMir.body_2 = renumber fromRead ReadMir.body_0 ∧
  EraseMir.body_5 = renumber fromRead ReadMir.body_1 ∧
  EraseMir.body_7 = renumber fromRead ReadMir.body_2 ∧
  EraseMir.body_3 = renumber fromRead ReadMir.body_3 ∧
  EraseMir.body_11 = renumber fromRead ReadMir.body_6 ∧
  EraseMir.body_14 = renumber fromRead ReadMir.body_7 ∧
  EraseMir.body_6 = renumber fromRead ReadMir.body_8 ∧
  EraseMir.body_4 = renumber fromRead ReadMir.body_9

def fromEdit : DefId → DefId
  | 2 => 2
  | 3 => 3
  | 4 => 7
  | 5 => 6
  | 8 => 12
  | 9 => 9
  | 10 => 5
  | 11 => 4
  | 12 => 8
  | 13 => 14
  | i => i

def FromEdit : Prop :=
  EraseMir.body_2 = renumber fromEdit EditMir.body_2 ∧
  EraseMir.body_3 = renumber fromEdit EditMir.body_3 ∧
  EraseMir.body_7 = renumber fromEdit EditMir.body_4 ∧
  EraseMir.body_6 = renumber fromEdit EditMir.body_5 ∧
  EraseMir.body_12 = renumber fromEdit EditMir.body_8 ∧
  EraseMir.body_9 = renumber fromEdit EditMir.body_9 ∧
  EraseMir.body_5 = renumber fromEdit EditMir.body_10 ∧
  EraseMir.body_4 = renumber fromEdit EditMir.body_11 ∧
  EraseMir.body_8 = renumber fromEdit EditMir.body_12 ∧
  EraseMir.body_14 = renumber fromEdit EditMir.body_13

def arg (c : Config) (page : Bytes) :=
  Data.fields [.page page, width c.keyWidth, width c.valueWidth]

def view (c : Config) (page : Bytes) (n : Nat) :=
  Data.fields [.page page, width c.keyWidth, width c.valueWidth, .word n]

def number (v : Nat) := Data.tagged 1 [.word v]

def fetch (c : Config) (page : Bytes) (n : Nat) :=
  Event.call 2 [.page page, width c.keyWidth, width c.valueWidth] (view c page n)

def size (c : Config) (page : Bytes) (n limit : Nat) :=
  let a := view c page n
  Trace EraseMir.body_12 [a]
    [.call 3 [a] (.word n), .call 7 [a, .word (n - 1)] (number limit)]
    (.word limit)

def Accessors : Prop :=
  FromRead ∧ FromEdit ∧
  ∀ c s p xs page, leaf c s p xs → s p = some page →
    size c page xs.length (leafSize c xs)

def writeEnd (key : Bool) (m : Data) (i d : Nat) :=
  Event.call (if key then 8 else 9)
    [m, .word i, .signed (-Int.ofNat d)] Dispatch.unit

def updates (m : Data) (dk dv i : Nat) : Nat → List Dispatch.Event
  | 0 => []
  | n + 1 =>
    writeEnd true m i dk :: writeEnd false m i dv ::
      updates m dk dv (i + 1) n

namespace Single
open RemoveTail

def reads (a : Plan) (page : Bytes) :=
  let v := view a.c page a.n
  let atRow := [v, Data.word a.i]
  [fetch a.c page a.n, .call 3 [v] (.word a.n),
   .call 4 atRow (number a.row.key.start), .call 5 atRow (number a.row.key.stop),
   .call 6 atRow (number a.row.value.start), .call 7 atRow (number a.row.value.stop),
   .call 3 [v] (.word a.n), .call 7 [v, .word (a.n - 1)] (number a.limit)]

def slots (a : Plan) (page : Bytes) :=
  [(1, arg a.c page), (2, Data.word a.i), (7, .word a.n),
   (18, .word a.row.key.start), (22, .word a.row.key.stop),
   (26, .word a.row.value.start), (30, .word a.row.value.stop),
   (34, .word a.limit)]

def saved (a : Plan) (page : Bytes) :=
  slots a page ++ [(41, Data.word a.kw), (44, .word a.vw)]

def first (a : Plan) := a.kw + a.vw
def middle (a : Plan) := first a + a.row.key.len
def last (a : Plan) := middle a + a.row.value.len

def back (a : Plan) (page : Bytes) :=
  updates (arg a.c page) (middle a) (last a) (a.i + 1) (a.n - (a.i + 1))

abbrev Reach (a : Plan) (page : Bytes) :=
  Before EraseMir.body_0 52 7 (saved a page)

def Removing (a : Plan) (page : Bytes) :=
  let m := arg a.c page
  Reach a page 0 (init [m, .word a.i])
    (reads a page ++ (updates m (first a) (middle a) 0 a.i ++ back a page))

def Law : Prop :=
  ∀ c s p xs page i, leaf c s p xs → s p = some page →
    page.length < 2 ^ 63 → 1 < xs.length → i < xs.length →
    let d : Removal := ⟨i, field (keyStart c xs.length) (xs.map Prod.fst) i,
      field (valueStart c xs) (xs.map Prod.snd) i⟩
    Removing ⟨c, xs.length, leafSize c xs, d⟩ page

end Single
end EraseRoute
