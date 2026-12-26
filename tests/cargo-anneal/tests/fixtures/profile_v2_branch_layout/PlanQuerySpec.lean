-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanMir
import DispatchSpec
import DispositionSpec

namespace PlanDelete
open Spec Dispatch LeafErase PageLog LeafEdit PlanMir Trusted.MirAst

def toPlan : DefId → DefId
  | 1 => 13
  | 2 => 11
  | 3 => 6
  | 7 => 15
  | 8 => 12
  | 9 => 14
  | i => i

def ToPlan : Prop :=
  PlanMir.body_13 = renumber toPlan ReadMir.body_1 ∧
  PlanMir.body_11 = renumber toPlan ReadMir.body_2 ∧
  PlanMir.body_6 = renumber toPlan ReadMir.body_3 ∧
  PlanMir.body_15 = renumber toPlan ReadMir.body_7 ∧
  PlanMir.body_12 = renumber toPlan ReadMir.body_8 ∧
  PlanMir.body_14 = renumber toPlan ReadMir.body_9

def view (c : Config) (page : Bytes) :=
  Data.fields [.page page, width c.keyWidth, width c.valueWidth,
    .word (count page)]

def indices (ids : List Nat) := Data.vector (ids.map Data.word)

def pair (c : Config) (page : Bytes) (i j : Nat) :=
  (valueAt c page j - valueAt c page i) + (keyAt c page j - keyAt c page i)

def rangeEvent (c : Config) (page : Bytes) (i j : Nat) :=
  Event.call 7 [view c page, .word i, .word j] (.word (pair c page i j))

def rangeEvents (c : Config) (page : Bytes) (ids : List Nat) :=
  let rd := view c page
  let n := count page
  ids.map (fun i => rangeEvent c page i (i + 1)) ++
    [.call 6 [rd] (.word n), .call 6 [rd] (.word n), rangeEvent c page 0 n]

def amount (c : Config) (page : Bytes) (ids : List Nat) :=
  removedBytes (PageLog.collect c page ids)

def retained (n bytes : Nat) := Data.fields [.word n, .word bytes]

-- The three results of plan_leaf_delete in declaration order.
def tag : Disposition → Nat
  | .delete => 0
  | .merge => 1
  | .rebuild => 2

def planned (c : Config) (n bytes : Nat) :=
  Data.fields [.word n, .tagged (tag (disposition c n bytes)) []]

def allocator (c : Config) :=
  Data.fields [.token 0, .token 1, .token 2, .word c.pageSize, .token 3]

def helper (c : Config) :=
  Data.fields [.alias 1000, allocator c, .token 5, .token 6, unit,
    unit, unit]

def budget (c : Config) (n bytes : Nat) : List Data :=
  [.word n, .word bytes, width c.keyWidth, width c.valueWidth]

def below (c : Config) (n bytes : Nat) :=
  Data.test (keyStart c n + bytes < Nat.div c.pageSize 3)

-- The two calls to Value::fixed_width supply the configured widths.
-- Distinct monomorphizations keep those calls distinguishable.
def choiceEvents (c : Config) (n bytes : Nat) : List Event :=
  if n = 0 then [] else
    [.call 2 [] (width c.keyWidth), .call 3 [] (width c.valueWidth),
     .call 4 [allocator c] (.word c.pageSize),
     .call 5 (budget c n bytes ++ [.word c.pageSize]) (below c n bytes)]

def Range (c : Config) (page : Bytes) (i j : Nat) :=
  let rd := view c page
  let args := [rd, .word i, .word j]
  let k := keyAt c page
  let v := valueAt c page
  let ke := Data.word (k j - k i)
  let ve := Data.word (v j - v i)
  let last := [rd, .word (j - 1)]
  let first := [rd, .word i]
  Run body_9 ve 0 (init args)
    [.call 11 last (.tagged 1 [.word (v j)]),
     .call 12 first (.tagged 1 [.word (v i)])] ∧
  Run body_10 ke 0 (init args)
    [.call 13 last (.tagged 1 [.word (k j)]),
     .call 14 first (.tagged 1 [.word (k i)])] ∧
  Run body_7 (.word (pair c page i j)) 0 (init args)
    [.call 9 args ve, .call 10 args ke]

def Threshold (c : Config) (n bytes : Nat) :=
  let args := budget c n bytes
  let pageSize := Data.word c.pageSize
  Run body_8 (.word (keyStart c n + bytes)) 0 (init args) [] ∧
  Run body_4 pageSize 0 (init [allocator c]) [] ∧
  Run body_5 (below c n bytes) 0 (init (args ++ [pageSize]))
    [.call 8 args (.word (keyStart c n + bytes))]

def Chosen (c : Config) (page : Bytes) (ids : List Nat) (n bytes : Nat) :=
  let args := [view c page, indices ids]
  let keep := retained n bytes
  Run body_1 keep 0 (init args) (rangeEvents c page ids) ∧
  Run body_0 (planned c n bytes) 0 (init (helper c :: args))
    (.call 1 args keep :: choiceEvents c n bytes)

def Law : Prop :=
  ToPlan ∧ DeleteLaw ∧
  ∀ c d s p xs page ids, Supported c → Disjoint d → Present c s d →
    d p = some (.leaf xs) → s p = some page → ids ≠ [] →
    Legal xs.length ids →
    let ys := survivors ids 0 xs
    Reads c s p (.leaf xs) ∧
    Range c page 0 (count page) ∧
    (∀ i, i ∈ ids → Range c page i (i + 1)) ∧
    Threshold c ys.length (payload ys) ∧
    Chosen c page ids ys.length (payload ys)

end PlanDelete
