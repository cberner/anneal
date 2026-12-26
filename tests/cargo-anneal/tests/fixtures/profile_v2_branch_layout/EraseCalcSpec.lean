-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BulkTailSpec

namespace EraseCalc
open Trusted.MirAst Trusted.MirSemantics Spec EraseMir

-- Resume a checked arithmetic operation with the two scalars supplied
-- by the page, ranges or preceding arithmetic. No other local is read.
-- Follow the overflow assertion and the move of the checked result.
def number (x : Nat) := LocalSlot.immediate (some (word x))

def point (s : StateTb) (fn bb pos : Nat) (args : List (Nat × Nat)) :=
  let n := if fn = 1 then 107 else if fn = 13 then 278 else 112
  let ls := args.foldl (fun xs p => xs.set p.1 (number p.2))
    (List.replicate n (LocalSlot.immediate none))
  let f := FrameTb.mk 1
    { defId := fn, blockIdx := bb, stmtIdx := pos, locals := ls,
      retDst? := none, retTarget? := none }
      (List.replicate n .none)
  { s with frames := f :: s.frames }

def At (s : StateTb) (fn bb pos dst : Nat) (v : Val) (t : StateTb) :=
  t.mem = s.mem ∧ t.memTags = s.memTags ∧
    ∃ f, t.frames = f :: s.frames ∧ f.frame.defId = fn ∧
      f.frame.blockIdx = bb ∧ f.frame.stmtIdx = pos ∧
      Trusted.MirSemantics.getElem? f.frame.locals dst =
        some (.immediate (some v))

def Segment (fn bb pos : Nat) (args : List (Nat × Nat))
    (target dst result : Nat) :=
  ∀ s, ∃ t, ReachesTbWith (entryProgForBody program fn) tbProgramMeta
    (point s fn bb pos args) t ∧ At s fn target 1 dst (word result) t

def collectKey (x y : Nat) :=
  Segment 1 30 1 [(47, x), (67, y)] 31 47 (x + y)

def collectValue (x y : Nat) :=
  Segment 1 32 1 [(48, x), (70, y)] 33 48 (x + y)

def subtractCount (x y : Nat) :=
  Segment 13 43 1 [(86, x), (87, y)] 44 85 (x - y)

def sumWidths (x y : Nat) :=
  Segment 13 44 9 [(92, x), (93, y)] 45 91 (x + y)

def timesCount (x y : Nat) :=
  Segment 13 46 1 [(91, x), (95, y)] 47 90 (x * y)

def keyProduct (x y : Nat) :=
  Segment 13 54 9 [(121, x), (122, y)] 56 120 (x * y)

def keyStartAt (y : Nat) :=
  Segment 13 56 3 [(120, y)] 57 119 (4 + y)

def keyStopAt (x y : Nat) :=
  Segment 13 57 22 [(134, x), (135, y)] 58 133 (x + y)

def baseProduct (x y : Nat) :=
  Segment 13 62 7 [(142, x), (143, y)] 63 141 (x * y)

def valueBase (y : Nat) :=
  Segment 13 63 3 [(141, y)] 64 140 (4 + y)

def valueProduct (x y : Nat) :=
  Segment 13 68 11 [(159, x), (160, y)] 70 158 (x * y)

def valueStartAt (x y : Nat) :=
  Segment 13 70 3 [(157, x), (158, y)] 71 156 (x + y)

def valueStopAt (x y : Nat) :=
  Segment 13 71 23 [(172, x), (173, y)] 72 171 (x + y)

def scanKey (x y : Nat) :=
  Segment 16 12 1 [(5, x), (33, y)] 13 5 (x + y)

def scanValue (x y : Nat) :=
  Segment 16 15 1 [(6, x), (40, y)] 16 6 (x + y)

def scanIndex (x : Nat) :=
  Segment 16 16 3 [(4, x)] 17 4 (x + 1)

def keyShift (x y : Nat) :=
  Segment 16 22 9 [(55, x), (56, y)] 23 54 (x + y)

def valueFixed (x y : Nat) :=
  Segment 16 31 10 [(70, x), (71, y)] 32 69 (x + y)

def valueShift (x y : Nat) :=
  Segment 16 32 5 [(69, x), (73, y)] 33 68 (x + y)

noncomputable def negative (x : Nat) : Val :=
  .scalar ⟨.isize, true, truncateBits .isize (bvOfInt 128 (-Int.ofNat x))⟩

def Negated (bb src dst x : Nat) :=
  ∀ s, ∃ t, ReachesTbWith (entryProgForBody program 16) tbProgramMeta
    (point s 16 bb 3 [(src, x)]) t ∧
    At s 16 (bb + 3) 1 dst (negative x) t

-- At each removal the collector and offset pass add the lengths of
-- the same two entry ranges. At each survivor the pass shifts variable
-- ends by the number of bytes lost before that end.
def Totals (ds : List LeafErase.Removal) :=
  ∀ pre d rest, ds = pre ++ d :: rest →
    let k := LeafErase.total LeafErase.Removal.key pre
    let v := LeafErase.total LeafErase.Removal.value pre
    collectKey k d.key.len ∧ collectValue v d.value.len ∧
    scanKey k d.key.len ∧ scanValue v d.value.len ∧ scanIndex pre.length

def Deltas (c : Config) (ds : List LeafErase.Removal) :=
  ∀ pre rest, ds = pre ++ rest →
    let p := LeafErase.ptrBytes c ds.length
    let k := LeafErase.total LeafErase.Removal.key pre
    let b := LeafErase.total LeafErase.Removal.key ds
    let v := LeafErase.total LeafErase.Removal.value pre
    (c.keyWidth = none → keyShift p k ∧ Negated 23 54 51 (p + k)) ∧
    (c.valueWidth = none → valueFixed p b ∧ valueShift (p + b) v ∧
      Negated 33 68 65 (p + b + v))

-- A bulk delete omits the table loops for fixed columns. Check
-- addresses for every legal index, whether or not it is removed.
def Tables (c : Config) (n m : Nat) :=
  let k := LeafErase.stride c.keyWidth
  let v := LeafErase.stride c.valueWidth
  let base := 4 + k * n
  subtractCount n m ∧ sumWidths k v ∧ timesCount (k + v) m ∧
    (c.valueWidth = none → baseProduct k n ∧ valueBase (k * n)) ∧
    ∀ i, i < n →
      (c.keyWidth = none → keyProduct k i ∧ keyStartAt (k * i) ∧
        keyStopAt (4 + k * i) k) ∧
      (c.valueWidth = none → valueProduct v i ∧ valueStartAt base (v * i) ∧
        valueStopAt (base + v * i) v)

def Checks (c : Config) (n : Nat) (ds : List LeafErase.Removal) :=
  Tables c n ds.length ∧ Totals ds ∧ Deltas c ds

end EraseCalc
