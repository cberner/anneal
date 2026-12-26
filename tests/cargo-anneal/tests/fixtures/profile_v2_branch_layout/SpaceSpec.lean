-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpaceMir
import LeafEditSpec

namespace Space
open Spec Trusted.MirAst Trusted.MirSemantics SpaceMir

-- Program points immediately after a length query or an accessor.
-- Leave the other live locals, caller frames and allocations arbitrary.
structure Context where
  state : StateTb
  locals : Nat → LocalSlot
  tags : Nat → TbTagVal
  moved : Nat → Option Val
  id : Nat
  dst : Option Place
  target : Option Nat

def keep (h : Context) (start len : Nat) :=
  (List.range' start len).map h.locals

def temp (v : Val) := LocalSlot.immediate (some v)
-- A reference argument dies just after each query.
def previous (h : Context) (i : Nat) := LocalSlot.immediate (h.moved i)
def blank := LocalSlot.immediate none
def wide (n : Nat) := Val.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩
noncomputable def signed (d : Int) : Val :=
  .scalar ⟨.isize, true, truncateBits .isize (bvOfInt 128 d)⟩

def point (h : Context) (fn block : Nat) (slots : List LocalSlot) : StateTb :=
  -- The captured call and coreCall results consumed by the arithmetic
  -- are scalars. Their tags have no pointer structure.
  let tags := (List.range' 0 (if fn = 0 then 66 else 56)).map fun i =>
    if (if fn = 0 then [15, 22, 25, 26, 29, 30, 34, 37, 38, 40, 44, 49, 57]
        else [12, 13, 17, 20, 26, 29, 36, 38, 44]).contains i
    then TbTagVal.none else h.tags i
  let f := FrameTb.mk h.id
    { defId := fn, blockIdx := block, stmtIdx := 0,
      locals := slots, retDst? := h.dst, retTarget? := h.target } tags
  { h.state with frames := f :: h.state.frames }

-- Follow the evaluator until the given assignment or decision.
-- StorageDead on the accessor and function return follow this point.
def At (h : Context) (fn bb stmt dst : Nat) (v : Val) (s : StateTb) : Prop :=
  s.mem = h.state.mem ∧ s.memTags = h.state.memTags ∧
    ∃ f, s.frames = f :: h.state.frames ∧ f.frame.defId = fn ∧
      f.frame.blockIdx = bb ∧ f.frame.stmtIdx = stmt ∧
      Trusted.MirSemantics.getElem? f.frame.locals dst = some (temp v)

def Segment (h : Context) (fn : Nat) (start : StateTb)
    (bb stmt dst : Nat) (v : Val) :=
  ∃ t, ReachesTbWith (entryProgForBody program fn) tbProgramMeta start t ∧
    At h fn bb stmt dst v t

-- Insert checks u16 occupancy before consulting the page order. The
-- final comparison takes the sum including both optional table slots.
def countStart (h : Context) (n : Nat) :=
  point h 0 3 ([blank] ++ keep h 1 13 ++
    [blank, temp (word n), previous h 16, .dead] ++ keep h 18 48)

def orderStart (h : Context) (order : Nat) :=
  point h 0 7 (keep h 0 20 ++
    [blank, blank, temp (pageVal ⟨0, 0, order⟩), previous h 23] ++ keep h 24 42)

def positionStart (h : Context) (i n : Nat) :=
  point h 0 9 ([blank] ++ keep h 1 23 ++
    [blank, temp (word i), temp (word n), previous h 27] ++ keep h 28 38)

def remainingStart (h : Context) (insert : Bool) (cap used : Nat) :=
  if insert then
    point h 0 16 (keep h 0 29 ++ [blank, temp (word cap)] ++ keep h 31 3 ++
      [temp (word used), previous h 35, blank] ++ keep h 37 29)
  else
    point h 1 5 (keep h 0 12 ++ [blank, temp (word cap)] ++ keep h 14 3 ++
      [temp (word used), previous h 18, blank] ++ keep h 20 36)

def growthStart (h : Context) (k v : Nat) :=
  point h 0 19 (keep h 0 37 ++ [blank, temp (word k), .dead, temp (word v),
    previous h 41, blank] ++ keep h 43 23)

def slotStart (h : Context) (key : Bool) (w : Option Nat) (delta : Nat) :=
  let head := keep h 0 37 ++ [temp (word delta)]
  let test := [temp .unit, temp (.bool w.isNone),
    previous h (if key then 45 else 50), .dead, blank]
  if key then point h 0 21 (head ++ keep h 38 5 ++ test ++ keep h 48 18)
  else point h 0 27 (head ++ keep h 38 10 ++ test ++ keep h 53 13)

def insertStart (h : Context) (used free delta : Nat) :=
  point h 0 33 ([blank] ++ keep h 1 28 ++ [temp (word free)] ++ keep h 30 7 ++
    [temp (word delta)] ++ keep h 38 15 ++
    [temp .unit, blank, blank, blank, temp (word used), previous h 58,
      .dead, .dead, blank, .dead, blank, .dead, .dead])

-- Replacement converts lengths to isize for the signed delta and
-- widens the page-size check to u64, subtracting the old length first.
def deltaStart (h : Context) (old new : Nat) :=
  point h 1 10 (keep h 0 20 ++ [temp (word old)] ++ keep h 21 5 ++
    [blank, blank, blank, temp (word new), previous h 30,
      .dead, .dead, .dead, blank] ++
    keep h 35 21)

def baseStart (h : Context) (used old : Nat) :=
  point h 1 16 (keep h 0 20 ++ [temp (word old)] ++ keep h 21 15 ++
    [blank, blank, temp (word used), previous h 39, .dead, .dead, blank] ++
    keep h 43 13)

noncomputable def replaceStart (h : Context) (base old new free : Nat) :=
  point h 1 18 ([blank] ++ keep h 1 11 ++ [temp (word free)] ++ keep h 13 7 ++
    [temp (word old)] ++ keep h 21 5 ++
    [temp (signed (LeafEdit.delta old new))] ++ keep h 27 8 ++
    [blank, temp (wide base)] ++ keep h 37 6 ++
    [blank, temp (word new), previous h 45, blank, .dead, .dead, .dead, .dead,
      blank, .dead, .dead, .dead, .dead])

-- A passed early guard transfers control to another block. A failed
-- count or position guard sets the result to false before cleanup.
def Goes (h : Context) (start : StateTb) (bb : Nat) :=
  ∃ t, ReachesTbWith (entryProgForBody program 0) tbProgramMeta start t ∧
    t.mem = h.state.mem ∧ t.memTags = h.state.memTags ∧
    ∃ f, t.frames = f :: h.state.frames ∧ f.frame.defId = 0 ∧
      f.frame.blockIdx = bb ∧ f.frame.stmtIdx = 0

def Early (h : Context) (n order i : Nat) :=
  (if 65535 ≤ n then Segment h 0 (countStart h n) 5 3 0 (.bool false)
   else Goes h (countStart h n) 6) ∧
  Goes h (orderStart h order) (if 0 < order then 8 else 12) ∧
  (if i < n then Segment h 0 (positionStart h i n) 10 3 0 (.bool false)
   else Goes h (positionStart h i n) 11)

def Remaining (h : Context) (insert : Bool) (cap used : Nat) :=
  Segment h (if insert then 0 else 1) (remainingStart h insert cap used)
    (if insert then 17 else 6) 1 (if insert then 29 else 12)
    (word (cap - used))

def Slot (h : Context) (key : Bool) (w : Option Nat) (n : Nat) :=
  Segment h 0 (slotStart h key w n) (if key then 26 else 32) 0 37
    (word (n + offsetBytes 1 w.isSome))

def InsertLaw : Prop :=
  ∀ c s p xs page i (k v : Bytes), leaf c s p xs → s p = some page →
    i ≤ xs.length → page.length < 2 ^ 63 → k.length + v.length ≤ 4026531840 →
    let n := LeafEdit.count page
    let used := LeafEdit.total c page
    let free := page.length - used
    let pair := k.length + v.length
    let delta := pair + LeafEdit.extra c
    let above := decide (4294967295 < used + delta)
    let answer := !above && decide (delta ≤ free)
    let early := decide (n < 65535) &&
      (!decide (0 < p.order) || decide (n ≤ i))
    ((early && answer) = true ↔ LeafEdit.sufficientInsert c p i k v page) ∧
      ∀ h, Early h n p.order i ∧ Remaining h true page.length used ∧
        Segment h 0 (growthStart h k.length v.length) 20 1 37 (word pair) ∧
        Slot h true c.keyWidth pair ∧
        Slot h false c.valueWidth (pair + offsetBytes 1 c.keyWidth.isSome) ∧
        Segment h 0 (insertStart h used free delta) (if above then 36 else 37)
          (if above then 3 else 10) 0 (.bool answer)

def ReplaceLaw : Prop :=
  ∀ c s p xs page i (v : Bytes), leaf c s p xs → s p = some page →
    i < xs.length → page.length < 2 ^ 63 → v.length < 2 ^ 63 →
    let used := LeafEdit.total c page
    let free := page.length - used
    let old := LeafEdit.valueAt c page (i + 1) - LeafEdit.valueAt c page i
    let base := used - old
    let new := v.length
    let above := decide (4294967295 < base + new)
    let answer := !above && decide (LeafEdit.delta old new ≤ Int.ofNat free)
    (answer = true ↔ LeafEdit.sufficientReplace c i v page) ∧
      ∀ h, Remaining h false page.length used ∧
        Segment h 1 (deltaStart h old new) 15 1 26
          (signed (LeafEdit.delta old new)) ∧
        Segment h 1 (baseStart h used old) 17 1 36 (wide base) ∧
        Segment h 1 (replaceStart h base old new free)
          (if above then 21 else 24) (if above then 3 else 2) 0 (.bool answer)

end Space
