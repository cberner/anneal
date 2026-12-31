-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutReadSpec
import SpliceTreeSpec

namespace MutCursor
open Spec
open Scan (Data ok absent present unit flag)

-- Save the gap in the original tree. Rows outside this leaf are
-- never copied into the replacement buffer. The empty tree has no
-- focus, even when an insertion is already pending.
structure Home where
  focus : Option Scan.Focus
  page : Bytes
  earlier : List Entry
  left : List Entry
  right : List Entry
  later : List Entry

def Home.pos (h : Home) := match h.focus with
  | none => absent
  | some x => position x

def Home.front (h : Home) := h.earlier ++ h.left
def Home.back (h : Home) := h.right ++ h.later
def Home.localRows (h : Home) := h.left ++ h.right

def Home.gap (h : Home) (xs : List Entry) : TreeEdit.Flush.Gap :=
  ⟨h.earlier, h.left, xs, h.right, h.later⟩

def Home.live (h : Home) (desc : Bool) (xs : List Entry) : InsertRun.State :=
  ⟨desc, h.earlier, h.left, xs, h.back⟩

def vacantHome : Home := ⟨none, [], [], [], [], []⟩

def Local (a : Profile) (i : Image) (h : Home) :=
  match h.focus with
  | none => i.view = none ∧ h = vacantHome
  | some x =>
    i.db x.tip.page = some h.page ∧ Fields.LeafFields a.cfg h.page h.localRows ∧
      x.tip.pos = h.left.length ∧ x.tip.len = h.localRows.length

structure Anchored (a : Profile) (i : Image) (h : Home) : Prop where
  gap : At a i h.pos h.front h.back
  leaf : Local a i h
  first : h.left = [] → h.earlier = []

def direction (desc : Bool) := Data.tag (if desc then 1 else 0) []

def keyCopy : Option Entry → Data
  | none => absent
  | some e => present (.vector e.1)

def contentsOf (desc : Bool) (next prev : Data) (buf : Data) (n : Nat) :=
  Data.fields [direction desc, next, prev, buf, .bits n]

def payload (s : InsertRun.State) :=
  contentsOf s.descending (keyCopy s.right.head?) (keyCopy s.before.getLast?)
    (buffer s.buffer) s.pending.length

def running (root pos : Data) (s : InsertRun.State) : State :=
  ⟨root, pos, present (box (payload s)), absent, false⟩

def Home.cursor (h : Home) (i : Image) (desc : Bool) (xs : List Entry) :=
  running i.root h.pos (h.live desc xs)

def accessor (c : Config) (p : Page) (page : Bytes) (xs : List Entry) : List Event :=
  [⟨.memory, [.shared (.page p)], .shared (.bytes page), []⟩,
   ⟨.width, [], .width c.keyWidth, []⟩, ⟨.width, [], .width c.valueWidth, []⟩,
   ⟨.access, [.shared (.bytes page), .width c.keyWidth, .width c.valueWidth],
     .leaf p page xs, []⟩]

def extend (p : Page) (page : Bytes) (xs : List Entry) (lo hi : Nat)
    (back : Bool) (before after : List Entry) : Event :=
  ⟨.extend, [.mutable (buffer before), .shared (.leaf p page xs),
    .fields [.bits lo, .bits hi], flag back], unit, [buffer after]⟩

def prefixLog (a : Profile) (h : Home) (desc : Bool) : List Event :=
  match desc, h.focus with
  | false, some x => accessor a.cfg x.tip.page h.page h.localRows ++
      [extend x.tip.page h.page h.localRows 0 x.tip.pos true [] h.left]
  | _, _ => []

end MutCursor
