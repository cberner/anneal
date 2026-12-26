-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanQuerySpec
import FlowSitesSpec

namespace TreeFlow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

def success (value : Data) := Data.tagged 0 [value]
def absent := Data.tagged 0 []
def present (value : Data) := Data.tagged 1 [value]
def boolean (b : Bool) := Data.word (if b then 1 else 0)
def guard (i : Nat) := Data.fields [.token i, unit]
def num (p : Page) := Data.fields [.word p.region, .word p.index, .word p.order]
def immutable (p : Page) (page : Bytes) := Data.fields [.page page, num p]
def writable (p : Page) := Data.fields [.token 7, num p, unit]
def leafBuilder := Data.fields [.token 8, unit]
def branchBuilder := Data.fields [.token 9, unit]
def tracking := Data.token 6
def amountKept (page : Bytes) (ids : List Nat) :=
  LeafEdit.count page - ids.length

def subtree (p : Page) := Data.tagged 0 [num p]
def gone := Data.tagged 1 []
def one (i : Nat) := Data.tagged 0 [.word i]
def many (ids : List Nat) := Data.tagged 1 [indices ids]
def pendingLeaf (page : Bytes) (del : Data) := Data.tagged 2 [.bytes page, del]
def pendingBranch (children keys : List Data) :=
  Data.tagged 3 [.vector children, .vector keys]
def collapse (p : Page) (sum : Nat) := Data.tagged 4 [num p, .word sum]

def opened (c : Config) (p : Page) (page : Bytes) : List Event :=
  [.call Site.memory [immutable p page] (.page page),
   .call Site.keyWidth [] (width c.keyWidth), .call Site.valueWidth [] (width c.valueWidth),
   .call Site.newLeafView [.page page, width c.keyWidth, width c.valueWidth] (view c page)]

def newLeaf (c : Config) (n : Nat) :=
  Event.call Site.newLeaf [allocator c, tracking, .word n, width c.keyWidth,
    width c.valueWidth] leafBuilder

def released (c : Config) (p : Page) :=
  Event.call Site.release [helper c, num p] unit

-- q names a new allocation. It is consulted only by Rebuild without
-- an in-place write. It cannot change the input page or the decision.
structure Cut where
  c : Config
  p : Page
  page : Bytes
  ids : List Nat
  q : Page

namespace Cut

def n (a : Cut) := LeafEdit.count a.page
def kept (a : Cut) := amountKept a.page a.ids
def bytes (a : Cut) := columnBytes a.c a.page - amount a.c a.page a.ids
def rd (a : Cut) := view a.c a.page
def old (a : Cut) := immutable a.p a.page
def ix (a : Cut) := indices a.ids
def choice (a : Cut) := disposition a.c a.kept a.bytes
def result (a : Cut) (d : Disposition) :=
  Data.fields [.word a.kept, .tagged (tag d) []]

def outcome (a : Cut) (selector : Data) : Disposition → Data
  | .delete => gone
  | .merge => pendingLeaf a.page selector
  | .rebuild => subtree a.q

def fast (allow own : Bool) : Disposition → Bool
  | .rebuild => allow && own
  | _ => false

def completed (a : Cut) (selector : Data) (allow own : Bool) (d : Disposition) :=
  if fast allow own d then subtree a.p else a.outcome selector d

def decideCall (a : Cut) (d : Disposition) :=
  Event.call Site.plan [helper a.c, a.rd, a.ix] (a.result d)

def readNumber (a : Cut) := Event.call Site.number [a.old] (num a.p)

def permission (a : Cut) (own : Bool) :=
  Event.call Site.uncommitted [allocator a.c, num a.p] (boolean own)

def compare (d : Disposition) :=
  Event.call Site.samePlan [.tagged (tag d) [], .word 2] (.test (tag d = 2))

def rebuild (a : Cut) :=
  Event.call Site.buildExcept [helper a.c, a.rd, .word a.kept, a.ix] (success (num a.q))

def shared (a : Cut) := Event.call Site.share [a.old] (.bytes a.page)

def prepare (a : Cut) :=
  Event.call Site.getMutable [allocator a.c, num a.p] (success (writable a.p))

end Cut

end TreeFlow
