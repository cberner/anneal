-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutTreeSpec

namespace MutCursor
open Spec
open Scan (Data ok absent present unit flag)

def Side.order : Side → Scan.Side
  | .right => .front
  | .left => .back

def Side.value (d : Side) := Scan.side d.order

def Side.reverse : Side → Side
  | .right => .left
  | .left => .right

def Side.slot (d : Side) (x : Scan.Focus) :=
  match d with
  | .right => x.tip.pos
  | .left => x.tip.pos - 1

def Side.has (d : Side) (x : Scan.Focus) :=
  match d with
  | .right => x.tip.pos < x.tip.len
  | .left => 0 < x.tip.pos

def Side.spent (d : Side) (l r : List Entry) :=
  match d with
  | .right => r = []
  | .left => l = []

def Side.shift (d : Side) (x : Scan.Focus) : Scan.Focus :=
  let n := match d with
    | .right => x.tip.pos + 1
    | .left => x.tip.pos - 1
  ⟨x.path, ⟨x.tip.page, n, x.tip.len⟩⟩

def focus (x : Scan.Focus) := Data.fields [.frames x.path, Scan.leafValue x.tip]

def checkRemoved (root pos : Data) (d : Side) : Event :=
  ⟨.checkRemoved, [.shared (clean root pos).cursor, d.value], unit, []⟩

def advance (root : Data) (x : Scan.Focus) (d : Side) (out : Data) (y : Scan.Focus) :
    Event :=
  ⟨.advance, [.mutable (clean root (position x)).cursor, d.value], out,
    [(clean root (position y)).cursor]⟩

-- With no deferred deletions and no coalescing run, closing the
-- exhausted leaf is a no-op. Check the remaining service against
-- move_to_adjacent_leaf, recording even a partially updated path on
-- a read failure. An outermost leaf remains in place.
def Adjacent (w : Scan.World) (d : Side) (x : Scan.Focus)
    (after : Scan.History) (out : Data) (path : List Scan.Frame) :=
  Scan.Trace w .moveLeaf [.mutable (.frames x.path), d.value, .mutable Scan.fetcher]
    (.live []) after out [.frames path, Scan.fetcher]

inductive Visit (a : Profile) (i : Image) (permit : Permit) (d : Side) :
    Data → Data → Data → List Event → Prop where
  | empty : Visit a i permit d absent absent (ok (flag false)) [checkRemoved i.root absent d]
  | localRow {x} (has : d.has x) :
    Visit a i permit d (position x) (position x) (ok (flag true))
      [checkRemoved i.root (position x) d]
  | edge {x} (spent : ¬d.has x)
      (endTree : Adjacent (a.world i.db permit) d x (.live []) (ok absent) x.path) :
    Visit a i permit d (position x) (position x) (ok (flag false))
      [checkRemoved i.root (position x) d, advance i.root x d (ok (flag false)) x]
  | cross {x y done} (spent : ¬d.has x)
      (step : Adjacent (a.world i.db permit) d x (.live done)
        (ok (present (Scan.leafValue y.tip))) y.path) (has : d.has y) :
    Visit a i permit d (position x) (position y) (ok (flag true))
      [checkRemoved i.root (position x) d, advance i.root x d (ok (flag true)) y]
  | fault {x past p path} (spent : ¬d.has x) (no : permit past p = false)
      (step : Adjacent (a.world i.db permit) d x (.failed past p)
        (Scan.err (.failure p)) path) (e : Error) :
    Visit a i permit d (position x) (position ⟨path, x.tip⟩) e.result
      [checkRemoved i.root (position x) d, advance i.root x d e.result ⟨path, x.tip⟩]

end MutCursor
