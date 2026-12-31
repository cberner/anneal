-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutVisitSpec

namespace MutCursor
open Spec
open Scan (Data ok absent present unit flag)

-- Consume one neighbor. Peeking uses the same witness but retains
-- the original split. Crossing a leaf boundary need not undo a path
-- change when it leaves the rank of the gap unchanged.
inductive Take : Side → List Entry → List Entry → Entry → List Entry → List Entry → Prop where
  | next {l e r} : Take .right l (e :: r) e (l ++ [e]) r
  | prev {l e r} : Take .left (l ++ [e]) r e l (e :: r)

def raw (moving : Bool) (d : Side) : Method :=
  match moving, d with
  | false, .right => .right
  | false, .left => .left
  | true, .right => .forward
  | true, .left => .backward

def browse (moving : Bool) (d : Side) := if moving then change false d else peek d

def innerRead (moving : Bool) (d : Side) := if moving then act false d else inspect d

def useLeaf (moving : Bool) (d : Side) (x : Scan.Focus) :=
  if moving then d.shift x else x

def ref (g : Scan.Guard) :=
  Data.fields [.shared (.page g.page), g.key, g.value, unit, unit]

def access (p : Page) (lo hi : Nat) :=
  Data.fields [.tag 0 [.page p], .bits lo, .bits (hi - lo), absent, unit]

def guards (g : Scan.Guard) :=
  Data.fields [access g.page g.keyLo g.keyHi, access g.page g.valueLo g.valueHi]

def entryRef (y : Scan.Focus) (n : Nat) (g : Scan.Guard) : Event :=
  ⟨.entryRef, [.shared (Scan.leafValue y.tip), .bits n], ref g, []⟩

def toGuards (g : Scan.Guard) : Event := ⟨.toGuards, [.shared (ref g)], guards g, []⟩

-- The two field accesses use offsets in one allocation. Read the
-- returned AccessGuards through the captured value methods as long
-- as the caller holds the lease on that allocation.
def Delivers (a : Profile) (i : Image) (g : Scan.Guard) (e : Entry) :=
  ∃ bytes, i.db g.page = some bytes ∧
    Point.Delivers a.fixed (Point.guardAt ⟨g.page, bytes⟩ g.keyLo g.keyHi) e.1 ∧
    Point.Delivers a.fixed (Point.guardAt ⟨g.page, bytes⟩ g.valueLo g.valueHi) e.2

def Reads (a : Profile) (i : Image) (y : Scan.Focus) (n : Nat)
    (g : Scan.Guard) (e : Entry) :=
  let w := a.world i.db reliable
  Scan.Backed w g e ∧ Delivers a i g e ∧
    Scan.Trace w .entry [.shared (Scan.leafValue y.tip), .bits n] (.live []) (.live []) g.data []

inductive Seen (a : Profile) (i : Image) (allow : Permit) (moving : Bool) (d : Side)
    (pos : Data) (l r : List Entry) :
    Data → Data → List Entry → List Entry → List Event → Prop where
  | endTree {log} (stop : d.spent l r)
      (visit : Visit a i allow d pos pos (ok (flag false)) log) :
    Seen a i allow moving d pos l r absent pos l r log
  | row {x e u v g log}
      (visit : Visit a i allow d pos (position x) (ok (flag true)) log)
      (has : d.has x) (fits : x.tip.len < 65536)
      (take : Take d l r e u v)
      (read : Reads a i (useLeaf moving d x) (d.slot x) g e) :
    Seen a i allow moving d pos l r (present (guards g)) (position (useLeaf moving d x))
      (if moving then u else l) (if moving then v else r)
      (log ++ [entryRef (useLeaf moving d x) (d.slot x) g, toGuards g])

def Found (a : Profile) (i : Image) (moving : Bool) (d : Side)
    (pos : Data) (l r : List Entry) (allow : Permit) :=
  ∃ v next left right log, Seen a i allow moving d pos l r v next left right log ∧
    At a i next left right ∧
    Public (browse moving d) (clean i.root pos) [] (ok v) (clean i.root next) false log

structure Browsing : Prop where
  success : ∀ a i, Valid a i → ∀ pos l r, At a i pos l r →
    ∀ moving d, Found a i moving d pos l r reliable
  progress : ∀ a i, Valid a i → ∀ pos l r, At a i pos l r →
    ∀ moving d allow (e : Error), Found a i moving d pos l r allow ∨
      ∃ next log, Visit a i allow d pos next e.result log ∧
        Public (browse moving d) (clean i.root pos) [] e.result (clean i.root next) true log

end MutCursor
