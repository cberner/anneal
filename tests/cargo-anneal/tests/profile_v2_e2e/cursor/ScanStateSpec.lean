-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanRunSpec

namespace Scan
open Spec

-- Representation of the inputs and observable fields. The table's
-- transaction guard, cached page, checksum and length are not inspected
-- by range_bounds. Distinct tokens stand for those fields.
def header (p : Page) := Data.fields [.number p, .hidden 2, .hidden 3]

def table (root : Option Page) :=
  let h := match root with
    | none => absent
    | some p => present (header p)
  Data.shared (.fields [.resolver, .hidden 0, .hidden 1, h, .hint, unit, unit])

def bound (e : Endpoint Bytes) : Data :=
  let index := match e with
    | .included _ => 0
    | .excluded _ => 1
    | .unbounded => 2
  let fields := match e with
    | .included bs | .excluded bs => [Data.vector bs]
    | .unbounded => []
  .tag index fields

def gap (g : Gap Bytes) : Data :=
  let index := match g with
    | .start => 0
    | .past => 1
    | .before _ => 2
    | .afterKey _ => 3
  let fields := match g with
    | .before bs | .afterKey bs => [query bs]
    | _ => []
  .tag index fields

def side (d : Side) : Data := .tag (match d with | .front => 0 | .back => 1) []

def cursorValue (root : Page) (path : List Frame) (leaf : Data) (failed : Bool) :=
  Data.fields [.number root, .frames path, leaf, .resolver, .hint, flag failed, unit, unit]

def cursor (root : Page) (x : Focus) :=
  cursorValue root x.path (present (leafValue x.tip)) false

def fresh (root : Page) := cursorValue root [] absent false

def pending := Data.tag 0 []
def active (v : Data) := Data.tag 1 [v]
def exhausted := Data.tag 2 []

def slot (root : Page) : End → Data
  | .pending => pending
  | .active x => active (cursor root x)

def range (root lo hi front back : Data) (failed : Bool) :=
  Data.fields [root, lo, hi, .resolver, .hint, front, back, flag failed]

def opened (root : Page) (a b : Endpoint Bytes) (front back : End) :=
  range (present (.number root)) (bound a) (bound b)
    (slot root front) (slot root back) false

def closed (lo hi : Data) := range absent lo hi exhausted exhausted false

def empty := closed (bound .unbounded) (bound .unbounded)

def returnedItem (g : Guard) := present (ok g.data)
def returnedError (p : Page) := present (err (.failure p))
def latched := present (err previous)

def iterator : Side → Method
  | .front => .next
  | .back => .nextBack

end Scan
