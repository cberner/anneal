-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutWrapperSpec
import ScanStateSpec

namespace MutCursor
open Spec
open Scan (Data query absent ok)

def input : Endpoint Bytes → Data
  | .included k => .tag 0 [.bytes k]
  | .excluded k => .tag 1 [.bytes k]
  | .unbounded => .tag 2 []

def slice : Endpoint Bytes → Data
  | .included k => .tag 0 [query k]
  | .excluded k => .tag 1 [query k]
  | .unbounded => .tag 2 []

def boundary (high : Bool) (b : Endpoint Bytes) :=
  if high then upper b else lower b

def create (high : Bool) : Method := if high then .upper else .lower

def get (p : Page) (result : Data) : Event :=
  ⟨.getPage, [.shared .resolver, .number p, .tag 0 []], result, []⟩

def reader := Data.tag 119 [.shared .resolver]

def descend (p : Page) (g : Gap Bytes) (result : Data)
    (path : List Scan.Frame) : Event :=
  ⟨.descend, [.page p, Scan.gap g, .mutable (.frames []), .mutable reader],
    result, [.frames path, reader]⟩

def descent (p : Page) (g : Gap Bytes) (x : Scan.Focus) :=
  [get p (ok (.page p)), descend p g (ok (Scan.leafValue x.tip)) x.path]

-- A failed descent drops the local path, even if the read failed
-- after several successful page fetches. No partial position escapes.
inductive Fault (p : Page) (g : Gap Bytes) (e : Error) : List Event → Prop where
  | root : Fault p g e [get p e.result]
  | below (path : List Scan.Frame) :
    Fault p g e [get p (ok (.page p)), descend p g e.result path]

def Open (high : Bool) (root : Data) (b : Endpoint Bytes) (out : Data)
    (log : List Event) :=
  Returns (create high) [.mutable (table root), input b] out [table root] log

end MutCursor
