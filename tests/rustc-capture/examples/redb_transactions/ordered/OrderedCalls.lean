-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedSpec
import PublicScan

namespace MVCC.OrderedCalls
open Isolation PublicMap TableBytes

abbrev Raw := Dispatch.Data

-- A caller can observe the result without a comparison to expected
-- rows. Read the interval from the page image in the AccessGuard.
-- Some none represents a miss. A failure is neither a miss nor a hit.
def value : Raw → Option (Option Blob)
  | .tagged 0 [.tagged 0 []] => some none
  | .tagged 0 [.tagged 1 [.fields [.tagged 0 [.fields [.page bs, _]],
        .word start, .word size, .tagged 0 [], .fields []]]] =>
    if start + size ≤ bs.length then some (some (decode ((bs.drop start).take size)))
    else none
  | _ => none

def PointCall (f : File) (s : Store) (root : Option Spec.View)
    (req : Point.ReadArgs) (k : Blob) (raw : Raw) :=
  let run := Point.Execution false f.format Spec.compareBytes (store s)
    (fun _ => none)
  match root with
  | none => run (Point.receiver req.hint Point.absent Point.absent) (encode k) raw
  | some t => ∃ bs, store s t.root = some bs ∧
      run (Point.cached req ⟨t.root, bs⟩ t.rows.length) (encode k) raw

def Points (f : File) (s : Store) (root : Option Spec.View) (k : Blob)
    (v : Option Blob) :=
  ∀ req, ∃ raw, value raw = some v ∧
    ∀ out, PointCall f s root req k out ↔ out = raw

noncomputable def reader (f : File) (s : Store) :=
  Ordered.reader false f.format Spec.compareBytes (store s)

def RangeCall (f : File) (s : Store) (root : Option Spec.View)
    (lo hi : Bound) (rev : Bool) (ds : List Bool) (out : List Scan.Data) :=
  let world := reader f s
  ∃ start, Scan.Starts world root (endpoint lo) (endpoint hi) start ∧
    Scan.Calls world start (.live []) (ds.map (PublicScan.side rev)) out

noncomputable def observe (f : File) (s : Store) (raw : Scan.Data) :=
  (Scan.observeReply (reader f s) raw).bind PublicScan.reply

def Ranges (f : File) (s : Store) (root : Option Spec.View)
    (lo hi : Bound) (rev : Bool) (xs : List Entry) :=
  ∀ ds, ∃ raw, raw.map (observe f s) = (consume xs ds).map some ∧
    ∀ out, RangeCall f s root lo hi rev ds out ↔ out = raw

def BoundOK (b : Bound) :=
  match b with
  | .unbounded => True
  | .included x | .excluded x => x.length < 2 ^ 63

structure Calls (f : File) (s : Store) (root : Option Spec.View) (xs : Rows) : Prop where
  full : Ordered.Reads false f.format Spec.compareBytes (store s) root xs
  point : ∀ k, Points f s root k (get xs k)
  bounds : ∀ lo hi, BoundOK lo → BoundOK hi →
    ∀ rev, Ranges f s root lo hi rev (scan xs lo hi rev)

def Law :=
  ∀ f s root xs, Ordered.Reads false f.format Spec.compareBytes (store s) root xs →
    Calls f s root xs

end MVCC.OrderedCalls
