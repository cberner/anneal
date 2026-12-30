-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedCalls
import SchemaCalls

namespace MVCC.OrderedTrees
open Isolation PublicMap TableBytes TreeStorage OrderedCalls

-- The byte representation has the slice length limit of the target.
-- This includes zero-length keys and values. All bounds passed to
-- seek and range have the same limit.
structure Key where
  bytes : Blob
  small : bytes.length < 2 ^ 63

noncomputable def codec : Ordered.Encoding Key :=
  ⟨fun k => encode k.bytes,
    fun k q => Spec.compareBytes (encode k.bytes) (encode q.bytes) = .less⟩

-- Read a typed table descriptor through the directory's own get,
-- including the bytes returned in the access guard. The outer none
-- covers a miss and a rejected descriptor. Some none opens a table.
def openResult (raw : Raw) :=
  (value raw).bind fun v => v.bind fun bytes => read (encode bytes)

def Directory (f : File) (s : Store) (r : Root) :=
  ∃ h v, Holds f.format s r h v

def Resolves (f : File) (s : Store) (r : Root) (v : Option Spec.View) :=
  Calls f s v (DirectoryMap.rows v) ∧
  ∀ req, (∃ raw, PointCall f s v req f.name raw) ∧
    ∀ raw, PointCall f s v req f.name raw →
      openResult raw = (api f).resolve s r

-- The starting path and previous failure flag can be arbitrary.
-- A reliable resolver must reconstruct the actual path and the
-- two sides of the cut in this particular version of the tree.
def Positioned (f : File) (s : Store) (h : Nat) (t : Spec.View) :=
  let w := reader f s
  ∀ seek : Gap.Seek, BoundOK seek.bound →
  ∀ path old failed past,
    let pos := PublicScan.position seek
    let before := Scan.cursorValue t.root path (Scan.priorLeaf old) failed
    ∃ focus l r done,
      t.rows = l ++ r ∧ Scan.Cut Spec.compareBytes pos l r ∧
      Scan.AtGap f.format (store s) h t focus l r ∧ Scan.Down w pos t.root focus ∧
      Scan.Trace w .seek [.mutable before, Scan.gap pos] (.live past) (.live done)
        (Scan.ok Scan.unit) [Scan.cursor t.root focus] ∧
      Gap.start (api f) t.rows seek = PublicScan.cursor l r

structure Available (f : File) (s : Store) (h : Nat)
    (v : Option Spec.View) (xs : Rows) : Prop where
  calls : Calls f s v xs
  seek : ∀ t, v = some t → Positioned f s h t

structure Reader (f : File) : Prop where
  bytes : Ordered.Faithful f.format codec
  typed : Ordered.Client codec f.format Spec.compareBytes
  constructors : Ordered.Constructors
  directory : ∀ s r h v, Holds f.format s r h v → Resolves f s r v
  table : ∀ s r h v xs, Holds f.format s r h v → DirectoryMap.rows v = xs →
    Available f s h v xs

def Law := SchemaCalls.Law ∧ ∀ f, Reader f

end MVCC.OrderedTrees
