-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedBounds
import Lex

namespace MVCC.TypedBounds.Client
open Isolation PublicMap TableBytes TreeStorage OrderedCalls OrderedTrees

-- A singleton with two inclusive endpoints includes the empty byte
-- key even when the value slice is also empty.
def empty : Slice := ⟨[], by decide⟩

theorem includeEmpty {f v s t} (both : Both f v s t)
    (found : Ordered.atKey codec v empty = some []) :
    ∃ ys, (empty, []) ∈ ys ∧
      Ranges f s v (.included []) (.included []) false (results ys false) ∧
      Ranges f t v (.included []) (.included []) true (results ys true) := by
  obtain ⟨ys, _, hits, _, calls⟩ := both.range (.included empty) (.included empty)
  exact ⟨ys, (hits _ _).mpr ⟨found, Or.inl rfl, Or.inl rfl⟩, (calls false).1, (calls true).2⟩

theorem exclusive {f v s t} (both : Both f v s t) (k : Slice) :
    ∃ ys, (∀ bs, (k, bs) ∉ ys) ∧
      ∀ rev, Ranges f s v (.excluded k.bytes) .unbounded rev (results ys rev) ∧
        Ranges f t v (.excluded k.bytes) .unbounded rev (results ys rev) := by
  obtain ⟨ys, _, hits, _, calls⟩ := both.range (.excluded k) .unbounded
  refine ⟨ys, ?_, calls⟩
  intro bs mem
  have bad := ((hits _ _).mp mem).2.1
  change Spec.compareBytes (encode k.bytes) (encode k.bytes) = .less at bad
  rw [((ByteKeys.total f.layout).equal _ _).mpr rfl] at bad
  cases bad

-- Compare the decoded replies, even across different capture profiles
-- and storage versions. Include exhaustion and interleaved calls.
def Replied (f : File) (s : Store) (v : Option Spec.View) (q : Input)
    (tb rev : Bool) (ds : List Bool) (raw : List Scan.Data) :=
  let w := reader f s
  ∃ cur, Scan.Typed.Opens (Scan.Typed.program tb) q.arg w v cur ∧
    Scan.Calls w cur (.live []) (ds.map (PublicScan.side rev)) raw

theorem replies {f s v q} (opened : Opened f s v q) (tb rev : Bool) (ds : List Bool) :
    ∃ raw, Replied f s v q tb rev ds raw ∧
      raw.map (observe f s) =
        (consume (scan (DirectoryMap.rows v) q.lo q.hi rev) ds).map some ∧
      ∀ out, Replied f s v q tb rev ds out → out = raw := by
  obtain ⟨start, raw, begin, seen, _, only⟩ := opened rev ds
  refine ⟨raw, ⟨start, begin tb, (only tb _ _ (begin tb)).mpr rfl⟩, seen, ?_⟩
  rintro out ⟨cur, ok, ran⟩
  exact (only tb cur out ok).mp ran

theorem compare {f s t v} (both : Both f v s t) (q : Input) (rev : Bool) (ds : List Bool) :
    ∃ left right, Replied f s v q true rev ds left ∧ Replied f t v q false rev ds right ∧
      left.map (observe f s) = right.map (observe f t) := by
  obtain ⟨one, two⟩ := both.opens q
  obtain ⟨l, a, x, _⟩ := replies one true rev ds
  obtain ⟨r, b, y, _⟩ := replies two false rev ds
  exact ⟨l, r, a, b, x.trans y.symm⟩

end MVCC.TypedBounds.Client
