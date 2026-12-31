-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ServiceRunSpec
import TableApiEditSpec

namespace TableProgress
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog Update

-- Bind the public call to the same two return slots as the recursive
-- controller, rather than assuming that a completed child is available.
-- Sizes are checked before there is any demand for a storage grant.
def Fits (k v : Bytes) := TableApi.checkedSize k.length v.length = Point.ok unit

def Applied (f : Bool) (c : Config) (root : Data) (k v : Bytes) (old : Data) :=
  TableApi.Insert f c root k v old ∧
  ∀ name,
    let a := Point.asValue f k
    let b := Point.asValue f v
    let check := TableApi.validate k v (TableApi.checkedSize k.length v.length)
    let put := TableApi.inserting c root a b (Point.ok (.fields [old, guard 0]))
    TableApi.Run .writeInsert [TableApi.writeTable name c root, a, b]
      [check, TableApi.setup c root, put, TableApi.merge] (Point.ok old)

-- A rejection follows the actual first failing size test. No backend
-- precondition is needed and no write or destructor service occurs.
def Validation := ∀ f k v, Point.typed f k → Point.typed f v → ∀ c root,
  TableApi.WriteErrors f c root k v ∧
  (Fits k v ∨ ∃ e, TableApi.checkedSize k.length v.length = Point.err e ∧
    ∀ name, TableApi.Run .writeInsert [TableApi.writeTable name c root,
      Point.asValue f k, Point.asValue f v] [TableApi.validate k v (Point.err e)] (Point.err e))

def Added (f : Bool) (c : Config) (root : Data) (k v : Bytes) (visit : Call.Visit) :=
  ∃ old, visit.inner.value = Point.ok (.fields [old, guard 0]) ∧
    visit.outer.value = Point.ok old ∧ Applied f c root k v old

def Removed (f : Bool) (c : Config) (root : Data) (k : Bytes) (visit : Call.Visit) :=
  ∃ old, visit.inner.value = Point.ok old ∧ visit.outer.value = Point.ok old ∧
    TableApi.Remove f c root k old

def Add (f : Bool) (c : Config) (cmp : Compare) (pick : Separator) (b : Direct.Instance) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ h t (supply : Feed.Supply) sum k v,
      Starts c d (a.read x) h t → Reach.Limits d t → Input c k v →
      Point.typed f k → Point.typed f v → Fits k v →
      Feed.reserveInsert supply pick d (a.read x) c cmp h t.root sum k v →
      let before := Point.present (header t.root sum.toNat t.rows.length)
      let old := lookup k t.rows
      ∃ w g ps, ∃ i : Call.Insertion σ,
        Direct.Primitive.Returns (Direct.Primitive.insert (supply.input c cmp) pick d
          (a.read x) c h t.root sum k v) (w, g) ∧
        w.up.ids.length = h + 1 ∧ w.up.a.c = c ∧ w.up.a.p = t.root ∧
        w.up.a.k = k ∧ w.up.a.v = v ∧ w.up.a.sum = sum ∧
        Call.inserting f b t.rows.length w.up.a g.p ps i.visit ∧
        Direct.Run a c x (w.up.rs ++ (w.up.install g).2) i.after ∧
        Added f c before k v i.visit ∧ Call.Reads f (a.read i.after) i.visit.outer.value old ∧
        Output f c cmp (a.read x) h (some t) k (some v) old (a.read i.after)
          (some (w.up.install g).1) (w.up.r.length t.rows.length)

-- Count the parents, not the writes. A sibling repair can issue several
-- writes in one frame. The delayed leaf erase belongs to guard release.
def Cut (f : Bool) (c : Config) (cmp : Compare) (pick : Separator) (b : Direct.Instance) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ h t (supply : Feed.Supply) k (sum : BitVec 128),
      Starts c d (a.read x) h t → Point.typed f k → Reach.Limits d t →
      lookup k t.rows ≠ none → Feed.reserveDelete supply pick d (a.read x) c cmp h t.root k →
      let n := t.rows.length
      let before := Point.present (header t.root sum.toNat n)
      ∃ j w g route guard, ∃ r : Call.Deletion σ,
        Direct.Primitive.Returns (Direct.Primitive.delete (supply.input c cmp) pick d
          (a.read x) c h t.root k true) (j, w, g) ∧
        let u := w.up j
        let root := Direct.Cuts.install g u.r
        u.hs.length = h ∧ u.t.p = t.root ∧
        Call.deleting f b c route k sum.toNat n guard r.cell r.changes r.visit ∧
        Direct.Run a c x (u.rs ++ root.2) r.held ∧ Direct.Release a c r.held j r.after ∧
        Removed f c before k r.visit ∧ Call.Reads f (a.read r.held) r.visit.outer.value
          (lookup k t.rows) ∧ Direct.Run a c r.held j.pending r.after ∧
        Output f c cmp (a.read x) h (some t) k none (lookup k t.rows) (a.read r.after)
          root.1 (n - 1)

-- A miss, unlike a hit, does not require any writable page or buffer.
def Miss (f : Bool) (c : Config) (cmp : Compare) (b : Direct.Instance) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ h t (supply : Feed.Supply) k (sum : BitVec 128),
      Starts c d (a.read x) h t → Point.typed f k → lookup k t.rows = none →
      ∃ path, Direct.Primitive.Returns (Direct.Primitive.miss (supply.input c cmp)
        d (a.read x) c h t.root k) path ∧ (visits path).length = h + 1 ∧
        path.p = t.root ∧ Call.Missed a f b c (Output f c cmp) x h t k sum path ∧
        TableApi.Remove f c (Point.present (header t.root sum.toNat t.rows.length))
          k Point.absent

def Calls (f : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) :=
  Add f c cmp pick ins ∧ Cut f c cmp pick del ∧ Miss f c cmp del ∧
  (∀ s k, Point.typed f k → Call.Empty f c del (Output f c cmp) s k ∧
    TableApi.Remove f c Point.absent k Point.absent) ∧
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ q buf k v, RemovePath.Inputs c d (a.read x) → Input c k v →
      Point.typed f k → Point.typed f v → Fits k v →
      Storage c d q buf (leafSize c [(k, v)]) →
      Call.Created a f ins c (Output f c cmp) x q buf k v ∧
      Applied f c Point.absent k v Point.absent

def Edits :=
  (∀ c, Calls true (Direct.words c) compareWords (fun a _ => a)
    Direct.Calls.insertWord Direct.Calls.deleteWord) ∧
  ∀ c, Calls false (Direct.slices c) compareBytes (byteSeparator none)
    Direct.Calls.insertBytes Direct.Calls.deleteBytes

end TableProgress
