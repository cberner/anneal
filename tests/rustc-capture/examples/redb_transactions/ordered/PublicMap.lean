-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DirectoryMap
import UpdateSpec
import RelocPages
import PhysicalDriver

namespace MVCC.PublicMap
open Isolation TableBytes TreeStorage

abbrev Rows := List Spec.Entry

-- One fixed normal table, identified by the bytes of its UTF-8 name.
-- Other table opens can transfer guards, but do not give this table's
-- answers. Include their page edges when constructing the allocator.
structure File where
  size : Nat
  name : Blob
  extra : Links
  other : Store → Root → Kind → Prop

def File.layout (f : File) : Spec.Config := ⟨f.size, none, none, fun _ _ => False⟩
noncomputable def File.format (f : File) := Spec.byteKeys f.layout

def endpoint : Bound → Spec.Endpoint Spec.Bytes
  | .unbounded => .unbounded
  | .included k => .included (encode k)
  | .excluded k => .excluded (encode k)

def get (xs : Rows) (k : Blob) := (Spec.lookup (encode k) xs).map decode

noncomputable def range (xs : Rows) (lo hi : Bound) :=
  Spec.forward Spec.compareBytes (Spec.lower (endpoint lo)) (Spec.upper (endpoint hi)) xs

noncomputable def scan (xs : Rows) (lo hi : Bound) (back : Bool) :=
  let selected := range xs lo hi
  (if back then selected.reverse else selected).map entry

noncomputable def expected (xs : Rows) : Query → Answer
  | .point k => .point (get xs k)
  | .scan lo hi back => .rows (scan xs lo hi back)

-- Reconstruct a view from the actual page bytes. The length and
-- address fields of a nonempty root agree with the view. The fuel
-- limit belongs to this reference decoder, not to the Rust API.
def Tree (f : File) (s : Store) (r : Root) (xs : Rows) :=
  ∃ h v, Holds f.format s r h v ∧ DirectoryMap.rows v = xs

noncomputable def query (f : File) (s : Store) (r : Root) (q : Query) (n : Nat) :=
  (decodeTree f.format s r n).map fun v => expected (DirectoryMap.rows v) q

-- An M3 store may describe a single tree in a larger transaction.
-- All pages of this view must agree. The transaction can also contain
-- other tables and reserved space.
def Same (s : Store) (db : Spec.Store) (v : Option Spec.View) :=
  ∀ t, v = some t → ∀ p, p ∈ t.pages → store s p = db p

structure Image (f : File) (s : Store) (r : Root) (db : Spec.Store) (h : Nat)
    (v : Option Spec.View) : Prop where
  header : binding r v
  valid : Update.Valid f.format db h v
  count : (Update.rows v).length < 2 ^ 64
  bytes : Same s db v

-- The old value, path, structural edit and resulting bytes all come
-- from a single Update.Change. The public caller theorem derives
-- this relation before staging the new root in the transaction.
def Changed (f : File) (s : Store) (r : Root) (xs : Rows) (k : Blob)
    (value old : Option Blob) (t : Store) (u : Root) (ys : Rows) :=
  ∃ src h before dst level after,
    Image f s r src h before ∧ Update.rows before = xs ∧
    Update.Change f.format Spec.compareBytes src h before (encode k)
      (value.map encode) (old.map encode) dst level after ∧
    binding u after ∧ Same t dst after ∧ (Update.rows after).length < 2 ^ 64 ∧
    Update.rows after = ys

def Moved (f : File) (s : Store) (r : Root) (t : Store) (u : Root) :=
  (r = none ∧ u = none) ∨
    ∃ src h v plan mem,
      Image f s r src h (some v) ∧
      Reloc.Result f.format src plan h v mem ∧
      let tree := some (Spec.relocate (Reloc.address plan mem) v)
      binding u tree ∧ Same t (Reloc.store mem) tree

noncomputable def api (f : File) : Api Rows where
  config := ⟨f.size, Shards.hash, links f.format f.extra⟩
  table := ⟨fun k q => decide (k = q), get⟩
  scan := scan
  resolve := DirectoryMap.resolve f.format f.name
  other := f.other
  tableTree := Tree f
  tableLinks := children f.format
  query := query f
  update := Changed f
  relocate := Moved f

def Start (f : File) (pool : Pool) (bits : BitmapOps.Grid) :=
  0 < f.size ∧ pool.Pairwise M1.separate ∧ BitmapPool.Lists bits pool

def Law :=
  ∀ f, Laws (api f) ∧
    (∀ pool bits, Start f pool bits →
      Valid (api f) (World.empty [] pool) ∧
      NativePrepare.Linked (api f) (World.empty [] pool) (PhysicalDriver.initial bits pool)) ∧
    ∀ s r db h v, Image f s r db h v → Holds f.format s r h v

end MVCC.PublicMap
