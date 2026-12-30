-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableBytes

namespace MVCC.TreeStorage
open TableBytes Spec

-- Both internal directory columns have variable width. The byte-slice
-- table uses that same page layout. A directory leaf switches roles,
-- while branch edges keep the role of the parent.
noncomputable def node (c : Config) (raw : Blob) :=
  readPage c (fun _ => some (encode raw)) ⟨0, 0, 0⟩

def branchTo (c : Config) (raw : Blob) (q : Nat) :=
  ∃ ps ks p, node c raw = some (.branch ps ks) ∧ p ∈ ps ∧ number p = q

def leafTo (c : Config) (raw : Blob) (q : Nat) :=
  ∃ xs e r, node c raw = some (.leaf xs) ∧ e ∈ xs ∧
    read e.2 = some (some r) ∧ r.page = q

def children (c : Config) : Links :=
  fun role _ raw next q => role = next ∧ branchTo c raw q

-- Include the other schemas and system trees in the allocator's
-- reachability relation. They cannot remove any of the required edges.
def links (c : Config) (extra : Links) : Links :=
  fun role p raw next q =>
    children c role p raw next q ∨
    (role = 0 ∧ next = 1 ∧ leafTo c raw q) ∨ extra role p raw next q

def index (r : Root) := r.map (fun x => atPage x.page)

-- Keep the actual root number, row count and checksum. The empty
-- table has no header. A present root requires a valid nonempty tree.
def binding : Root → Option View → Prop
  | none, none => True
  | some b, some v =>
    b.page = number v.root ∧ b.checksum < 2 ^ 128 ∧ b.count = v.rows.length
  | _, _ => False

def Holds (c : Config) (s : MVCC.Store) (r : Root) (h : Nat) (v : Option View) :=
  binding r v ∧
    match v with
    | none => h = 0
    | some t => WellFormedTree c (store s) h t ∧ t.rows.length < 2 ^ 64

noncomputable def decodeTree (c : Config) (s : MVCC.Store) (r : Root)
    (fuel : Nat) : Option (Option View) :=
  match r with
  | none => some none
  | some b => (readTree c (store s) fuel (atPage b.page)).map some

def Law :=
  ∀ c s r h v, Holds c s r h v →
    (∀ n, h < n → decodeTree c s r n = some v) ∧
    (∀ k w, Holds c s r k w → h = k ∧ v = w) ∧
    (∀ t, Frame (children c) (seed r) s t → Holds c t r h v) ∧
    ∀ u, v = some u → ∀ p, p ∈ u.pages →
      Reach (children c) s (seed r) (number p) ∧
      Live s (number p) ∧ atPage (number p) = p

end MVCC.TreeStorage
