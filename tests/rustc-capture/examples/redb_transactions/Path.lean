-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Gates
import Moves

namespace MVCC
namespace Cow
open Gates Pages

-- A successful mutation that needs a page can edit the input, or it
-- can ask for an allocation. Skipping a clean page and failing an
-- assertion do not yield a writable destination. Builders that join
-- multiple children or split a page use one allocation per output.
inductive Obtain (c : Scope) (h : Heap) (src : Nat) (site : Site) (fit : Bool) :
    Heap → Nat → Prop where
  | edit (selected : choose c h src site fit = some .edit) :
      Obtain c h src site fit h src
  | copy (selected : choose c h src site fit = some .copy)
      (q : Nat) (buf : Blob) (fresh : Fresh h.store q)
      (shape : Shape c.size q buf) :
      Obtain c h src site fit (reserve c h q buf) q

def Writable (c : Scope) (h : Heap) (p : Nat) :=
  Exclusive c h p ∧ ∀ raw, capacity c.size p = raw.length →
    let after := overwrite h p raw
    Step c h after ∧ Safe c after ∧ Preserves c.links c.roots h.store after.store

def Selected (c : Scope) (h : Heap) (p : Nat) (j : Heap) (q : Nat) :=
  Run c h j ∧ Safe c j ∧ Writable c j q ∧
  (∀ x, x ∈ h.ledger.members → x ∈ j.ledger.members) ∧
  (Reach c.links h.store c.roots p →
    Separate q p ∧ ∀ d, Backed h.store d → M1.Fresh d (page q))

-- get_mut descends with an exclusively held parent. Select the child
-- first, then rewrite the parent to refer to the selected destination.
-- The pointer bytes, query, descent order and distinct nodes come from
-- M1/M3. The permission proof tolerates arbitrary same-sized bytes.
inductive Path (c : Scope) (base : Heap) : Heap → List Nat → Prop where
  | root {h p q} (first : Obtain c base p .root true h q) : Path c base h [q]
  | down {i j p ps child q} (parent : Path c base i (p :: ps))
      (next : Obtain c i child .descend true j q)
      (raw : Blob) (sized : capacity c.size p = raw.length) :
      Path c base (overwrite j p raw) (q :: p :: ps)

def Access :=
  (∀ c h p site fit j q, Safe c h → Obtain c h p site fit j q →
    Selected c h p j q) ∧
  ∀ c h j ps, Safe c h → Path c h j ps →
    Run c h j ∧ Safe c j ∧ ∀ p, p ∈ ps → Writable c j p

-- An observer may be the current local version (possibly in the
-- secondary slot), the durable fallback, or an older registration.
-- Allow extra roots, for instance the savepoints of this database.
def Observes {Map} (db : Database Map) (s : Snapshot Map) :=
  s = (latest db.header).user ∨ s = (durable db.header).user ∨ db.readers.Holds s

def Includes {Map} (db : Database Map) (roots : Roots) :=
  ∀ s, Observes db s → ∀ p, seed s.root p → roots p

def Snapshots :=
  ∀ (Map : Type) (db : Database Map) (c : Scope) (s : Store) (j : Heap),
    Includes db c.roots → Physical c.size s → Covered c.links s c.roots →
    Run c (begin c s) j →
    ∀ snap, Observes db snap →
      Preserves c.links (seed snap.root) s j.store ∧
      ∀ p, Reach c.links s (seed snap.root) p →
        j.ledger.retire p = some .deferred ∧
        ∀ site fit, choose c j p site fit = some (shared site)

end Cow
end MVCC
