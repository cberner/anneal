-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import History

namespace MVCC.Isolation

variable {M : Type}

-- The last drop of a registration and the last use of a particular
-- named handle need not coincide. Even if a clone keeps the snapshot
-- alive, a closed handle can never be reused.
def Lifetime (a : Api M) (x : World M) (es : List (Event M)) (y : World M) :=
  ∀ i h s, x.owns i h s →
    (y.owns i h s ↔ Remains i h es) ∧
    ∀ k t, y.owns i k t →
      t = s ∧ Preserves a.config.links (seed s.root) x.store y.store ∧
      Read a y s

-- Returned guards are installed together. A borrowed range or an
-- exhausted iterator transfers nothing. A successful owned result
-- always advances the handle counter twice.
def yielded (x : World M) (i : Nat) (g : Registration M) (k : Kind)
    (back : Bool) (item : Option Entry) :=
  match k, item with
  | .ownedRange, some _ => x.collect i g (.row back)
  | _, _ => x

-- Only the tracked continuation's own yields are part of the
-- traversal. Other iterators and the original after a clone can
-- still run between these calls, even under the same registration.
def NoYield (i : Nat) (h : Handle) (es : List (Event M)) :=
  es.all (fun e => match e with
    | .read (.owned j parent _) => i != j || h.name != parent.name
    | _ => true) = true

-- A walk starts at a successful table-to-range attachment. Keep
-- the same handle until a checked clone operation copies its position
-- into a fresh owner. M3 supplies the local position contract, bounds
-- and direction. Each step reads through the retained registration
-- in the store at that step. A query error ends this prefix.
inductive Walk (a : Api M) (x : World M) (i : Nat) (l h : Bound) (rev : Bool) :
    List Bool → List (Option Entry) → World M → Handle → Prop where
  | begin {es y z table handle} (before : History a x es y)
      (opened : Reading a y (.attach i table handle) z)
      (parent : table.kind = .table)
      (kind : handle.kind = .range ∨ handle.kind = .ownedRange) :
      Walk a x i l h rev [] [] z handle
  | clone {bs out y es z t handle copy}
      (earlier : Walk a x i l h rev bs out y handle)
      (between : History a y es z) (complete : NoYield i handle es)
      (cloned : Reading a z (.attach i handle copy) t)
      (same : copy.kind = handle.kind) :
      Walk a x i l h rev bs out t copy
  | next {bs out y es z handle g xs} (back : Bool)
      (earlier : Walk a x i l h rev bs out y handle)
      (between : History a y es z) (complete : NoYield i handle es)
      (atI : z.db.readers.active i = some g)
      (live : handle ∈ g.users) (kind : handle.kind = .range ∨ handle.kind = .ownedRange)
      (current : a.read z.store g.snap.root (.scan l h rev) (.rows xs)) :
      Walk a x i l h rev (bs ++ [back]) (out ++ [answer xs bs back])
        (yielded z i g handle.kind back (answer xs bs back)) handle

-- Pick any boundary of any finite prefix. The database may have an
-- active writer, a pending secondary or no entries at all. Use the
-- serial replay of the prefix to identify the acquisition version.
def Isolated (a : Api M) (x : World M) (s : Snapshot M) :=
  let i := x.db.readers.next
  let t := x.acquire
  Readers.acquire x.db.readers x.db.header = some t.db.readers ∧
  Readers.Acquired x.db.readers t.db.readers s ∧
  (∀ es y, History a t es y →
    (y.owns i x.db.readers.first s ↔ Remains i x.db.readers.first es) ∧
    ∀ h u, y.owns i h u →
      u = s ∧ Preserves a.config.links (seed s.root) x.store y.store ∧
      Read a y s ∧
      (∀ k v, a.read y.store u.root (.point k) (.point v) ↔
        a.present x.store s.root ∧ v = a.table.lookup s.data k) ∧
      ∀ l r rev xs, a.read y.store u.root (.scan l r rev) (.rows xs) ↔
        a.present x.store s.root ∧ xs = a.scan s.data l r rev) ∧
  ∀ l r rev bs out y owner, Walk a t i l r rev bs out y owner →
    (∃ trace, History a t trace y) ∧ y.owns i owner s ∧
    out = consume (a.scan s.data l r rev) bs

def IsolationLaw :=
  ∀ M (a : Api M) x es y, Laws a → Valid a x → History a x es y →
    Lifetime a x es y ∧ Isolated a y (replay a x es).visible

end MVCC.Isolation
