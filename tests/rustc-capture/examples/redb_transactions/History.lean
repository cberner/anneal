-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Exit
import DraftCode

namespace MVCC.Isolation

-- Logical events in issue order. A compound call uses adjacent events.
-- Administration includes savepoint management. Every boundary can
-- end a prefix. Services inside a boundary cannot re-enter the DB.
inductive Event (M : Type) where
  | read (op : Access)
  | start
  | admin
  | inspect (id : Nat) (q : Query) (v : Answer)
  | change (c : Change M)
  | finish (w : Draft M) (e : Writers.End)

variable {M : Type}

inductive Step (a : Api M) (x : World M) : Event M → World M → Prop where
  | read {op y} (access : Reading a x op y) : Step a x (.read op) y
  | start (free : Writers.canStart x.db) : Step a x .start x.start
  | admin {y} (work : Admin a x y) : Step a x .admin y
  -- A successful borrowed writer observation holds the table for
  -- the traversal. Include its successful open, idempotent if the
  -- table is already open. It uses the same writer id and no reader slot.
  | inspect {w} (q : Query) (v : Answer) (active : x.active w)
      (seen : a.inspect x.store w q v) :
      Step a x (.inspect w.version.user.id q v) x.opened
  | change {c y} (edit : Mutation a x c y) : Step a x (.change c) y
  | finish {w e y} (exit : Exit a x w e y) : Step a x (.finish w e) y

inductive History (a : Api M) (x : World M) : List (Event M) → World M → Prop where
  | nil : History a x [] x
  | snoc {es y e z} (earlier : History a x es y) (next : Step a y e z) :
      History a x (es ++ [e]) z

-- Independent serial reference. It has no slots, allocator, tracker,
-- page store or guard state. The binding function is calculated from
-- the operands of the operations, independently of proposed new maps.
-- The map component also retains the actual in-order traversal for
-- comparator-equivalent keys that can have distinct byte encodings.
structure Log (M : Type) where
  visible : Snapshot M
  fallback : Snapshot M
  pending : Option (M × Writers.View)
  born : Nat → Option (Snapshot M)

namespace Log

def fromWorld (t : Table M) (x : World M) : Log M :=
  ⟨x.current.user, x.base.user,
    x.db.writer.map (fun w => (w.version.user.data, t.lookup w.version.user.data)),
    fun i => (x.db.readers.active i).map Registration.snap⟩

def finish (r : Log M) (w : Draft M) (e : Writers.End) : Log M :=
  let v := w.version.user
  let idle := { r with pending := none }
  match e with
  | .installed .immediate _ => { idle with visible := v, fallback := v }
  | .installed .deferred _ => { idle with visible := v }
  | .epilogue _ _ =>
    { idle with visible := { v with id := v.id + 1 }, fallback := v }
  | _ => idle

def record (t : Table M) (r : Log M) : Event M → Log M
  | .read (.begin i) =>
    { r with born := fun j => if j = i then some r.visible else r.born j }
  | .start => { r with pending := some (r.visible.data, t.lookup r.visible.data) }
  | .change c =>
    { r with pending := r.pending.map fun old =>
      (c.data, Writers.applyEdit t old.2 c.edit) }
  | .finish w e => r.finish w e
  | _ => r

def run (t : Table M) (r : Log M) (es : List (Event M)) :=
  es.foldl (record t) r

-- Validate each result at its own prefix. A new registration sees the
-- *last* publication encountered by record, while all later queries
-- by that reader use the snapshot at birth. Writer observations consult
-- the current draft instead. Failed commits after publication count.
def agrees (a : Api M) (r : Log M) : Event M → Prop
  | .read (.begin i) => r.born i = none
  | .read (.answer i _ q v) => ∃ s, r.born i = some s ∧ v = a.expected s.data q
  | .read (.owned i _ action) =>
    ∃ s, r.born i = some s ∧ action.correct a s.data
  | .read (.failed why) => ∀ n, Readers.failedCount n why = some n
  | .read (.attach i _ _) | .read (.drop i _) => ∃ s, r.born i = some s
  | .start => r.pending = none
  | .inspect _ q v =>
    ∃ m lookup, r.pending = some (m, lookup) ∧ v = a.expected m q ∧
      ∀ k, q = .point k → v = .point (lookup k)
  | .change c =>
    ∃ m view, r.pending = some (m, view) ∧ Writers.Correct a.table m c ∧
      ∀ k, a.table.lookup c.data k = Writers.applyEdit a.table view c.edit k
  | .finish w _ =>
    r.pending = some (w.version.user.data, a.table.lookup w.version.user.data) ∧
    r.visible.id < w.version.user.id
  | .read .reject | .admin => True

def correct (a : Api M) : Log M → List (Event M) → Prop
  | _, [] => True
  | r, e :: es => agrees a r e ∧ correct a (record a.table r e) es

end Log

structure Reflects (a : Api M) (x : World M) (r : Log M) : Prop where
  visible : x.current.user = r.visible
  durable : x.base.user = r.fallback
  writer : (Log.fromWorld a.table x).pending = r.pending
  active : ∀ i g, x.db.readers.active i = some g → r.born i = some g.snap
  unused : ∀ i, x.db.readers.next ≤ i → r.born i = none

-- No handle name can be re-issued. Use both names to distinguish
-- independent registrations at the same id and clones of one guard.
def closes (i : Nat) (h : Handle) : Event M → Prop
  | .read (.drop j k) => i = j ∧ h.name = k.name
  | _ => False

def Remains (i : Nat) (h : Handle) (es : List (Event M)) :=
  ∀ e, e ∈ es → ¬closes i h e

structure Across (a : Api M) (x : World M) (es : List (Event M)) (y : World M) :
    Prop where
  growth : x.db.readers.next ≤ y.db.readers.next
  earlier : ∀ i g, i < x.db.readers.next → y.db.readers.active i = some g →
    ∃ old, x.db.readers.active i = some old ∧ old.snap = g.snap ∧
      Frame a.config.links (seed g.snap.root) x.store y.store ∧
      ∀ h, h ∈ g.users → h.name < x.db.readers.next → h ∈ old.users
  onward : ∀ i h s, x.owns i h s → Remains i h es → y.owns i h s

def replay (a : Api M) (x : World M) (es : List (Event M)) :=
  Log.run a.table (Log.fromWorld a.table x) es

def Prefix (a : Api M) (x : World M) (es : List (Event M)) (y : World M) :=
  Valid a y ∧ Across a x es y ∧ Log.correct a (Log.fromWorld a.table x) es ∧
  Reflects a y (replay a x es) ∧
  ∀ i h s, y.owns i h s →
    (replay a x es).born i = some s ∧ Read a y s

def HistoryLaw :=
  ∀ M (a : Api M) x es y, Laws a → Valid a x → History a x es y → Prefix a x es y

-- Opening a writer table suffices to rule out both kinds of savepoint
-- creation, even if every intervening read succeeds without a mutation.
def Within : Event M → Prop
  | .start | .finish .. => False
  | _ => True

def DirtyLaw :=
  ∀ M (a : Api M) x es y, History a x es y → x.dirty = true →
    (∀ e, e ∈ es → Within e) →
    y.dirty = true ∧ y.tracker.saves.next = x.tracker.saves.next

-- A present table can always answer a well-formed point or range
-- query in the M3 model. The private root may differ from both the
-- writer's directory and the last published directory.
def DraftLaw :=
  (DraftCode.Law ∧ DirtyLaw) ∧
  ∀ M (a : Api M) x es y, Laws a → Valid a x → History a x es y →
    ∀ w, y.active w →
      (replay a x es).pending =
        some (w.version.user.data, a.table.lookup w.version.user.data) ∧
      ∀ q v, Step a y (.inspect w.version.user.id q v) y.opened ↔
        a.present y.store w.version.user.root ∧ v = a.expected w.version.user.data q

-- A single untyped open with a read handle as the name argument
-- expands to two adjacent transitions. Even a rejected lookup consumes
-- that argument. An ordinary name without a registration uses the
-- first transition alone.
namespace ByValue
open Readers.Untyped

def lookup (next i : Nat) (tx : Handle) : Reply → Access
  | .found => .attach i tx ⟨next, .untyped⟩
  | _ => .reject

def table : Kind → Prop
  | .untyped | .table | .otherTable | .multimap => True
  | _ => False

def Law :=
  ∀ M (a : Api M) x es y, Laws a → Valid a x → History a x es y →
  ∀ i g (tx : Handle) j b (h : Handle) (reply : Reply),
    y.db.readers.active i = some g → tx ∈ g.users → tx.kind = .transaction →
    y.db.readers.active j = some b → h ∈ b.users → table h.kind →
    (reply = .found → a.admits y.store g.snap.root .untyped) →
    let ops := (es ++ [.read (lookup y.db.readers.next i tx reply)]) ++
      [.read (.drop j h)]
    ∃ z, History a x ops z ∧ Prefix a x ops z ∧ z.owns i tx g.snap ∧
      Consumed y.db.readers z.db.readers i g j b h reply

end ByValue

end MVCC.Isolation
