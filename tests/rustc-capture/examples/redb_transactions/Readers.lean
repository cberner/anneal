-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReadCode
import TableHandles

namespace MVCC

-- Each successful begin_read creates a fresh registration. Each Arc
-- clone points to the *same* registration. A handle models all the strong
-- references held together by one API object. For example a table holds
-- the guard directly and through its Btree. A borrowed access or entry
-- guard keeps its parent live by Rust's lifetime contract. An owned value
-- or yielded key has its own handle and can outlive its parent.
inductive Kind where
  | transaction
  | table
  -- An ordinary table outside the chosen map projection has
  -- identical guard behavior. Keep its owners distinct so they
  -- cannot issue queries against the chosen table.
  | otherTable
  | otherRange
  | otherOwnedRange
  | otherCursor
  | range
  | ownedRange
  | cursor
  | value
  | untyped
  | multimap
  | groups
  | ownedGroups
  | values
  | ownedValues

def Kind.role : Kind → Kind
  | .otherTable => .table
  | .otherRange => .range
  | .otherOwnedRange => .ownedRange
  | .otherCursor => .cursor
  | k => k

-- Single-handle transfers. Owned yields, including both components
-- of a multimap group, must use Output instead.
def dependent : Kind → Kind → Prop
  | .transaction, .table | .transaction, .untyped | .transaction, .multimap
  | .transaction, .otherTable
  | .otherTable, .otherRange | .otherTable, .otherOwnedRange
  | .otherTable, .otherCursor | .otherOwnedRange, .otherOwnedRange
  | .otherRange, .otherRange
  | .table, .range | .table, .ownedRange | .table, .cursor
  | .ownedRange, .ownedRange | .range, .range
  | .multimap, .groups | .multimap, .ownedGroups
  | .multimap, .values | .multimap, .ownedValues
  | .groups, .values => True
  | _, _ => False

structure Handle where
  name : Nat
  kind : Kind

structure Registration (Map : Type) where
  snap : Snapshot Map
  users : List Handle

abbrev Book (Map : Type) := Nat → Option (Registration Map)

structure Readers (Map : Type) where
  next : Nat
  active : Book Map

namespace Readers

variable {Map : Type}

def empty : Readers Map := ⟨0, fun _ => none⟩

def Valid (r : Readers Map) :=
  ∀ i g, r.active i = some g →
    i < r.next ∧ g.users ≠ [] ∧
    g.users.Pairwise (fun a b => a.name ≠ b.name) ∧
    ∀ h, h ∈ g.users → h.name < r.next

def Holds (r : Readers Map) (s : Snapshot Map) :=
  ∃ i g, r.active i = some g ∧ g.snap = s

def Has (r : Readers Map) (i : Nat) (h : Handle) (s : Snapshot Map) :=
  ∃ g, r.active i = some g ∧ h ∈ g.users ∧ g.snap = s

-- A user can close the transaction early only if it owns the last Arc.
-- Other live Arc owners cause close to return the transaction in an error.
def strong : List Handle → Nat
  | [] => 0
  | h :: hs =>
    let n := match h.kind.role with
      | .table | .ownedRange | .multimap | .ownedGroups | .ownedValues => 2
      | _ => 1
    strong hs + n

def write (a : Book Map) (i : Nat) (v : Option (Registration Map)) : Book Map :=
  fun j => if j = i then v else a j

-- Refinement map into the reader contribution to live_read_transactions.
-- One count per registration, independently of the number of Arc owners.
-- Savepoints and durable ancestors contribute additional references.
def weight (id : Nat) : Option (Registration Map) → Nat
  | none => 0
  | some g => if g.snap.id = id then 1 else 0

def tally (a : Book Map) (id : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => tally a id n + weight id (a n)

def count (r : Readers Map) (id : Nat) := tally r.active id r.next

def first (r : Readers Map) : Handle := ⟨r.next, .transaction⟩

def install (r : Readers Map) (s : Snapshot Map) : Readers Map :=
  ⟨r.next + 1, write r.active r.next (some ⟨s, [first r]⟩)⟩

-- The origin decoder reads the pair under the header and tracker guards.
-- A successful install is the single registration step that other calls
-- may observe. No reclamation is possible in the middle of this step.
def acquire (r : Readers Map) (h : Header Map) : Option (Readers Map) :=
  (ReadCode.observe h).map (install r)

def attach (r : Readers Map) (i : Nat) (g : Registration Map) (k : Kind) :
    Readers Map :=
  ⟨r.next + 1, write r.active i
    (some { g with users := ⟨r.next, k⟩ :: g.users })⟩

def rest (g : Registration Map) (h : Handle) :=
  g.users.filter (fun x => x.name != h.name)

def release (r : Readers Map) (i : Nat) (g : Registration Map) (h : Handle) :
    Readers Map :=
  let others := rest g h
  let entry := if others.isEmpty then none else some { g with users := others }
  ⟨r.next, write r.active i entry⟩

-- Opening, attaching, and dropping preserve all unaffected handles,
-- including registrations with the same transaction ID.
def Keeps (r t : Readers Map) :=
  ∀ i h s, Has r i h s → Has t i h s

def Retains (r t : Readers Map) :=
  ∀ i g, t.active i = some g → ∃ a, r.active i = some a ∧ g.snap = a.snap

def Preserved (r t : Readers Map) (i : Nat) (h : Handle) :=
  ∀ j x s, Has r j x s → (j ≠ i ∨ x.name ≠ h.name) → Has t j x s

-- Check the change in the map count against the actual stores in MIR.
-- Here and below, n includes all other references to this ID. It can be
-- nonzero even on the first active (non-persistent) lock reference.
def Adds (n m : Nat) :=
  m = n + 1 ∧ ∀ extra,
    ReadCode.update (n + extra) TxReadMir.addRef [0] = some (m + extra) ∧
    ReadCode.update (n + extra) TxReadMir.addRef [1, 0] = some (m + extra)

def Removes (n m : Nat) :=
  n = m + 1 ∧ ∀ extra,
    ReadCode.update (n + extra) TxReadMir.decrement
      [if m + extra = 0 then 1 else 0] = some (m + extra) ∧
    ReadCode.update (n + extra) TxReadMir.removeRef [0] = some (m + extra) ∧
    ReadCode.update (n + extra) TxReadMir.removeRef [1] = some (m + extra)

def OtherIds (r t : Readers Map) (id : Nat) :=
  ∀ k, k ≠ id → count t k = count r k

def Acquired (r t : Readers Map) (s : Snapshot Map) :=
  Valid t ∧ r.active r.next = none ∧ Has t r.next (first r) s ∧ Keeps r t ∧
  Adds (count r s.id) (count t s.id) ∧ OtherIds r t s.id ∧
  ∀ i g, t.active i = some g →
    (i = r.next ∧ g.snap = s) ∨ (i ≠ r.next ∧ r.active i = some g)

def Attached (r t : Readers Map) (i : Nat) (g : Registration Map) (k : Kind) :=
  Valid t ∧ Has t i ⟨r.next, k⟩ g.snap ∧ Keeps r t ∧ Retains r t ∧
  ∀ id, count t id = count r id

def Released (r t : Readers Map) (i : Nat) (g : Registration Map) (h : Handle) :=
  Valid t ∧ Preserved r t i h ∧ Retains r t ∧
  (∀ s, ¬ Has t i h s) ∧ OtherIds r t g.snap.id ∧
  if (rest g h).isEmpty then
    t.active i = none ∧ Removes (count r g.snap.id) (count t g.snap.id)
  else
    Holds t g.snap ∧ count t g.snap.id = count r g.snap.id

-- A successful owned result transfers one or two independent owners.
-- None and Err skip the constructor closures and create no owner.
-- A multimap group gives the key and its nested value iterator
-- distinct lifetimes, and the latter can in turn yield owned items.
inductive Output where
  | point
  | row (back : Bool)
  | group (back : Bool)
  | item (back : Bool)

namespace Output
open Flow TxReadMir

def parent : Output → Kind
  | .point => .table
  | .row _ => .ownedRange
  | .group _ => .ownedGroups
  | .item _ => .ownedValues

def kinds : Output → List Kind
  | .point | .item _ => [.value]
  | .row _ => [.value, .value]
  | .group _ => [.value, .ownedValues]

-- A successful constructor creates all of its results together.
-- None of these transfers can go through a single attach instead.
def Atomic :=
  ∀ op : Output, ∀ k, k ∈ op.kinds → ¬dependent op.parent k

def constructor : Output → Body
  | .point => ownResult
  | .row back => if back then yieldBack else yieldNext
  | .group back => if back then pairsBackBuild else pairsNextBuild
  | .item back => if back then setBackBuild else setNextBuild

-- Decode the constructor outputs in return order. TableHandles checks
-- the calls through Option and Result, captures, clone sources, payload
-- fields and the actual storage of each guard in its returned object.
def decode (op : Output) : Option (List Kind) :=
  match trace op.constructor [] with
  | some [.call 0 _ _, .call 1 name [_, .result 0], .returned (.result 1)] =>
    if name == ownedValue.path then some [.value] else none
  | some [.call 0 _ _, .call 1 key [_, .result 0], .call 2 _ _,
      .call 3 value [_, .result 2], .returned (.op "tuple" [.result 1, .result 3])] =>
    if key != ownedValue.path then none
    else if value == ownedValue.path then some [.value, .value]
    else if value == ownedSet.path then some [.value, .ownedValues]
    else none
  | _ => none

end Output

def results : Nat → List Kind → List Handle
  | _, [] => []
  | n, k :: ks => ⟨n, k⟩ :: results (n + 1) ks

def extended (r : Readers Map) (g : Registration Map) (k : Kind) :=
  { g with users := ⟨r.next, k⟩ :: g.users }

def collect : Readers Map → Nat → Registration Map → List Kind → Readers Map
  | r, _, _, [] => r
  | r, i, g, k :: rest =>
    collect (r.attach i g k) i (extended r g k) rest

def receive (r : Readers Map) (i : Nat) (g : Registration Map) (op : Output) :=
  op.decode.map (collect r i g)

structure Collected (r t : Readers Map) (i : Nat) (g : Registration Map)
    (ks : List Kind) : Prop where
  valid : Valid t
  kept : Keeps r t
  retained : Retains r t
  counts : ∀ id, count t id = count r id
  next : t.next = r.next + ks.length
  owners : ∀ h, h ∈ results r.next ks → Has t i h g.snap

def Delivered (r : Readers Map) (i : Nat) (g : Registration Map) (op : Output) :=
  let t := collect r i g op.kinds
  receive r i g op = some t ∧ Collected r t i g op.kinds

-- Lock or snapshot failure precedes addRef. A failed transaction lock
-- undoes the increment. A later error loading the tree destroys the
-- just-created Arc. In all cases the caller gets no handle.
inductive Failure where
  | beforePin
  | lock
  | tree (firstActive : Bool)

def failedCount (n : Nat) : Failure → Option Nat
  | .beforePin => some n
  | .lock => ReadCode.update n TxReadMir.addRef [1, 1]
  | .tree firstActive =>
    let path := if firstActive then [1, 0] else [0]
    (ReadCode.update n TxReadMir.addRef path).bind fun m =>
      ReadCode.update m TxReadMir.decrement [if n = 0 then 1 else 0]

def Law :=
  (∀ n f, failedCount n f = some n) ∧
  (∀ n xs, strong (⟨n, .transaction⟩ :: xs) > 1 ↔ xs ≠ []) ∧
  ∀ (M : Type) (r : Readers M), Valid r →
  (∀ (h : Header M) (rep : Snapshot M → Prop), rep (latest h).user →
    ∃ t, acquire r h = some t ∧ Acquired r t (latest h).user ∧
      ∀ s, Has t r.next (first r) s → rep s) ∧
  (∀ i g h k, r.active i = some g → h ∈ g.users → dependent h.kind k →
    Attached r (attach r i g k) i g k) ∧
  (∀ i g h, r.active i = some g → h ∈ g.users →
    Released r (release r i g h) i g h) ∧
  ∀ i g h (op : Output), r.active i = some g → h ∈ g.users →
    h.kind.role = op.parent → Delivered r i g op

-- The name argument of an untyped open can itself be a read table.
-- Its destructor runs *after* the lookup and any new owner's creation.
-- Assign it a registration j independently of the target reader i.
-- A definition or a name from list_tables has no reader to release.
namespace Untyped
open Flow TxReadMir

inductive Reply where
  | found
  | missing
  | failed

def kinds : Reply → List Kind
  | .found => [.untyped]
  | _ => []

def choices (multi : Bool) : Reply → List Nat
  | .found => [0, 0, if multi then 1 else 0]
  | .missing => [0, 1]
  | .failed => [1]

-- Handles.Raw checks the full paths. Decode their final two events
-- here to enforce destruction of argument 2 on *every* return.
def decode (multi : Bool) (reply : Reply) : Option (List Kind) :=
  let b := if multi then openMultiRaw else openRaw
  (trace b (choices multi reply)).bind fun events =>
    match events.reverse with
    | .returned (.op path [.result 18]) :: .drop (.input 2) :: _ =>
      if path == "core::prelude::v1::Ok" then some [.untyped] else none
    | .returned (.result 11) :: .drop (.input 2) :: _
    | .returned (.result 6) :: .drop (.input 2) :: _ => some []
    | _ => none

def consume (r : Readers Map) (j : Nat) (h : Handle) : Option (Readers Map) :=
  (r.active j).map (fun g => release r j g h)

structure Consumed (r t : Readers Map) (i : Nat) (g : Registration Map)
    (j : Nat) (a : Registration Map) (h : Handle) (reply : Reply) : Prop where
  path : ∀ multi, decode multi reply = some (kinds reply)
  drop :
    let u := collect r i g (kinds reply)
    ∃ b, u.active j = some b ∧ h ∈ b.users ∧ b.snap = a.snap ∧
      t = release u j b h ∧ Released u t j b h
  kept : Preserved r t j h
  result : ∀ x, x ∈ results r.next (kinds reply) → Has t i x g.snap
  others : OtherIds r t a.snap.id
  countChange :
    if (rest a h).isEmpty then
      t.active j = none ∧ Removes (count r a.snap.id) (count t a.snap.id)
    else count t a.snap.id = count r a.snap.id

-- A transaction is borrowed throughout the call. With an argument
-- from this very registration, its distinct handle remains in rest.
-- This also applies to read-only untyped tables passed on by value.
def Law :=
  ∀ M (r : Readers M), Valid r → ∀ i g j a h (reply : Reply),
    r.active i = some g → r.active j = some a → h ∈ a.users →
    (j = i → rest a h ≠ []) →
    ∃ t, consume (collect r i g (kinds reply)) j h = some t ∧
      Consumed r t i g j a h reply

end Untyped

end Readers
end MVCC
