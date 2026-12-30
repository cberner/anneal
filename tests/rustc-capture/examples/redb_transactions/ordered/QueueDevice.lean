-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProcessFrames
import DeviceCall

namespace MVCC.QueueDevice
open MirView ControllerPath ProcessLines
open MirEvidenceUnpersistedMir

-- The copied row and its two fields have separate representations.
-- A vector of pages, a snapshot of the selected rows and the vector
-- of processed transaction ids must not be interchanged.
inductive Cell where
  | plain
  | number (n : Nat)
  | span (lo hi : Nat)
  | pages (ps : List Nat)
  | row (id : Nat) (ps : List Nat)
  | rows (rs : Rows)
  | mapped (rs : Rows)
  | yielded (entry : Option (Nat × List Nat))
  | predicate
  | mapper
  | filter (ps : List Nat)
  | lock
  | guard
  | ids

structure Machine (S : Type) where
  initial : Nat → Cell
  writes : ReplayDevice.Assignments Cell
  state : S

variable {S : Type}

def begin (s : S) (a b : Cell) : Machine S :=
  ⟨(fun | 2 => a | 3 => b | _ => .plain), [], s⟩

def Machine.locals (s : Machine S) := ReplayDevice.resolve s.writes s.initial

def Machine.put (s : Machine S) (i : Nat) (v : Cell) :=
  { s with writes := (i, v) :: s.writes }

def load (s : Machine S) (p : Place) : Cell :=
  match p.fields, s.locals p.base with
  | [], v | [.deref], v => v
  | [.field 0 _], .row i _ => .number i
  | [.field 1 _], .row _ ps => .pages ps
  | [.variant 1, .field 0 _, .field 0 _], .yielded (some (i, _)) => .number i
  | [.variant 1, .field 0 _, .field 1 _], .yielded (some (_, ps)) => .pages ps
  | _, _ => .plain

def read (s : Machine S) : Input → Cell
  | .move p | .copy p => load s p
  | .scalar _ n => .number n
  | _ => .plain

def scalar (s : Machine S) (a : Input) :=
  match read s a with
  | .number n => some n
  | _ => none

def eval (s : Machine S) : Expr → Cell
  | .use a _ => read s a
  | .borrow _ _ p => load s p
  | .tag p =>
    match load s p with
    | .yielded a => .number (Slots.bit a.isSome)
    | _ => .plain
  | .aggregate "core::ops::Range" _ [a, b] =>
    match read s a, read s b with
    | .number lo, .number hi => .span lo hi
    | _, _ => .plain
  | .aggregate "tuple" _ [a, b] =>
    match read s a, read s b with
    | .number i, .pages ps => .row i ps
    | _, _ => .plain
  | .aggregate f _ [] =>
    if f = UnpersistedMir.copyData.path then .mapper else .plain
  | .aggregate f _ [_] =>
    if f = UnpersistedMir.keep.path then .predicate else .plain
  | _ => .plain

abbrev Service (S : Type) := S → String → List Cell → Option (Cell × S)

def step (f : Service S) (_ : Nat) (op : Instruction) (s : Machine S) : Option (Machine S) :=
  match op with
  | .statement (.assign ⟨i, []⟩ e) => some (s.put i (eval s e))
  | .statement (.live i) | .statement (.dead i) => some (s.put i .plain)
  | .statement (.mention _) => some s
  | .edge (.call g args i _) => do
    let (result, next) ← f s.state g.path (args.map (read s))
    some { s.put i result with state := next }
  | .edge (.drop ⟨i, []⟩ _ false) => some (s.put i .plain)
  | .edge (.switch ..) | .edge (.jump _) | .edge .done => some s
  | _ => none

def device (f : Service S) : MirEval.Device (Machine S) := ⟨scalar, step f⟩

inductive Operation where
  | compare (lo hi : Nat)
  | scan (lo hi : Nat)
  | remove (id : Nat)
  | insert (id : Nat) (ps : List Nat)
  | clone (ps : List Nat)

abbrev Log := List Operation
abbrev Data := List Isolation.Driver.Row

-- The comparison service is checked on its actual arguments. Only
-- the forward range may call BTreeMap::range. The ordered collection
-- service supplies its contents and the vector clone operation.
def queue (data : Data) (empty : Bool) (xs : Log) : String → List Cell → Option (Cell × Log)
  | "core::cmp::PartialOrd::ge", [.number lo, .number hi] =>
    some (.number (Slots.bit empty), .compare lo hi :: xs)
  | "alloc::vec::Vec::<T>::new", [] => some (.rows [], xs)
  | "alloc::collections::BTreeMap::<K, V, A>::range", [_, .span lo hi] =>
    some (.rows (selected lo hi data), .scan lo hi :: xs)
  | "core::iter::Iterator::map", [.rows rs, .mapper] => some (.mapped rs, xs)
  | "core::iter::Iterator::collect", [.mapped rs] => some (.rows rs, xs)
  | "core::clone::Clone::clone", [.pages ps] => some (.pages ps, .clone ps :: xs)
  | "alloc::vec::Vec::<T, A>::is_empty", [.pages ps] =>
    some (.number (Slots.bit ps.isEmpty), xs)
  | "alloc::collections::BTreeMap::<K, V, A>::remove", [_, .number i] =>
    some (.plain, .remove i :: xs)
  | "alloc::collections::BTreeMap::<K, V, A>::insert", [_, .number i, .pages ps] =>
    some (.plain, .insert i ps :: xs)
  | _, _ => none

abbrev Request := DeviceCall.Request (Machine Log)

def bounds (data : Data) (lo hi : Nat) (empty : Bool) : Request :=
  ⟨body_rangeData, UnpersistedMir.rangeData, device (queue data empty),
    begin [] (.number lo) (.number hi), [Slots.bit empty], fun s =>
      s.locals 0 = .rows (selected lo hi data) ∧ s.state.reverse =
        .compare lo hi :: (if empty then [] else [.scan lo hi])⟩

def range (data : Data) (lo hi : Nat) := bounds data lo hi (decide (hi ≤ lo))

def copy (i : Nat) (ps : List Nat) : Request :=
  ⟨body_copyData, UnpersistedMir.copyData, device (queue [] false),
    begin [] (.row i ps) .plain, [], fun s => s.locals 0 = .row i ps ∧ s.state = [.clone ps]⟩

def replace (i : Nat) (ps : List Nat) : Request :=
  ⟨body_replaceData, UnpersistedMir.replaceData, device (queue [] false),
    begin [] (.number i) (.pages ps), path ps,
    fun s => s.state = [if ps.isEmpty then .remove i else .insert i ps]⟩

def Law :=
  (∀ data lo hi, DeviceCall.Valid (range data lo hi)) ∧
    ∀ i ps, DeviceCall.Valid (copy i ps) ∧ DeviceCall.Valid (replace i ps)

end MVCC.QueueDevice
