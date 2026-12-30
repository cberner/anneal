-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DecrementRun

namespace MVCC.LockRun
open MirEvidenceTxReadMir TypedCalls ReaderFrames
open ControllerPath (Instruction decisions Run)

-- Only first acquisition invokes lock_mp_transaction. Include its
-- compensating failure path as a separate, injected service result.
-- ExclusiveWriter uses the successful service in ordinary executions.
inductive Job where
  | acquire
  | compensate
  | release

def Job.before : Job → Nat
  | .release => 1
  | _ => 0

def Job.after : Job → Nat
  | .acquire => 1
  | _ => 0

def Job.body : Job → MirView.Body
  | .release => body_removeRef
  | _ => body_addRef

def Job.projection : Job → Flow.Body
  | .release => TxReadMir.removeRef
  | _ => TxReadMir.addRef

def Job.path (n : Nat) : Job → List Nat
  | .acquire => acquirePath n
  | .compensate => [1, 1]
  | .release => releasePath n

def Job.possible (n : Nat) : Job → Prop
  | .compensate => n = 0
  | _ => True

-- The entry is represented by the other active count n, the total
-- baseline n + k, and this one reference. k counts persistent pins.
-- At the active-lock call record both the full count and the active
-- count. Checked subtraction on that pair is proved separately.
structure State where
  active : Nat
  base : Nat
  own : Nat
  borrowed : Bool
  cell : Option Nat
  sum : Option Nat
  query : Option (Nat × Nat)
  test : Option (Nat × Nat)
  lockError : Option Bool
  decrement : Option Nat
  unlocked : Bool
  reply : Option Bool

def begin (j : Job) (n k : Nat) : State :=
  ⟨n, n + k, j.before, false, none, none, none, none, none, none, false, none⟩

def State.ask (s : State) :=
  { s with query := some (s.base + s.own, s.active + s.own) }

def State.drop (s : State) : Option State :=
  if s.own = 1 then some { s with decrement := some (s.base + 1), own := 0 } else none

def State.compare (s : State) (slot want : Nat) :=
  s.query.map fun pair => { s with test := some (slot, Slots.bit (pair.2 == want)) }

def scalar (overflow : Bool) (s : State) : MirView.Input → Option Nat
  | .move ⟨9, [.field 1 _]⟩ => s.sum.map fun _ => Slots.bit overflow
  | .move ⟨i, []⟩ => s.test.bind fun a => if i = a.1 then some a.2 else none
  | _ => none

def increment (fail : Bool) (s : State) : Instruction → Option State
  | .edge (.call ⟨"alloc::collections::BTreeMap::<K, V, A>::entry", _⟩
      [.move ⟨7, []⟩, .move ⟨8, []⟩] 6 _) => some { s with borrowed := true }
  | .edge (.call ⟨"alloc::collections::btree_map::Entry::<'a, K, V, A>::or_insert", _⟩
      [.move ⟨6, []⟩, .scalar _ 0] 5 _) => if s.borrowed then some { s with cell := some s.base } else none
  | .statement (.assign ⟨9, []⟩
      (.binary "AddWithOverflow" (.copy ⟨5, [.deref]⟩) (.scalar _ 1))) =>
    s.cell.map fun n => { s with sum := some (n + 1) }
  | .statement (.assign ⟨5, [.deref]⟩ (.use (.move ⟨9, [.field 0 _]⟩) true)) =>
    s.sum.map fun _ => { s with own := 1 }
  | .edge (.call ⟨"transaction_tracker::State::active_transaction_lock_references", _⟩
      [.move ⟨13, []⟩, .move ⟨14, []⟩] 12 _) => some s.ask
  | .statement (.assign ⟨11, []⟩ (.binary "Eq" (.move ⟨12, []⟩) (.scalar _ 1))) =>
    s.compare 11 1
  | .edge (.call ⟨"tree_store::page_store::page_manager::TransactionalMemory::lock_mp_transaction", _⟩
      [.move ⟨16, []⟩, .move ⟨17, []⟩, .move ⟨18, []⟩] 15 _) =>
    some { s with lockError := some fail }
  | .statement (.assign ⟨i, []⟩ (.tag ⟨15, []⟩)) =>
    s.lockError.map fun err => { s with test := some (i, Slots.bit err) }
  | .edge (.call ⟨"transaction_tracker::State::decrement_reference_count", _⟩
      [.move ⟨23, []⟩, .move ⟨24, []⟩] 22 _) => s.drop
  | .statement (.assign ⟨0, []⟩ (.aggregate "core::prelude::v1::Err" _ [.move ⟨25, []⟩])) =>
    some { s with reply := some true }
  | .statement (.assign ⟨0, []⟩ (.aggregate "core::prelude::v1::Ok" _ [.move ⟨26, []⟩])) =>
    some { s with reply := some false }
  | .edge (.call ..) | .statement (.assign ⟨_, _ :: _⟩ _) => none
  | _ => some s

def decrement (s : State) : Instruction → Option State
  | .edge (.call ⟨"transaction_tracker::State::decrement_reference_count", _⟩
      [.move ⟨5, []⟩, .move ⟨6, []⟩] 4 _) => s.drop
  | .edge (.call ⟨"transaction_tracker::State::active_transaction_lock_references", _⟩
      [.move ⟨9, []⟩, .move ⟨10, []⟩] 8 _) => some s.ask
  | .statement (.assign ⟨7, []⟩ (.binary "Eq" (.move ⟨8, []⟩) (.scalar _ 0))) =>
    s.compare 7 0
  | .edge (.call ⟨"transaction_tracker::State::release_active_transaction_lock", _⟩
      [.move ⟨12, []⟩, .move ⟨13, []⟩] 11 _) => some { s with unlocked := true }
  | .edge (.call ..) | .statement (.assign ⟨_, _ :: _⟩ _) => none
  | _ => some s

def device (j : Job) (overflow : Bool) : MirEval.Device State :=
  ⟨scalar overflow, fun _ op s =>
    match j with
    | .acquire => increment false s op
    | .compensate => increment true s op
    | .release => decrement s op⟩

def input (j : Job) (n k : Nat) :=
  ReplayDevice.actual (device j false) State.own ReadCode.effect (begin j n k)

def execute (j : Job) (n k : Nat) :=
  MirEval.run (ReplayDevice.lift (device j false) State.own ReadCode.effect)
    j.body 15 (some 0) (ReplayDevice.start (begin j n k))

structure Report where
  units : Nat
  sum : Option Nat
  query : Option (Nat × Nat)
  lock : Option Bool
  decrement : Option Nat
  unlocked : Bool
  reply : Option Bool

def report (s : State) : Report :=
  ⟨s.own, s.sum, s.query, s.lockError, s.decrement, s.unlocked, s.reply⟩

def expect (n k : Nat) : Job → Report
  | .acquire => ⟨1, some (n + k + 1), some (n + k + 1, n + 1),
      if n = 0 then some false else none, none, false, some false⟩
  | .compensate => ⟨0, some (n + k + 1), some (n + k + 1, n + 1),
      some true, some (n + k + 1), false, some true⟩
  | .release => ⟨0, none, some (n + k, n), none, some (n + k + 1), n == 0, none⟩

-- The count must be representable at entry. For addRef its checked
-- addition must also fit. The overflow assertion otherwise prevents
-- any normal return, including a compensating decrement.
def full (n k : Nat) := decide (18446744073709551615 ≤ n + k)

def Nested (n k : Nat) (s : State) :=
  ∀ total, s.decrement = some total →
    total = n + k + 1 ∧ ReaderCounts.decrement total = some (n + k) ∧
    (∃ u, Uses body_decrement (releasePath (n + k)) u) ∧
    ∀ u, Uses body_decrement (releasePath (n + k)) u →
      DecrementRun.Seen (n + k) u

structure Observed (j : Job) (n k : Nat) (t : Call) (vs : List ControllerPath.Visit)
    (s : ReplayDevice.Tracked State) : Prop where
  checked : TypedPath.Checked j.body j.projection (input j n k vs s) t
  raw : Run j.body (device j false).machine (some 0) (begin j n k) vs s.data
  only : ∀ ws y, Run j.body (device j false).machine (some 0) (begin j n k) ws y →
    ws = vs ∧ y = s.data
  frame : MirView.Frame (input j n k vs s).op (fun x => n + k + x.data.own)
    ReaderCounts.changeCount
  choices : decisions vs = j.path n
  result : report s.data = expect n k j
  active : ∀ total locks, s.data.query = some (total, locks) →
    ReadCode.activeLocks total k = some locks
  nested : Nested n k s.data

def Seen (j : Job) (n k : Nat) (t : Call) :=
  ∃ vs s, Observed j n k t vs s

-- For acquisition, reinstate the u64 overflow test on the very same
-- path, record and final state as the abstract counted execution.
def Returns (j : Job) (n k : Nat) (t : Call) :=
  ∃ vs s, Observed j n k t vs s ∧
    Run j.body (device j (full n k)).machine (some 0) (begin j n k) vs s.data

def Law :=
  (∀ j n k, Job.possible n j →
    (∃ t, Uses j.body (j.path n) t) ∧
    ∀ t, Uses j.body (j.path n) t ↔
      Seen j n k t ∧ Completed t ReaderCounts.changeCount
        (n + k + j.before) (n + k + j.after)) ∧
  ∀ j n k t, j = .acquire ∨ j = .compensate → Seen j n k t →
    (Returns j n k t ↔ n + k < 18446744073709551615)

end MVCC.LockRun
