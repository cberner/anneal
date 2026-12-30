-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CloseEvents
import SideWrites
import RangeLog
import DurableRows

namespace MVCC.PublicDriver
open Reclaim Isolation PublicMap DirectoryHeads
open GuardOps (State)
open PublicIsolation (Steps)

-- These are local calls in a single thread. Each reader supplies
-- its guard, lookup and cursor observations. A writer supplies the
-- ordered invocation and the allocator callbacks it actually made.
-- No operation takes a history, model transition or new invariant.
inductive Invoke (f : File) (x : State) (s : ServiceOps.State) :
    Driver.Input Rows → State → ServiceOps.State → Prop where
  | read {op y} (call : ReaderEvents.Invoke f x op y) :
    Invoke f x s (.client (.read op)) y s
  | start (slot : Writers.canStart x.db) :
    Invoke f x s (.client .start) x.start (PhysicalDriver.newWriter s)
  | failedStart (issued : Bool) (slot : Writers.canStart x.db) :
    Invoke f x s (.client .admin) (x.failedStart issued)
      { s with alloc := RollbackOps.discard s.alloc }
  | inspect {w} (q : Query) (v : Answer) (active : x.active w)
      (seen : StagedEdits.Inspect f x w q v) :
    Invoke f x s (.client (.inspect w.version.user.id q v)) x.opened s
  | openTable {w} (active : x.active w)
      (found : QueryCalls.Opened f x.store w.version.user.root) :
    Invoke f x s (.client .admin) x.opened s
  | forget {w} (table : Bool) (active : x.active w) :
    Invoke f x s (.client .admin) (x.forget table) s
  | save {w} (own : Bool) (active : x.active w) (clean : x.dirty = false) :
    Invoke f x s (.client .admin) (x.savepoints (x.tracker.saves.add x.current.user own)) s
  | drop (n : Nat) : Invoke f x s (.client .admin) (x.savepoints (x.tracker.saves.drop n)) s
  | delete {w p} (active : x.active w) (mem : p ∈ x.tracker.saves.live)
      (persistent : p.persistent = true) :
    Invoke f x s (.client .admin) (x.savepoints (x.tracker.saves.delete p.name)) s
  | paginate {w vs} (rows : List Driver.Row) (active : x.active w)
      (input : QueueIndex.Matches x .deferred .data (DurableRows.vectors vs))
      (write : DurableRows.store vs = some (DurableRows.recent x.window.durable rows))
      (sorted : QueueIndex.check x.now .data rows = true) :
    Invoke f x s (.client .admin) (x.paginate (PhysicalDriver.part rows)) s
  | system {w j t} (root : Root) (active : x.active w) (ops : SideWrites.Run f x s w j t) :
    Invoke f x s (.client .admin) (metadata x w root j) { s with alloc := t }
  | change {w j t c} (active : x.active w) (edit : StagedEdits.Call f x s w c j t) :
    Invoke f x s (.client (.change c)) (x.edit w c j) { s with alloc := t }
  | restore {w j xs ps u t} (p : Savepoint Rows) (root : Root)
      (active : x.active w) (live : x.tracker.saves.Usable p)
      (reset : RollbackOps.Restore x.work s.alloc xs u)
      (copy : RestoreRows.Copy x s.pending p.snap.id ps)
      (ops : MemoryOps.Run (api f).config (undo x.work xs) { u with restored := ps } j t) :
    Invoke f x s (.client (.change (restored p root j))) (x.restore w p root j)
      { s with alloc := t }
  | commit {w quick req y t} (op : CloseEvents.Commit f x s w quick req y t) :
    Invoke f x s (.commit w quick req) y t
  | cancel {w r y t} (op : NativeDispatch.Cancel (api f) x s w r y t) :
    Invoke f x s (.cancel w r) y t

inductive Run (f : File) (x : State) (s : ServiceOps.State) :
    Steps → State → ServiceOps.State → RangeLog.Ledger → RangeLog.Ledger → Prop where
  | nil {c} : Run f x s [] x s c c
  | snoc {xs y t i z u c d r} (past : Run f x s xs y t c d)
      (op : Invoke f y t i z u) (tick : RangeLog.Tick d i.event r) :
    Run f x s (xs ++ [i]) z u c r

structure Ready (f : File) (x : State) (s : ServiceOps.State) : Prop where
  valid : Valid (api f) x
  service : NativeDispatch.Usable (api f) x s
  roots : Head f x

def Local (f : File) (x : State) (i : Driver.Input Rows) (y : State) :=
  match i with
  | .client (.read op) => GuardOps.Effect x op y
  | .client (.finish ..) => False
  | .client _ => True
  | .commit w quick req => NativeDispatch.Published x w quick req ∧
    Driver.Effects x y w quick req ∧ Driver.Intermediate (api f) x y w quick req
  | .cancel w r => WriterNative.Across x.db w r.expected ∧
    Cancellation.Matches x.db y.db w r.expected r

structure Replay (f : File) (x : State) (s : ServiceOps.State)
    (xs : Steps) (y : State) (t : ServiceOps.State) (c d : RangeLog.Ledger) : Prop where
  physical : PhysicalDriver.Run (api f) x s xs y t
  history : History (api f) x (xs.map Driver.Input.event) y
  log : Prefix (api f) x (xs.map Driver.Input.event) y
  ready : Ready f y t
  positions : RangeLog.Trace c (xs.map Driver.Input.event) d
  fresh : RangeLog.Beyond c x → RangeLog.Beyond d y
  walks : ∀ i, RangeLog.Vacant c i → RangeLog.Checked f x i y d
  protect : ∀ v, Protects y v → PhysicalDriver.Protected (api f) y t v
  tracked : GuardOps.Accounting y

def Law := ∀ f,
  (∀ pool bits, Start f pool bits →
    Ready f (World.empty [] pool) (PhysicalDriver.initial bits pool)) ∧
  ∀ x s, Ready f x s →
    (∀ i y t, Invoke f x s i y t →
      PhysicalDriver.Invoke (api f) x s i y t ∧ Local f x i y ∧ Ready f y t) ∧
    ∀ xs y t c d, Run f x s xs y t c d → Replay f x s xs y t c d

end MVCC.PublicDriver
