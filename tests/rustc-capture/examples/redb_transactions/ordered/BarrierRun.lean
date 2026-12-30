-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HeaderFrames
import ReplayDevice

namespace MVCC.BarrierRun
open MirEvidencePublishMir ControllerPath TypedCalls
open ReplayDevice (Tracked)

-- Primitive contract for non_durable_commit. The cache supplies the
-- result of check_io_errors. Track the result, the ControlFlow tag
-- and the local actually read at each switch (even a one-way switch).
-- The no-panic calls on the success path move the private pages, order
-- their writes and then lock the state. Ignore payloads of errors and
-- instructions that only manipulate unrelated locals and borrows.
structure State where
  cache : Option Bool
  control : Option Bool
  tag : Option (Nat × Nat)
  extended : Bool
  ordered : Bool
  phase : Nat
  reply : Option Bool

def begin : State := ⟨none, none, none, false, false, 0, none⟩

def scalar (s : State) : MirView.Input → Option Nat
  | .move ⟨i, []⟩ => s.tag.bind fun t => if t.1 = i then some t.2 else none
  | _ => none

-- The phase encodes the state lock. 0 is before lock, 1 holds
-- the guard, 2 has staged the secondary, 3 has set pending and 4
-- has released the guard. Distinguish dropping the unpersisted lock
-- (local 23) or the pages on error (5) from releasing the state (31).
def step (io : Bool) (s : State) : Instruction → Option State
  | .edge (.call ⟨"tree_store::page_store::cached_file::PagedCachedFile::check_io_errors", _⟩
      [.move ⟨11, []⟩] 10 _) => some { s with cache := some io }
  | .edge (.call ⟨"core::ops::Try::branch", _⟩ [.move ⟨10, []⟩] 9 _) =>
    s.cache.map fun failed => { s with cache := none, control := some failed }
  | .statement (.assign ⟨i, []⟩ (.tag ⟨9, []⟩)) =>
    s.control.map fun failed => { s with tag := some (i, Slots.bit failed) }
  | .edge (.call ⟨"core::ops::FromResidual::from_residual", _⟩ [.move ⟨17, []⟩] 0 _) =>
    if s.control = some true then some { s with reply := some true } else none
  | .edge (.call ⟨"tree_store::page_store::page_manager::UnpersistedState::extend", _⟩
      [.move ⟨20, []⟩, .move ⟨26, []⟩] 19 _) =>
    if s.control = some false then some { s with extended := true } else none
  | .edge (.call ⟨"tree_store::page_store::cached_file::PagedCachedFile::write_barrier", _⟩
      [.move ⟨28, []⟩] 27 _) =>
    if s.extended then some { s with ordered := true } else none
  | .edge (.call ⟨"sync::spin::Mutex::<T>::lock", _⟩ [.move ⟨33, []⟩] 32 _) =>
    if s.ordered then some { s with phase := 1 } else none
  | .edge (.call ⟨"tree_store::page_store::header::DatabaseHeader::write_secondary_slot", _⟩
      [.move ⟨35, []⟩, .move ⟨38, []⟩, .move ⟨39, []⟩, .move ⟨40, []⟩] 34 _) =>
    if s.phase = 1 then some { s with phase := 2 } else none
  | .statement (.assign ⟨41, [.deref, .field 2 _]⟩ (.use (.scalar _ 1) true)) =>
    if s.phase = 2 then some { s with phase := 3 } else none
  | .statement (.assign ⟨0, []⟩ (.aggregate "core::prelude::v1::Ok" _ [.move ⟨43, []⟩])) =>
    some { s with reply := some false }
  | .edge (.drop ⟨31, []⟩ _ false) =>
    if s.phase = 3 then some { s with phase := 4 } else none
  | .edge (.drop ⟨23, []⟩ _ false) | .edge (.drop ⟨5, []⟩ _ false) => some s
  | .statement (.assign ⟨_, _ :: _⟩ _) | .edge (.drop ..) => none
  | _ => some s

def device (io : Bool) : MirEval.Device State := ⟨scalar, fun _ op s => step io s op⟩

-- Check the origins independently of the local numbers. At the
-- secondary write they must be (header, id, data root, system root).
inductive Movement : Nat → Flow.Event → Nat → Prop where
  | lock (f) : Movement 0 (.call 15 f [.field (.input 1) 2]) 1
  | stage (f) : Movement 1
      (.call 18 f [.field (.result 17) 0, .input 4, .input 2, .input 3]) 2
  | mark : Movement 2 (.store (.field (.result 19) 2) (.lit 1)) 3
  | release : Movement 3 (.drop (.result 16)) 4

-- Retain the successful case for the proof of the memory update.
-- It needs no analysis of all the unmatched event shapes.
def advance : (a : Nat) → (e : Flow.Event) → Option { b : Nat // Movement a e b }
  | 0, .call 15 f [.field (.input 1) 2] => some ⟨1, .lock f⟩
  | 1, .call 18 f [.field (.result 17) 0, .input 4, .input 2, .input 3] =>
    some ⟨2, .stage f⟩
  | 2, .store (.field (.result 19) 2) (.lit 1) => some ⟨3, .mark⟩
  | 3, .drop (.result 16) => some ⟨4, .release⟩
  | _, _ => none

def move : MirView.Service Nat := fun a e => (advance a e).map Subtype.val

def monitor := listen WriterMemory.relevant move

def execute (io : Bool) :=
  MirEval.run (ReplayDevice.lift (device io) State.phase monitor) body_barrier
    25 (some 0) (ReplayDevice.start begin)

variable {M : Type}

def memory (h : Header M) (v : Version M) : Nat → WriterMemory.State M
  | 1 => ⟨⟨h, h⟩, h, .staging, []⟩
  | 2 => ⟨⟨Publication.overwrite v h, h⟩, h, .staged, []⟩
  | 3 => ⟨⟨publish h v .deferred, h⟩, h, .ready, []⟩
  | 4 => ⟨⟨publish h v .deferred, h⟩, publish h v .deferred, .idle, [.deferred]⟩
  | _ => WriterMemory.initialState h

def input (io : Bool) :=
  ReplayDevice.actual (device io) State.phase monitor begin

structure Observed (h : Header M) (v : Version M) (io : Bool) (t : Call)
    (vs : List Visit) (s : Tracked State) : Prop where
  checked : TypedPath.Checked body_barrier PublishMir.barrier (input io vs s) t
  raw : Run body_barrier (device io).machine (some 0) begin vs s.data
  only : ∀ ws z, Run body_barrier (device io).machine (some 0) begin ws z →
    ws = vs ∧ z = s.data
  reply : s.data.reply = some io ∧ Flow.reply t.events = s.data.reply
  pages : s.data.extended = !io ∧ s.data.ordered = !io
  frame : MirView.Frame (input io vs s).op (fun x => memory h v x.data.phase)
    (listen WriterMemory.relevant (WriterMemory.step v))
  header : (memory h v s.data.phase).exposed = (HeaderFrames.deferred h v io).header
  released : (memory h v s.data.phase).releases = (HeaderFrames.deferred h v io).releases

def Seen (h : Header M) (v : Version M) (io : Bool) (t : Call) :=
  ∃ vs s, Observed h v io t vs s

def Law :=
  ∀ io, (∃ t, Uses body_barrier [Slots.bit io] t) ∧
    ∀ t, Uses body_barrier [Slots.bit io] t →
      ∀ (M : Type) (h : Header M) (v : Version M), Seen h v io t ∧ ¬Seen h v (!io) t

end MVCC.BarrierRun
