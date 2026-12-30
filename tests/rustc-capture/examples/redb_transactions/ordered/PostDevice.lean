-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AfterRelease
import PostCalls

namespace MVCC.PostDevice
open TagRun ControllerPath ReturnCode MirEvidenceCommitMir

-- Results supplied by the table, storage and tracker services.
-- The callback fold supplies the flag, including on extraction
-- error. Later service values are irrelevant after an early exit.
structure Replies where
  extracted : Bool
  changed : Bool
  flush : Bool
  store : Bool
  checksum : Bool
  memory : Bool
  register : Bool

def service (r : Replies) : Locals
  | 10 => .result false
  | 15 => .result r.extracted
  | 24 => .result r.flush
  | 74 => .result r.store
  | 75 => .result r.checksum
  | 46 => .result r.memory
  | 55 => .result r.register
  | _ => .plain

def write (s : TagRun.State) (i : Nat) (v : Cell) :=
  { s with writes := (i, v) :: s.writes }

-- Input 4 records whether the purge horizon differs from the
-- sentinel. Keep the mutable borrow through construction of the
-- closure. Require that same borrow and a clear flag at extraction.
def step (r : Replies) (pc : Nat) (op : Instruction) (s : TagRun.State) :
    Option TagRun.State :=
  match op with
  | .statement (.assign ⟨k, []⟩ (.binary "Ne" a (.constant _ "core::num::<impl u64>::MAX"))) =>
    match operand s.locals a with
    | .variant n => some (write s k (.scalar n))
    | _ => none
  | .statement (.assign ⟨k, []⟩ (.borrow _ true ⟨22, []⟩)) =>
    some (write s k (.guard 22))
  | .statement (.assign ⟨k, []⟩ (.aggregate
      "transactions::WriteTransaction::process_data_freed_pages_after_commit::{closure#1}"
      _ [a, _, _])) =>
    match operand s.locals a with
    | .guard 22 => some (write s k AfterRelease.closure)
    | _ => none
  | .edge (.call _ args _ _) => do
    let t ← TagRun.step ⟨blank, service r⟩ pc op s
    if pc = 15 then
      match args, s.locals 22 with
      | [_, _, _, a], .scalar 0 =>
        match operand s.locals a with
        | .fields f =>
          match f 0 with
          | .guard 22 => some (write t 22 (.scalar (digit r.changed)))
          | _ => none
        | _ => none
      | _, _ => none
    else some t
  | _ => TagRun.step ⟨blank, service r⟩ pc op s

def device (r : Replies) : MirEval.Device TagRun.State := ⟨scalar, step r⟩

def initial (bounded : Bool) :=
  start ⟨put blank 4 (.variant (digit bounded)), blank⟩

inductive Action where
  | extract (changed : Bool)
  | empty
  | attempt (next : After)

def answers : Action → Replies
  | .extract changed => ⟨true, changed, false, false, false, false, false⟩
  | .empty => ⟨false, false, false, false, false, false, false⟩
  | .attempt .flush => ⟨false, true, true, false, false, false, false⟩
  | .attempt .store => ⟨false, true, false, true, false, false, false⟩
  | .attempt .checksum => ⟨false, true, false, false, true, false, false⟩
  | .attempt .barrier => ⟨false, true, false, false, false, true, false⟩
  | .attempt (.registered err) => ⟨false, true, false, false, false, false, err⟩

def choices : Action → List Nat
  | .extract _ => [1, 1]
  | .empty => [0, 0, 1]
  | .attempt a => 0 :: 1 :: a.ds

def summary : Action → ReturnCode.Report
  | .extract _ => ReturnCode.before
  | .empty => ⟨none, false, false, false⟩
  | .attempt a => a.report

structure Result where
  path : List Nat
  result : Cell
  memoryCalled : Bool
  reserved : Bool

def observe (vs : List ControllerPath.Visit) (s : TagRun.State) : Result :=
  ⟨decisions vs, s.locals 0, s.sites.contains (some 46), s.sites.contains (some 52)⟩

def expected (b : Bool) (a : Action) : Result :=
  ⟨Slots.bit b :: choices a, .result (summary a).failed,
    (summary a).memory.isSome, (summary a).reserve⟩

-- The call at 15 mutates a borrowed local. The usual whole-call
-- symbolic environment does not model that mutation. Project the
-- returning typed execution directly and join the two symbolic
-- segments at the same callback cut in PostFrames.
structure Call (M : Type) where
  machine : Machine M
  view : DeviceImage.View M TagRun.State
  entry : M
  blocks : List ControllerPath.Visit
  after : M

variable {M : Type}

structure Started (i : Call M) (b : Bool) (a : Action) : Prop where
  run : Run body_epilogue i.machine (some 0) i.entry i.blocks i.after
  steps : DeviceImage.Local body_epilogue i.machine (device (answers a)) i.view
  valid : i.view.valid i.entry
  initial : i.view.read i.entry = initial b

structure Bound (i : Call M) (b : Bool) (a : Action) : Prop where
  valid : i.view.valid i.after
  execution : Run body_epilogue (device (answers a)).machine (some 0) (initial b)
    i.blocks (i.view.read i.after)
  fixed : ∀ vs y, Run body_epilogue i.machine (some 0) i.entry vs y →
    vs = i.blocks ∧ i.view.read y = i.view.read i.after
  result : observe i.blocks (i.view.read i.after) = expected b a

def Law :=
  (∀ b a, ∃ i : Call TagRun.State, Started i b a) ∧
  ∀ M (i : Call M) b a, Started i b a → Bound i b a

end MVCC.PostDevice
