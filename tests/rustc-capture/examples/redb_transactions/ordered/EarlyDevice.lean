-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyTurns
import DurableDevice

namespace MVCC.EarlyDevice
open TagRun ControllerPath ReturnCode EarlyTurns

-- The primitive service fails at the named call. A data store may
-- already have succeeded several times at that same block. Deletion
-- passes through map_err at 52, after the call at 139.
def site : Early → Nat
  | .delete => 139
  | e => (failure e).source

def turns (n : Nat) : Early → Nat
  | .pending | .firstFlush => 0
  | _ => n

structure State where
  tags : TagRun.State
  left : Nat

def yieldTag (left : Nat) (extra : Bool) : Cell :=
  match left with
  | 0 => .variant (digit extra)
  | _ + 1 => .variant 1

def storeError (stop : Nat) : Nat → Cell
  | 0 => .result (stop == 7)
  | _ + 1 => .result false

def durable (r : Repair) (stop left : Nat) : Nat → Cell
  | 4 => yieldTag left (stop == 7)
  | 7 => storeError stop left
  | 15 => .result (stop == 15)
  | 24 => .result (stop == 24)
  | 31 => .result (stop == 31)
  | 137 => .result (stop == 137)
  | 138 => .result false
  | 46 => .result (stop == 46)
  | 139 => .result (stop == 139)
  | 59 => .scalar (match r with | .blocked => 1 | _ => 0)
  | 62 => .result (stop == 62)
  | 69 => .result (stop == 69)
  | _ => .plain

def deferred (stop left : Nat) : Nat → Cell
  | 3 => .result (stop == 3)
  | 10 | 21 => .result false
  | 15 => .result (stop == 15)
  | 27 => yieldTag left false
  | 34 => .result (stop == 34)
  | 40 => .result (stop == 40)
  | 43 => .result (stop == 43)
  | _ => .plain

-- Only tags are observed here. EarlyTurns checks the symbolic
-- iterator arguments. No assumption about the remaining values
-- or the unvisited suffix of a failed scan is required.
def step (m : Durability) (r : Repair) (stop pc : Nat) (op : Instruction)
    (s : State) : Option State := do
  let (reply, count) := match m with
    | .immediate => (durable r stop s.left, 7)
    | .deferred => (deferred stop s.left, 29)
  let tags ← TagRun.step ⟨blank, reply⟩ pc op s.tags
  let left := match op with
    | .edge (.call ..) => bif pc == count then s.left.pred else s.left
    | _ => s.left
  some ⟨tags, left⟩

def device (m : Durability) (r : Repair) (stop : Nat) : MirEval.Device State :=
  ⟨fun s => scalar s.tags, step m r stop⟩

def initial (m : Durability) (n : Nat) (r : Repair) : State :=
  let args := match m with
    | .immediate => put blank 1 (DurableDevice.writer r.quick)
    | .deferred => blank
  ⟨start ⟨args, blank⟩, n⟩

def Failed (stop : Nat) (s : State) :=
  s.tags.locals 0 = .result true ∧ s.tags.replies.head? = some (stop, true) ∧ s.left = 0

def projection : Durability → Flow.Body
  | .immediate => CommitMir.durableCommit
  | .deferred => CommitMir.volatileCommit

def runAt (m : Durability) (n : Nat) (r : Repair) (stop : Nat) (ds : List Nat) :
    DeviceCall.Request State :=
  ⟨body m, projection m, device m r stop, initial m n r, ds, Failed stop⟩

def request (n : Nat) (r : Repair) (e : Early) :=
  runAt e.mode (turns n e) r (site e) (path n r e)

def Law := ∀ n r e, Early.possible r e = true → DeviceCall.Valid (request n r e)

end MVCC.EarlyDevice
