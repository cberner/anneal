-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutCloseSpec

namespace MutCursor
open Spec
open Scan (Data ok absent)

inductive Request where
  | peek (d : Side)
  | change (erase : Bool) (d : Side)
  | insert (d : Side) (e : Entry)

def Request.method : Request → Method
  | .peek d => MutCursor.peek d
  | .change b d => MutCursor.change b d
  | .insert d _ => MutCursor.insert d

def Request.args : Request → List Data
  | .insert _ e => insertArgs e
  | _ => []

def Request.legal (a : Profile) : Request → Prop
  | .insert _ e => Typed a e
  | _ => True

def Request.error (why : Error) : Request → Data
  | .insert _ _ => why.insert
  | _ => why.result

variable {a : Profile}

-- A failed length check returns a wrapped StorageError::ValueTooLarge.
-- Like UnorderedKey, it leaves the cursor usable and records no edit.
def Answer (z : Storage a) (i : Image) (s : State) (l r : List Entry) (req : Request)
    (j : Image) (t : State) (u v : List Entry) (reply : Reply) :=
  match req with
  | .peek d =>
    j = i ∧ u = l ∧ v = r ∧ reply.edit = Edit.skip ∧
    ∃ out, reply.out = ok out ∧ Peeked z i s l r d out t reply.log ∧
      Gives a i (neighbor d l r) out
  | .change erase d => Changed z i s l r d erase j t u v reply
  | .insert d e =>
    Put z i s l r (descending d) e j t u v reply.out reply.log ∧
    InsertMap a l r e u v reply.out ∧
    ((reply.out = accepted ∧ reply.edit = Edit.put e) ∨
      (reply.out ≠ accepted ∧ reply.edit = Edit.skip))

def Failure (z : Storage a) (i : Image) (s : State) (l r : List Entry) (req : Request)
    (why : Error) (t : State) (log : List Event) (recovery : Recovery) :=
  match req with
  | .peek d => PeekFault z i l r s d why t log recovery
  | .change erase d => ChangeFault z i d s l r erase why t log recovery
  | .insert d e => InsertFault z i s l r (descending d) e why t log recovery

structure Call (z : Storage a) (i : Image) (s : State) (l r : List Entry) (req : Request)
    (j : Image) (t : State) (u v : List Entry) (reply : Reply) : Prop where
  answer : Answer z i s l r req j t u v reply
  ran : Public req.method s req.args reply.out t false reply.log
  next : Ready a j t u v

def Stopped (z : Storage a) (i : Image) (s : State) (l r : List Entry)
    (req : Request) :=
  ∃ why t log recovery, Failure z i s l r req why t log recovery ∧
    Public req.method s req.args (req.error why) t true log ∧
    ∀ last : Storage a, CleanUp last i s l r t

def Progress : Prop :=
  ∀ a i s l r, Ready a i s l r → ∀ req : Request, req.legal a → ∀ z : Storage a,
    (∃ j t u v reply, Call z i s l r req j t u v reply) ∨ Stopped z i s l r req

abbrev Requests (a : Profile) := List (Request × Storage a)

def Legal (plan : Requests a) := ∀ req z, (req, z) ∈ plan → req.legal a

-- Consecutive calls share both the physical cursor and the logical
-- split. A call boundary includes releasing the returned guards.
inductive History (a : Profile) :
    Image → State → List Entry → List Entry → Requests a →
    Image → State → List Entry → List Entry → List Reply → Prop where
  | done {i s l r} : History a i s l r [] i s l r []
  | step {i s l r req z j t u v reply rest k w x y replies}
      (call : Call z i s l r req j t u v reply)
      (more : History a j t u v rest k w x y replies) :
    History a i s l r ((req, z) :: rest) k w x y (reply :: replies)

-- Interpret the public replies once in order. A deletion cancels the
-- current value, not a later insertion of the same key.
def Edit.apply (key : Bytes) (old : Option Bytes) : Edit → Option Bytes
  | .skip => old
  | .put e => if key = e.1 then some e.2 else old
  | .erase e => if key = e.1 then none else old

def Edit.adds : Edit → Nat
  | .put _ => 1
  | _ => 0

def Edit.removes : Edit → Nat
  | .erase _ => 1
  | _ => 0

def replay (key : Bytes) (old : Option Bytes) : List Reply → Option Bytes
  | [] => old
  | r :: rest => replay key (r.edit.apply key old) rest

def tally (count : Edit → Nat) : List Reply → Nat
  | [] => 0
  | r :: rest => count r.edit + tally count rest

def Exact (before after : List Entry) (replies : List Reply) :=
  after.length + tally Edit.removes replies = before.length + tally Edit.adds replies ∧
  ∀ key, lookup key after = replay key (lookup key before) replies

def ExactlyOnce : Prop :=
  ∀ a i s l r plan j t u v replies, History a i s l r plan j t u v replies →
    replies.length = plan.length ∧ Exact (l ++ r) (u ++ v) replies ∧
    ∀ (last : Storage a) failed k, Closed last j t u v failed k → Exact (l ++ r) k.rows replies

-- Either run every call and finalize, or stop on the first failed
-- service. Blocked covers any remaining public requests after failure.
def Session (a : Profile) (i : Image) (s : State) (l r : List Entry)
    (plan : Requests a) (last : Storage a) :=
  ∃ j t u v replies pre, History a i s l r pre j t u v replies ∧
    ((plan = pre ∧ Finalizes last j t u v false) ∨
     ∃ req z rest, plan = pre ++ (req, z) :: rest ∧ Stopped z j t u v req)

def Sessions : Prop :=
  ∀ a i, Valid a i → ∀ high b, Scan.Legal a.cfg b →
    ∀ (fetch : Fetch) (plan : Requests a), Legal plan → ∀ last,
    (∃ pos l r log, Arrived a fetch.allow (boundary high b) i pos log ∧
      Split a i (boundary high b) l r ∧ At a i pos l r ∧
      Open high i.root b (ok (clean i.root pos).live) log ∧
      Session a i (clean i.root pos) l r plan last) ∨
    ∃ log, Denied a fetch.allow (boundary high b) fetch.error i log ∧
      Open high i.root b fetch.error.result log

end MutCursor
