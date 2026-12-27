-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostCode
import Cancellation

namespace MVCC.Outcome
open ReturnCode Writers

-- Service replies, in execution order. No reply contains an End,
-- a publication decision, or a choice of which header slot to read.
-- io reports an error at the non-durable memory barrier. A successful
-- call can be followed by a failed durable-id lookup or tracker pin.
structure Stored where
  data : Bool
  system : Bool

def Stored.more (s : Stored) := s.data || s.system

inductive Deferred where
  | io
  | lookup
  | register (pin : Pin)

inductive Job where
  | flush
  | store
  | checksum
  | save (system : Root) (io stored : Bool) (pin : Pin)

inductive Sweep where
  | off
  | extract (bounded : Bool)
  | empty (bounded : Bool)
  | freed (bounded : Bool) (p : Nat) (ps : List Nat) (job : Job)

structure Policy where
  shrink : Option Bool
  two : Bool
  shrunk : Bool
  valid : shrunk = true → shrink.isSome = true

inductive Request where
  | directory (mode : Durability)
  | record
  | preparation (atCall : Early)
  | barrier (stored : Stored) (result : Deferred)
  | disk (failure : Publication.Error)
  | write (policy : Policy) (sweep : Sweep)

def Request.mode : Request → Durability
  | .directory m => m
  | .preparation e => e.mode
  | .barrier _ _ => .deferred
  | _ => .immediate

-- The reference classification is independent of the controller.
-- In particular a failure processing frees cannot undo the primary.
def Request.expected : Request → End
  | .directory m => .before m
  | .preparation e => .before e.mode
  | .record | .disk _ => .before .immediate
  | .barrier _ .io => .before .deferred
  | .barrier _ .lookup => .installed .deferred true
  | .barrier _ (.register pin) => .installed .deferred pin.failed
  | .write _ .off | .write _ (.empty _) => .installed .immediate false
  | .write _ (.freed _ _ _ (.save system false _ pin)) => .epilogue system pin.failed
  | .write _ _ => .installed .immediate true

variable {M : Type}

-- Run both interpreters on the very same memory trace. The caller
-- uses its Result to decide where to continue. Retain the local
-- header even on failure, including a failed resize or final flush.
def memory (h : Header M) (v : Version M) (path : Option (List Flow.Event)) :=
  (Publication.execute h v path).bind fun header =>
    (path.bind Flow.reply).map fun failed => (header, failed)

def localIO (h : Header M) (v : Version M) (io : Bool) :=
  memory h v (Flow.trace PublishMir.barrier [Slots.bit io])

structure Post (M : Type) where
  header : Header M
  reserved : Option Root
  response : Option Bool

def response (h : Header M) (system : Root) (report : Report) : Post M :=
  ⟨h, if report.reserve then some system else none, some report.failed⟩

def swept (bounded : Bool) (p : Nat) (ps : List Nat) (a : After) :=
  (CommitCode.afterSweep bounded (p :: ps) none a.ds).bind inspect

def save (h : Header M) (v : Version M) (bounded : Bool) (p : Nat)
    (ps : List Nat) (system : Root) (io stored : Bool) (pin : Pin) :=
  (localIO h (extra v system) io).bind fun result =>
    let next := if result.2 then some After.barrier else (pin.run stored).map After.registered
    next.bind fun a => (swept bounded p ps a).map (response result.1 system)

def epilogue (h : Header M) (v : Version M) : Sweep → Option (Post M)
  | .off => some ⟨h, none, none⟩
  | .extract b => ((extractError b).bind inspect).map (response h none)
  | .empty b =>
    ((CommitCode.afterSweep b [] none [1]).bind inspect).map (response h none)
  | .freed b p ps .flush => (swept b p ps .flush).map (response h none)
  | .freed b p ps .store => (swept b p ps .store).map (response h none)
  | .freed b p ps .checksum => (swept b p ps .checksum).map (response h none)
  | .freed b p ps (.save s io stored pin) => save h v b p ps s io stored pin

-- A checkpoint at the return to commit_inner_helper. Installation
-- needs an actual call and a successful result from the memory layer.
-- A later error can affect the latch but cannot erase the call.
structure Returned (M : Type) where
  header : Header M
  installed : Bool
  reserved : Option Root
  failed : Bool

def observe (h : Header M) (io : Bool) (reserved : Option Root)
    (report : Report) : Returned M :=
  ⟨h, report.memory.isSome && !io, if report.post then reserved else none,
    report.failed⟩

def deferred (h : Header M) (v : Version M) (stored : Stored) (result : Deferred) :=
  let io := match result with | .io => true | _ => false
  (localIO h v io).bind fun out =>
    let next := if out.2 then some Late.barrier else match result with
      | .register pin => ((work stored.data stored.system).bind pin.run).map
        (fun fail => if fail then Late.register else .ok)
      | .lookup => some .lookup
      | .io => none
    next.bind fun late =>
      ((later stored.data late).bind inspect).map (observe out.1 out.2 none)

def durable (h : Header M) (v : Version M) (r : Repair)
    (path : Option (List Flow.Event)) (sweep : Sweep) :=
  (memory h v path).bind fun out =>
    let next := if out.2 then some (Post.mk out.1 none none)
      else epilogue out.1 v sweep
    next.bind fun x =>
      ((direct r out.2 x.response).bind inspect).map
        (observe x.header out.2 x.reserved)

def invoke (h : Header M) (v : Version M) (r : Repair) : Request → Option (Returned M)
  | .directory _ | .record => some ⟨h, false, none, true⟩
  | .preparation e => ((e.log r).bind inspect).map (observe h false none)
  | .barrier stored result => deferred h v stored result
  | .disk e => durable h v r (Publication.failedEvents e r.quick) .off
  | .write cfg sweep =>
    durable h v r (Publication.durableEvents cfg.shrink (r.quick || cfg.two) cfg.shrunk)
      sweep

-- The outer result, latch and selected callee come from the caller.
-- The header is the result of executing stores, independently of the
-- End decoded here. A missing callee implies an early exit.
structure Result (M : Type) where
  outcome : End
  header : Header M
  error : Bool
  invalidated : Bool

def decode (requested : Durability) (x : Returned M)
    (actual : Option Durability × Bool × Bool) : Result M :=
  let failed := actual.2.1
  let outcome := match actual.1 with
    | none => End.before requested
    | some m =>
      if x.installed then match x.reserved with
        | none => End.installed m failed
        | some s => End.epilogue s failed
      else End.before m
  ⟨outcome, x.header, failed, actual.2.2⟩

def forward (req : Request) (mode : Durability) (repair restore : Bool)
    (x : Returned M) :=
  let flush := match req with | .directory _ => true | _ => false
  let store := match req with | .record => true | _ => false
  let log := CommitCode.caller mode repair restore flush store x.failed
  (log.bind answer).map (decode mode x)

-- Reaching the repair call itself requires quick repair and a
-- previously clear repair flag. A failed checksum can follow any of
-- the three repair branches.
def Request.possible (r : Repair) : Request → Bool
  | .preparation e => e.possible r
  | _ => true

def run (h : Header M) (w : Draft M) (r : Repair) (restore changed : Bool)
    (req : Request) :=
  if req.possible r then
    (CommitCode.configured changed req.mode).bind fun m =>
      (invoke h w.version r req).bind (forward req m r.quick restore)
  else none

-- The setter refuses a downgrade with persistent savepoint changes.
-- This rejection occurs before a commit and leaves the writer live.
def Enabled (r : Repair) (changed : Bool) (req : Request) :=
  req.possible r = true ∧ (req.mode = .deferred → changed = false)

def effect (h : Header M) (w : Draft M) (e : End) : Result M :=
  ⟨e, evolve h w e, invalidate e, invalidate e⟩

def Law :=
  ∀ M (db : Database M) (w : Draft M) quick restore changed req,
    let r := policy quick db.repair
    (Enabled r changed req →
      run db.header w r restore changed req = some (effect db.header w req.expected) ∧
      Transition db w req.expected) ∧
    (¬Enabled r changed req → run db.header w r restore changed req = none)

def Commit : End → Prop
  | .installed _ _ | .epilogue _ _ | .before _ => True
  | _ => False

def Permitted (changed : Bool) (e : End) :=
  Cancellation.Legal e ∧
    match e with
    | .before .deferred | .installed .deferred _ => changed = false
    | _ => True

-- There must be an enabled service schedule in the appropriate
-- controller. Bind all compatible commit schedules to the actual
-- final header and allocator latch. Abort witnesses include the
-- repair flag, drain permission and error reported by the outer call.
def Realized (db d : Database M) (w : Draft M) (e : End) (changed : Bool) :=
  Permitted changed e ∧
  (¬Commit e → ∃ args, Cancellation.Matches db d w e args) ∧
  (Commit e → ∃ quick req, Enabled (policy quick db.repair) changed req ∧
    req.expected = e) ∧
  ∀ quick restore req, Enabled (policy quick db.repair) changed req →
    req.expected = e →
    ∃ failed, run db.header w (policy quick db.repair) restore changed req =
      some ⟨e, d.header, failed, failed⟩ ∧
      d.invalid = (db.invalid || failed) ∧ failed = invalidate e

end MVCC.Outcome
