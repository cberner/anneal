-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HeaderFrames
import TagRun

namespace MVCC.PublishRun
open MirEvidencePublishMir TagRun Outcome

-- Inputs to TransactionalMemory::commit. A service can fail only at
-- its call. In particular the resize result does not determine whether
-- resize runs. The successful try_shrink payload does.
def mode : Option Bool → Nat
  | none => 2
  | some b => digit b

def driver (shrink : Option Bool) (two shrunk : Bool) (fault : Option Nat) : Inputs :=
  let args := put (put blank 5 (.scalar (digit two))) 6 (.variant (mode shrink))
  let fail := fun pc => fault == some pc
  ⟨args, fun pc => match pc with
    | 2 | 35 | 41 | 49 | 58 | 64 | 71 | 101 => .result (fail pc)
    | 18 => if fail pc then .result true else .okBool shrunk
    | 108 | 113 | 132 => .result false
    | 26 | 119 | 121 => .fields blank
    | 29 | 117 => .scalar 1
    | 57 => .scalar 0
    | _ => .plain⟩

-- The clone and both mutable dereferences name distinct MIR locals.
-- The latter two access the same shared receiver under its new lock.
-- As in HeaderFrames, assume a newer id, unchanged old secondary,
-- successful locks and ExclusiveWriter mode.
def rotated (two : Bool) : Stores :=
  [(40, 2, .scalar (digit two)), (40, 3, .scalar 0)]

def installed (two : Bool) : Stores :=
  let copy := Cell.fields (put (put blank 2 (.scalar (digit two))) 3 (.scalar 0))
  rotated two ++ [(229, 0, copy), (231, 2, .scalar 0)]

def prepare := [(2, false), (132, false)]
def first := [(35, false), (41, false)]
def phase (two : Bool) := if two then [(49, false)] else []
def second := [(58, false), (64, false), (71, false)]

def success (shrink : Option Bool) (two shrunk : Bool) : Case :=
  let replies := prepare ++ (if shrink.isSome then [(18, false)] else []) ++ first ++
    phase two ++ second ++ (if shrunk then [(101, false)] else []) ++
    [(108, false), (113, false)]
  ⟨body_publish, PublishMir.publish, driver shrink two shrunk none,
    Publication.choices shrink two shrunk ++ [1],
    ⟨.result false, replies, [64, 109, 200], installed two⟩⟩

def site : Publication.Error → Nat
  | .check => 2
  | .shrink => 18
  | .hold1 => 35
  | .disk1 => 41
  | .flush1 => 49
  | .hold2 => 58
  | .disk2 => 64
  | .flush2 => 71
  | .resize => 101

-- A requested shrink can fail before returning a Boolean. A resize
-- can fail only after try_shrink returned true. A first flush exists
-- only when the caller selected the two-phase protocol.
def Reachable (cfg : Policy) : Publication.Error → Prop
  | .shrink => cfg.shrink.isSome = true
  | .resize => cfg.shrunk = true
  | .flush1 => cfg.two = true
  | _ => True

structure Fault where
  policy : Policy
  site : Publication.Error
  occurs : Reachable policy site

def Fault.effective (a : Fault) (quick : Bool) : Fault :=
  let cfg := { a.policy with two := quick || a.policy.two }
  ⟨cfg, a.site, by
    obtain ⟨⟨s, b, h, v⟩, e, step⟩ := a
    cases e with
    | flush1 =>
      change b = true at step
      change (quick || b) = true
      rw [step, Bool.or_true]
    | _ => exact step⟩

-- End each trace at its own FromResidual and error cleanup. Early
-- failures retain the chosen shrink mode even when the result would
-- only be read later.
def path (shrink : Option Bool) (two : Bool) (e : Publication.Error) : List Nat :=
  let n := mode shrink
  let enter := if shrink.isSome then [0, n, 0, n, 0] else [0, 2, 1]
  let write := enter ++ [1, 0, 0]
  let swap := write ++ Publication.phasePath two
  match e with
  | .check => [1]
  | .shrink => [0, n, 0, n, 1, 1]
  | .hold1 => enter ++ [1, 1, 0]
  | .disk1 => enter ++ [1, 0, 1, 0]
  | .flush1 => write ++ [1, 1, 0]
  | .hold2 => swap ++ [1, 0]
  | .disk2 => swap ++ [0, 1, 0]
  | .flush2 => swap ++ [0, 0, 1, 0]
  | .resize => swap ++ [0, 0, 0, 0, 1, 1, 0]

def failure (f : Fault) : Case :=
  let ⟨cfg, e, _⟩ := f
  let two := cfg.two
  let begin := prepare ++ (if cfg.shrink.isSome then [(18, false)] else [])
  let done := begin ++ first ++ phase two
  let (replies, drops, stores) : List (Nat × Bool) × List Nat × Stores := match e with
    | .check => ([], [], [])
    | .shrink => (prepare, [21], [])
    | .hold1 => (begin, [], [])
    | .disk1 => (begin ++ [(35, false)], [64], [])
    | .flush1 => (begin ++ first, [64], [])
    | .hold2 => (done, [64], rotated two)
    | .disk2 => (done ++ [(58, false)], [64, 109], rotated two)
    | .flush2 => (done ++ [(58, false), (64, false)], [64, 109], rotated two)
    | .resize => (done ++ second, [64, 109], rotated two)
  ⟨body_publish, PublishMir.publish, driver cfg.shrink two cfg.shrunk (some (site e)),
    path cfg.shrink two e, ⟨.result true, replies ++ [(site e, true)], drops, stores⟩⟩

-- Header models the two slots and two selection flags. A preceding
-- try_shrink may already have trimmed the allocator and layout.
def Unchanged (a : Fault) :=
  ∀ (M : Type) (h : Header M) (v : Version M),
    HeaderFrames.Checks h v body_publish (failure a).path ⟨h, [], true⟩

def Law :=
  (∀ cfg : Policy, (success cfg.shrink cfg.two cfg.shrunk).Proven) ∧
    ∀ f, (failure f).Proven ∧ Unchanged f

end MVCC.PublishRun
