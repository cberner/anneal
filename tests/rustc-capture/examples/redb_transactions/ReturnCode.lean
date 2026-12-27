-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CommitCode
import FinishCode
import StartMir

namespace MVCC.ReturnCode
open Flow CommitCode CommitMir

-- Record calls as well as the result. A successful memory call might
-- be followed by a failed lookup, registration or system pass. Only
-- the secondary call in that pass reserves an extra id.
structure Report where
  memory : Option Durability
  post : Bool
  reserve : Bool
  failed : Bool

def invoked (log : List Event) (path : String) :=
  log.any fun e => match e with
    | .call _ target _ => target == path
    | _ => false

def inspect (log : List Event) : Option Report :=
  let mode := if invoked log PublishMir.publish.path then some Durability.immediate
    else if invoked log PublishMir.barrier.path then some .deferred else none
  (reply log).map fun failed =>
    ⟨mode, invoked log epilogue.path, invoked log StartMir.reserve.path, failed⟩

def before := Report.mk none false false true

inductive Repair where
  | off
  | blocked
  | enabled

def Repair.quick : Repair → Bool
  | .off => false
  | _ => true

def Repair.ds : Repair → List Nat
  | .off => [0]
  | .blocked => [1, 1]
  | .enabled => [1, 0, 0]

def Repair.events : Repair → List Event
  | .off => [.branch (member 1 13) 0]
  | .blocked => [.branch (member 1 13) 1, .branch (.result 59) 1]
  | .enabled =>
    [.branch (member 1 13) 1, .branch (.result 59) 0, tried 63 62, arm 63 0]

def policy (quick damaged : Bool) : Repair :=
  if quick then (if damaged then .blocked else .enabled) else .off

-- Each question-mark exit before the first memory call. The data
-- table and directory errors in the caller are checked by Dispatch.
inductive Early where
  | data | hold | oldest | sweep | allocated | system | delete | repair | checksum
  | pending | firstFlush | store | secondFlush | finalize

def Early.mode : Early → Durability
  | .pending | .firstFlush | .store | .secondFlush | .finalize => .deferred
  | _ => .immediate

def Early.path (r : Repair) : Early → List Nat
  | .data => [1, 1, 1]
  | .hold => [0, 1, 1]
  | .oldest => [0, 0, 1, 1]
  | .sweep => [0, 0, 0, 1, 1]
  | .allocated => [0, 0, 0, 0, 1, 0]
  | .system => [0, 0, 0, 0, 0, 1, 1, 0]
  | .delete => [0, 0, 0, 0, 0, 0, 1, 1, 0]
  | .repair => [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0]
  | .checksum => [0, 0, 0, 0, 0, 0, 0] ++ r.ds ++ [1, 1, 0]
  | .pending => [1, 1]
  | .firstFlush => [0, 1, 1, 1]
  | .store => [0, 0, 0, 1, 0, 1]
  | .secondFlush => [0, 0, 0, 0, 1, 0, 1]
  | .finalize => [0, 0, 0, 0, 0, 1, 0, 1]

def Early.possible (r : Repair) : Early → Bool
  | .repair => match r with | .enabled => true | _ => false
  | _ => true

def Early.log (e : Early) (r : Repair) :=
  trace (match e.mode with
    | .immediate => durableCommit
    | .deferred => volatileCommit) (e.path r)

-- Resolve the tested operand and both ends of each conversion.
def residual (log : List Event) (source branch ret : Nat) :=
  (log.any fun e => match e with
    | .call i "core::ops::Try::branch" [.result j] => i == branch && j == source
    | _ => false) &&
  (log.any fun e => match e with
    | .call i "core::ops::FromResidual::from_residual" [.field (.result j) 0] =>
      i == ret && j == branch
    | _ => false) &&
  match log.getLast? with
  | some (.returned (.result i)) => i == ret
  | _ => false

def Early.checked (log : List Event) : Early → Bool
  | .data => residual log 7 9 12
  | .hold => residual log 15 16 19
  | .oldest => residual log 24 25 28
  | .sweep => residual log 31 32 35
  | .allocated => residual log 137 37 40
  | .system => residual log 46 47 50
  | .delete => residual log 52 53 56
  | .repair => residual log 62 63 66
  | .checksum => residual log 69 70 73
  | .pending => residual log 3 4 8
  | .firstFlush => residual log 15 16 19
  | .store => residual log 34 35 38
  | .secondFlush => residual log 40 41 44
  | .finalize => residual log 43 46 49

def EarlyLaw :=
  ∀ (e : Early) r, e.possible r = true →
    (e.log r).bind inspect = some before ∧
    ((e.log r).map fun log => e.checked log) = some true

-- The loop bodies are checked separately. Follow their exhaustion
-- edges to classify each result. Preserve the actual comparison with
-- the promoted Enabled value and the caller's unmodified data root.
def toMemory (repair : Repair) :=
  [0, 0, 0, 0, 0, 0, 0] ++ repair.ds ++ [0]

def endPath (io : Bool) (post : Option Bool) :=
  if io then [1, 1, 0] else match post with
    | none => [0, 0, 0]
    | some false => [0, 0, 1, 0, 0]
    | some true => [0, 0, 1, 0, 1, 0, 0]

def direct (repair : Repair) (io : Bool) (post : Option Bool) :=
  trace durableCommit (toMemory repair ++ endPath io post)

def enter (repair : Repair) :=
  [arm 4 0, tried 16 15, arm 16 0, tried 25 24, arm 25 0, tried 32 31, arm 32 0,
   tried 37 137, arm 37 0, tried 47 46, arm 47 0, tried 53 52, arm 53 0] ++
  repair.events ++ [tried 70 69, arm 70 0, tried 77 76, .stopped 78]

def leave := [Event.branch (.tag (.input 150)) 0, arm 93 0]

def callPost := leave ++
  [.branch (.result 103) 1, .branch (.result 107) 0, tried 111 110]

def leavePost : Option Bool → List Event
  | none => leave ++ [.branch (.result 103) 0, returnedUnit]
  | some false => callPost ++ [arm 111 0, returnedUnit]
  | some true => callPost ++ [arm 111 1, errorExit 114 111,
    .branch (.lit 0) 0, .branch (.input 232) 0, .returned (.result 114)]

-- Check the arguments in CommitCode, the branch operands on each
-- side of the join here, and the effect on the uninterrupted path.
def fromCall (b : Body) (pc : Nat) (ds : List Nat) :=
  (resume b none (.next pc .input ds id)).map (List.filter (control []))

def DirectLaw :=
  (fromCall durableCommit 78 (endPath true none) = some
    [.branch (.tag (.input 150)) 1,
     .call 80 "core::ops::FromResidual::from_residual" [member 150 0],
     .branch (.input 231) 1, .branch (.input 232) 0, .returned (.result 80)]) ∧
  (∀ post, fromCall durableCommit 78 (endPath false post) = some (leavePost post)) ∧
  ∀ r,
    (slice durableCommit 0 78 (toMemory r)).map (List.filter (control [])) =
      some (enter r) ∧
    origins durableCommit 0 78 (toMemory r) [1, 2, 76, 147, 150, 231, 232] =
      some [.input 1, .input 2, payload 37, .result 142, .result 77, .lit 1, .lit 0] ∧
    (direct r true none).bind inspect = some ⟨some .immediate, false, false, true⟩ ∧
    ∀ post, (direct r false post).bind inspect =
      some ⟨some .immediate, post.isSome, false, post.getD false⟩

-- The barrier may fail before installation. The durable-id lookup
-- and the ancestor registration both run after installation.
inductive Late where
  | barrier
  | lookup
  | register
  | ok

def Late.failed : Late → Bool
  | .ok => false
  | _ => true

def volatilePath (stored : Bool) (result : Late) :=
  let data := Slots.bit stored
  match result with
    | .barrier => [1, 1]
    | .lookup => [0, data, 1, 0]
    | .register => [0, data, 0, 1, 0]
    | .ok => [0, data, 0, 0, 0]

def later (stored : Bool) (result : Late) :=
  trace volatileCommit ([0, 0, 0, 0, 0, 0] ++ volatilePath stored result)

def idCheck (stored : Bool) :=
  [Event.branch (.tag (.input 115)) 0, .branch (.input 4) (Slots.bit stored), tried 69 68]

def registerCheck (stored : Bool) := idCheck stored ++ [arm 69 0, tried 74 71]

def lateExit (stored : Bool) : Late → List Event
  | .barrier =>
    [.branch (.tag (.input 115)) 1,
     .call 59 "core::ops::FromResidual::from_residual" [member 115 0],
     .branch (.input 192) 1, .returned (.result 59)]
  | .lookup => idCheck stored ++
    [arm 69 1, errorExit 72 69, .branch (.lit 0) 0, .returned (.result 72)]
  | .register => registerCheck stored ++
    [arm 74 1, errorExit 77 74, .branch (.lit 0) 0, .returned (.result 77)]
  | .ok => registerCheck stored ++ [arm 74 0, arm 80 0, returnedUnit]

def LaterLaw :=
  (slice volatileCommit 0 57 [0, 0, 0, 0, 0, 0]).map (List.filter (control [])) =
    some [tried 4 3, arm 4 0, tried 16 15, arm 16 0, arm 27 0,
      tried 35 34, arm 35 0, tried 41 40, arm 41 0, tried 46 43,
      arm 46 0, tried 56 55, .stopped 57] ∧
  origins volatileCommit 0 57 [0, 0, 0, 0, 0, 0] [4, 115, 192] =
    some [.input 4, .result 56, .lit 1] ∧
  ∀ stored result,
    fromCall volatileCommit 57 (volatilePath stored result) = some (lateExit stored result) ∧
    (later stored result).bind inspect = some ⟨some .deferred, false, false, result.failed⟩

end MVCC.ReturnCode
