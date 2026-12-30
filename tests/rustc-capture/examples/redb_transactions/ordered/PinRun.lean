-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterPins
import TagRun
import LockRun

namespace MVCC.PinRun
open TagRun ReturnCode MirEvidencePublishMir

-- Either the header lock or the add can fail. The local mutex
-- succeeds. A successful map insertion must return None.
-- Pass the old entry's tag to is_none and let the assertion run.
def driver (more duplicate : Bool) (p : Pin) : Inputs :=
  let header := match p with | .lock => true | _ => false
  let add := match p with | .add => true | _ => false
  ⟨put blank 5 (.scalar (digit more)), fun
    | 0 => .result header
    | 30 => .result false
    | 9 => .result add
    | 15 => .variant (digit duplicate)
    | _ => .plain⟩

def replies : Pin → List (Nat × Bool)
  | .lock => [(0, true)]
  | .add => [(0, false), (30, false), (9, true)]
  | .done => [(0, false), (30, false), (9, false)]

def register (more : Bool) (p : Pin) : Case :=
  let drops := match p with | .lock => [] | _ => [15, 6]
  ⟨body_register, PublishMir.register, driver more false p, WriterPins.choices more p,
    ⟨.result p.failed, replies p, drops, []⟩⟩

def Fits (n k : Nat) : Pin → Prop
  | .lock => True
  | .add => n = 0 ∧ n + k < 18446744073709551615
  | .done => n + k < 18446744073709551615

-- An unsuccessful add requires an actual failed first lock. A
-- duplicate reference still increments the count but cannot take
-- that exit. Include the checked addition on both returning paths.
def Added (n k : Nat) (j : LockRun.Job) :=
  ∃ call, LockRun.Returns j n k call ∧
    ReaderFrames.Completed call ReaderCounts.changeCount (n + k) (n + k + j.after)

def Inner (n k : Nat) : Pin → Prop
  | .lock => True
  | .add => Added n k .compensate
  | .done => Added n k .acquire

def Returned (more : Bool) (n k : Nat) (p : Pin) (t : TypedCalls.Call) :=
  (register more p).Seen t ∧ Inner n k p

def Law :=
  (∀ more p, (register more p).Proven) ∧
  (∀ more, check body_register (driver more true .done) 112 = none) ∧
  ∀ more n k p t, Returned more n k p t ↔
    TypedCalls.Uses body_register (WriterPins.choices more p) t ∧ Fits n k p

end MVCC.PinRun
