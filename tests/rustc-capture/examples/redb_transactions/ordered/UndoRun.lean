-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UndoCalls
import TagRun

namespace MVCC.UndoRun
open MirEvidenceFinishMir TagRun TypedCalls

-- The second flag distinguishes a concurrent close from an I/O
-- failure. The database is still open in this profile.
def checkLatch (io : Bool) : Case :=
  ⟨body_checkLatch, FinishMir.checkLatch, ⟨blank, fun
    | 0 => .scalar (digit io)
    | 2 => .scalar 0
    | _ => .plain⟩, UndoCalls.latch io, ⟨.result io, [], [], []⟩⟩

def resize (current original : Nat) (failed : Bool) :=
  if original < current then some failed else none

-- Read the current layout under the lock and compare both lengths
-- in the rollback body. A resize uses the saved layout length again.
def growth (current original : Nat) (failed : Bool) : Case :=
  let r := resize current original failed
  let log := match r with
    | none => [(0, false)]
    | some err => [(0, false), (9, err)]
  ⟨body_rollGrowth, FinishMir.rollGrowth, ⟨blank, fun
    | 0 => .result false
    | 4 => .scalar current
    | 5 | 8 => .scalar original
    | 9 => .result failed
    | _ => .plain⟩, UndoCalls.adjust r,
    ⟨.result (r.getD false), log, [3], []⟩⟩

def work (io failed : Bool) : Case :=
  let log := [(0, false), (5, false), (12, io)]
  ⟨body_rollback, FinishMir.rollback, ⟨blank, fun
    | 0 | 5 => .result false
    | 12 => .result io
    | 22 => .result failed
    | _ => .plain⟩, UndoCalls.rollback io (some failed),
    ⟨.result (io || failed), if io then log else log ++ [(22, failed)],
      if io then [6, 13] else [6, 13, 33], []⟩⟩

def repair (old failed : Bool) : Case :=
  ⟨body_repair, FinishMir.repair, ⟨blank, fun
    | 1 => .scalar (digit old)
    | 4 => .result failed
    | _ => .plain⟩, UndoCalls.flag old failed none,
    ⟨.result failed, [(4, failed)], [], []⟩⟩

def Released (ps : List Nat) (r : Option Bool) : Bool → Option UndoCalls.Drain → Prop
  | true, none => True
  | false, some d =>
    RollFrames.Bound ps d.pages ∧
    ∀ current original failed,
      (growth current original failed).Seen d.growth ↔ resize current original failed = r
  | _, _ => False

structure Completed (old io : Bool) (r : Option Bool) (ps : List Nat)
    (s : UndoCalls.Stack) : Prop where
  read : (checkLatch io).Seen s.check
  checked : (work io (r.getD false)).Seen s.work
  marked : (repair old (io || r.getD false)).Seen s.repair
  released : Released ps r io s.drain

def Law :=
  (∀ io, (checkLatch io).Proven) ∧
  (∀ current original failed, (growth current original failed).Proven) ∧
  (∀ io failed, (work io failed).Proven) ∧
  (∀ old failed, (repair old failed).Proven) ∧
  ∀ old io r ps s, UndoCalls.Bound old io r ps s ↔ Completed old io r ps s

end MVCC.UndoRun
