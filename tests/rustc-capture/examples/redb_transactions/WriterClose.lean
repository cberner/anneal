-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterAbort

namespace MVCC.WriterClose

open Flow Writers WriterAbort Outcome ReturnCode
open MirEvidenceSaveMir MirEvidenceFinishMir MirEvidenceCommitMir

-- An error after a durable publication can come *after* savepoint
-- adoption. By contrast, deferred registration can fail with the new
-- header visible but before the caller adopts the savepoints.
def adopted (quick restore failed : Bool) (req : Request) :=
  let calls := match req with
    | .write _ sweep =>
      let post := match sweep with | .off => none | _ => some failed
      MirView.resume body_durableCommit none (MirView.entry 78 (endPath false post))
    | .disk _ =>
      MirView.resume body_durableCommit none (MirView.entry 78 (endPath true none))
    | .barrier _ _ => CommitCode.caller .deferred quick restore false false failed
    | _ => some []
  calls.map fun log => invoked log body_applyCommit.func.path

-- Only the on-commit clear makes the created set survive the
-- unconditional on-abort call at the end of the destructor. Deleting
-- old persistent entries is independent of clearing this set.
def keep (created : Created) (adopt : Bool) :=
  if adopt then
    match (MirView.trace body_onCommit [0]).map List.reverse with
    | some (.returned _ :: .call 11 "alloc::collections::BTreeSet::<T, A>::clear"
        [.field (.input 1) 0] :: _) => some ([] : Created)
    | _ => none
  else some created

def dropCreated (left : Created) :=
  match MirView.trace body_checkedCommit [0, 1], completed with
  | some (.store (.field (.input 1) 7) (.lit 1) :: rest), some [.saves] =>
    match rest.reverse with
    | .returned (.result 18) :: .drop (.input 1) ::
        .call 18 _ [.input 1, .input 2] :: _ => retire left
    | _ => none
  | _, _ => none

structure Closed where
  error : Bool
  invalid : Bool
  retired : Created

def cleanup (quick restore failed : Bool) (created : Created) (req : Request) :=
  (latch failed).bind fun reply =>
    (adopted quick restore reply.1 req).bind fun adopt =>
      (keep created adopt).bind fun left =>
        (dropCreated left).map fun retired => Closed.mk reply.1 reply.2 retired

def released (created : Created) : End → Created
  | .installed .immediate _ | .installed .deferred false | .epilogue _ _ => []
  | _ => created

def Law :=
  ∀ quick restore created (req : Request),
    let error := invalidate req.expected
    cleanup quick restore error created req =
      some ⟨error, error, released created req.expected⟩

end MVCC.WriterClose
