-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedCalls
import CommitCode
import MirEvidenceCommitMir

namespace MVCC.PostFrames
open TypedCalls MirEvidenceCommitMir

-- The callback captures a mutable reference to local 22. A return
-- from extract_freed_pages resumes block 16 with just that local
-- updated. Save the native prefix and all the other locals exactly.
structure Cut where
  log : MirView.Trail
  env : Flow.Env

structure Visit where
  page : Nat
  call : Call

structure Stack where
  before : Cut
  calls : List Visit
  resumed : Call

def storeFlag (value : Flow.Value) (v : Visit) :=
  match v.call.events with
  | .store (.field (.input 1) 0) flag :: _ => flag
  | _ => value

def Stack.flag (s : Stack) := s.calls.foldl storeFlag (s.before.env 22)

def Stack.events (s : Stack) :=
  (MirView.observe s.before.log [.stopped 16]).dropLast ++ s.resumed.events

def enter (bounded : Bool) :=
  MirView.run body_epilogue (some 16) (MirView.entry 0 [Slots.bit bounded])

def resume (env : Flow.Env) (flag : Flow.Value) (ds : List Nat) :=
  MirView.run body_epilogue none (.next 16 (Flow.put env 22 flag) ds .start)

-- The pages are the actual callback arguments, in their order of
-- release. Read the branch from the callback's store. The caller
-- supplies neither a freed_any bit nor a decision to publish again.
structure Bound (bounded : Bool) (pages ds : List Nat) (s : Stack) : Prop where
  cut : enter bounded = .stopped 16 s.before.log s.before.env
  order : s.calls.map Visit.page = pages
  callbacks : ∀ v, v ∈ s.calls → Uses body_afterRelease [0] v.call
  branch : s.flag = .lit (s.resumed.path[1]?.getD 2)
  path : s.resumed.path = 0 :: (s.resumed.path[1]?.getD 2) :: ds
  run : resume s.before.env s.flag s.resumed.path = s.resumed.exit

def Fired (v : Visit) :=
  v.call.events = [
    .store (Flow.member 1 0) (.lit 1), .branch (.lit 0) 0,
    .call 7 "tree_store::page_store::base::PageTracker::ignore" [],
    .call 8 "tree_store::page_store::page_manager::PageAllocator::free"
      [Flow.member 1 2, .input 2, .result 7], .drop (.result 7), .returned Flow.unit]

structure Seen (bounded : Bool) (pages ds : List Nat) (s : Stack) : Prop where
  start : s.before.env 22 = .lit 0
  calls : ∀ v, v ∈ s.calls → Fired v
  flag : s.flag = .lit (Slots.bit (!pages.isEmpty))
  path : s.resumed.path = 0 :: Slots.bit (!pages.isEmpty) :: ds
  log : CommitCode.afterSweep bounded pages none ds = some s.events

def Law :=
  ∀ bounded pages ds,
    (∀ s, Bound bounded pages ds s → Seen bounded pages ds s) ∧
    ∀ events, CommitCode.afterSweep bounded pages none ds = some events →
      ∃ s, Bound bounded pages ds s ∧ s.events = events

end MVCC.PostFrames
