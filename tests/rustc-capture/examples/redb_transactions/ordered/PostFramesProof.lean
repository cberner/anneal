-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostFramesClient
import TypedCallsProof
import CommitProof
import NativeWitness

namespace MVCC.PostFrames
open TypedCalls MirEvidenceCommitMir
open MirView (entry run State view)

variable {bounded : Bool} {pages ds : List Nat} {s : Stack} {v : Visit}

theorem start (bounded : Bool) :
    ∃ c : Cut, enter bounded = .stopped 16 c.log c.env ∧ c.env 22 = .lit 0 := by
  cases bounded <;> exact ⟨⟨_, _⟩, rfl, rfl⟩

theorem clear (bound : Bound bounded pages ds s) : s.before.env 22 = .lit 0 := by
  obtain ⟨_, beginAt, flag⟩ := start bounded
  rw [(State.stopped.inj (bound.cut.symm.trans beginAt)).2.2, flag]

theorem fired (used : Uses body_afterRelease [0] v.call) : Fired v :=
  same Links.law.allCommitMir.link_afterRelease CommitCode.extraCommit.1.2.1 used

theorem set (vs : List Visit) (used : ∀ v, v ∈ vs → Fired v) (init : Flow.Value) :
    vs.foldl storeFlag init = if vs.isEmpty then init else .lit 1 := by
  induction vs generalizing init with
  | nil => rfl
  | cons v vs ih =>
    have step : storeFlag init v = .lit 1 := by
      rw [storeFlag, show v.call.events = _ from used v (.head _)]
      rfl
    rw [List.foldl_cons, step, ih (fun _ m => used _ (.tail _ m))]
    cases vs <;> rfl

theorem flagged (bound : Bound bounded pages ds s) :
    s.flag = .lit (Slots.bit (!pages.isEmpty)) := by
  have seen : ∀ v, v ∈ s.calls → Fired v := fun _ h => fired (bound.callbacks _ h)
  rw [Stack.flag, set _ seen, clear bound, ← bound.order]
  cases s.calls <;> rfl

theorem branch (bound : Bound bounded pages ds s) :
    s.resumed.path = 0 :: Slots.bit (!pages.isEmpty) :: ds := by
  have eq := Flow.Value.lit.inj (bound.branch.symm.trans (flagged bound))
  exact bound.path.trans (congrArg (fun n => 0 :: n :: ds) eq)

def join (c : Cut) (events : List Flow.Event) :=
  (MirView.observe c.log [.stopped 16]).dropLast ++ events

def next (c : Cut) (pages ds : List Nat) : Flow.Step :=
  .next 16 (Flow.put c.env 22 (.lit (Slots.bit (!pages.isEmpty))))
    (0 :: Slots.bit (!pages.isEmpty) :: ds) id

theorem projected {c : Cut} (atCut : enter bounded = .stopped 16 c.log c.env)
    (zero : c.env 22 = .lit 0) (pages ds : List Nat) :
    CommitCode.afterSweep bounded pages none ds =
      (Flow.resume CommitMir.epilogue none (next c pages ds)).map (join c) := by
  have earlier := Links.law.allCommitMir.link_epilogue.all (some 16)
    (entry 0 [Slots.bit bounded])
  unfold enter at atCut
  rw [atCut] at earlier
  change Flow.Step.done (MirView.observe c.log [.stopped 16]) c.env =
    Flow.run CommitMir.epilogue (some 16) (.next 0 .input [Slots.bit bounded] id) at earlier
  rw [CommitCode.afterSweep, ← earlier]
  simp only [zero, CommitCode.extraCommit.2.1, Option.bind_some]
  rfl

theorem resumed (bound : Bound bounded pages ds s) :
    Flow.resume CommitMir.epilogue none (next s.before pages ds) = some s.resumed.events := by
  have played := bound.run
  rw [resume, flagged bound, branch bound] at played
  have seen := (Links.law.allCommitMir.link_epilogue.all none _).symm.trans
    (congrArg view played)
  unfold Flow.resume
  change Flow.run CommitMir.epilogue none (next s.before pages ds) =
    .done s.resumed.events s.resumed.state at seen
  rw [seen]

theorem seen (bound : Bound bounded pages ds s) : Seen bounded pages ds s := by
  refine ⟨clear bound, fun v mem => fired (bound.callbacks v mem),
    flagged bound, branch bound, ?_⟩
  rw [projected (c := s.before) bound.cut (clear bound), resumed bound]
  rfl

theorem returned (c : Cut) {events}
    (done : Flow.resume CommitMir.epilogue none (next c pages ds) = some events) :
    ∃ t : Call, t.path = 0 :: Slots.bit (!pages.isEmpty) :: ds ∧
      resume c.env (.lit (Slots.bit (!pages.isEmpty))) t.path = t.exit ∧
      t.events = events := by
  let input := 0 :: Slots.bit (!pages.isEmpty) :: ds
  let env := Flow.put c.env 22 (.lit (Slots.bit (!pages.isEmpty)))
  let first := State.next 16 env input .start
  have noStop : MirView.noCut (run body_epilogue none first) :=
    MirView.eight_noCut (MirView.eight_noCut
      (MirView.eight_noCut (MirView.advance_noCut body_epilogue))) _ True.intro
  have projected := Links.law.allCommitMir.link_epilogue.all none first
  have choices : Preserved input (run body_epilogue none first) :=
    allChunks body_epilogue 1 input first rfl
  change view (run body_epilogue none first) =
    Flow.run CommitMir.epilogue none (next c pages ds) at projected
  rw [Flow.resume, ← projected] at done
  cases eq : run body_epilogue none first with
  | returned log val =>
    rw [eq] at choices done
    let t : Call := ⟨log, val⟩
    have path : t.path = input := choices
    exact ⟨t, path, by rw [path]; exact eq, Option.some.inj done⟩
  | stopped pc log env =>
    rw [eq] at noStop
    exact False.elim noStop
  | _ => rw [eq] at done; cases done

theorem callbacks (pages : List Nat) :
    ∃ vs : List Visit, vs.map Visit.page = pages ∧
      ∀ v, v ∈ vs → Uses body_afterRelease [0] v.call := by
  obtain ⟨t, active⟩ := issue Links.law.allCommitMir.link_afterRelease
    CommitCode.extraCommit.1.2.1
  induction pages with
  | nil => exact ⟨[], rfl, fun _ h => by cases h⟩
  | cons p ps ih =>
    obtain ⟨vs, order, previous⟩ := ih
    refine ⟨⟨p, t⟩ :: vs, ?_, ?_⟩
    · rw [List.map_cons, order]
    · intro v h
      cases h with
      | head => exact active
      | tail _ mem => exact previous v mem

theorem available {events} (ok : CommitCode.afterSweep bounded pages none ds = some events) :
    ∃ s, Bound bounded pages ds s ∧ s.events = events := by
  obtain ⟨c, cut, zero⟩ := start bounded
  rw [projected (c := c) cut zero] at ok
  cases eq : Flow.resume CommitMir.epilogue none (next c pages ds) with
  | none => rw [eq] at ok; cases ok
  | some out =>
    rw [eq] at ok
    obtain ⟨t, path, ran, final⟩ := returned c eq
    obtain ⟨vs, order, used⟩ := callbacks pages
    let x : Stack := ⟨c, vs, t⟩
    have flag : x.flag = .lit (Slots.bit (!pages.isEmpty)) := by
      have valid : ∀ v, v ∈ vs → Fired v := fun _ h => fired (used _ h)
      change vs.foldl storeFlag (c.env 22) = _
      rw [set vs valid, zero, ← order]
      cases vs <;> rfl
    refine ⟨x, ⟨cut, order, used, ?_, ?_, ?_⟩, ?_⟩
    · rw [flag, show x.resumed.path = _ from path]
      rfl
    · rw [show x.resumed.path = _ from path]
      rfl
    · rw [flag]
      exact ran
    · exact (congrArg (join c) final).trans (Option.some.inj ok)

theorem law : Law := fun _ _ _ => ⟨fun _ => seen, fun _ => available⟩

end MVCC.PostFrames
