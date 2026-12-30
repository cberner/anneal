-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HeaderFramesClient
import TypedCallsProof
import WriterMemoryProof

namespace MVCC.HeaderFrames
open MirEvidencePublishMir TypedCalls WriterMemory

variable {M : Type} {h : Header M} {v : Version M} {t : Call} {out : Result M}

theorem observation {z : State M} {failed} (observed : observe z failed = some out) :
    failed = out.error ∧ z.guard = .idle ∧ z.exposed = out.header ∧
      z.releases = out.releases := by
  rw [observe] at observed
  split at observed
  · next idle =>
      cases Option.some.inj observed
      exact ⟨rfl, idle, rfl, rfl⟩
  · cases observed

theorem selected :
    applyLog h v t.events =
      MirView.fold (step v) (initialState h) (t.events.filter relevant) := by
  have stage : (MirView.trace body_stage []).map (fun log =>
      log.foldl (Publication.writePart v) (h.slots (!h.primary))) = some v := rfl
  rw [applyLog]
  cases raw : MirView.trace body_stage [] with
  | none => rw [raw] at stage; cases stage
  | some events =>
    rw [raw, Option.map_some] at stage
    dsimp only [Option.bind]
    rw [Option.some.inj stage]

theorem checks {b name p ds} (linked : MirView.Matches b name p)
    (run : execute h v b ds = some out) : Checks h v b ds out := by
  rw [execute, linked.events] at run
  cases path : Flow.trace p ds with
  | none => rw [path] at run; cases run
  | some log =>
    obtain ⟨first, ok, _, _⟩ := (TypedCalls.once linked).mp path
    refine ⟨⟨first, ok⟩, ?_⟩
    intro record used
    have eq := TypedCalls.same linked path used
    rw [path, ← eq, Option.bind_some] at run
    cases exit : Flow.reply record.events with
    | none => rw [exit] at run; cases run
    | some failed =>
      rw [exit, Option.bind_some] at run
      cases cache : applyLog h v record.events with
      | none => rw [cache] at run; cases run
      | some after =>
        rw [cache, Option.bind_some] at run
        have exposed := observation run
        rw [selected] at cache
        refine ⟨exit.trans (congrArg some exposed.1), ?_⟩
        intro mem op read frame a z before events
        have final := TypedCalls.effect (t := record) (fun _ => rfl) cache
          _ _ _ frame _ _ before events
        rw [final]
        exact exposed.2

theorem law : Law := by
  intro M h v
  obtain ⟨good, failed, rejected, primary⟩ := WriterMemory.law M h v
  have link := Links.law.allPublishMir
  refine ⟨?_, fun e two => checks link.link_publish (rejected e two),
    fun cfg quick => checks link.link_publish (primary cfg quick).2⟩
  intro io
  cases io with
  | false => exact checks link.link_barrier good
  | true => exact checks link.link_barrier failed

end MVCC.HeaderFrames
