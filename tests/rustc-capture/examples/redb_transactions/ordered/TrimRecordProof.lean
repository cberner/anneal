-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimRecordClient
import CallRecords
import ReaderFramesProof
import TakePlanProof

namespace MVCC.TrimRecord
open BitmapOps FileSpace TypedCalls MirEvidenceTrimMir
open Buddy (parent buddy)

theorem sites : Sites := ⟨rfl, rfl, rfl, rfl, rfl⟩

variable {a b : Grid} {p : M1.Page} {r : MergePlan.Region} {ts : List Call}

theorem unique (first : Reserve a p b) {c} (second : Reserve a p c) : c = b := by
  induction first generalizing c with
  | mark bit =>
    cases second with
    | mark => rfl
    | split other _ => cases bit.symm.trans other
  | split bit higher ih =>
    cases second with
    | mark other => cases bit.symm.trans other
    | split _ rest => rw [ih rest]

theorem available (ok : Reserve a p b) : ∃ ts, Bound a p ts := by
  induction ok with
  | mark bit =>
    obtain ⟨_, worker⟩ := (records Links.law.allTrimMir.link_recordExtent
      (ds := [0, 0, 0]) rfl).1
    exact ⟨_, .mark bit worker⟩
  | @split _ page bit _ ih =>
    obtain ⟨_, inner⟩ := ih
    have live : (Flow.trace TrimMir.recordExtent (path (isLeft page))).isSome = true := by
      cases isLeft page <;> rfl
    obtain ⟨_, worker⟩ := (records Links.law.allTrimMir.link_recordExtent live).1
    exact ⟨_, .split bit worker inner⟩

theorem checkedEvents {ds t} (worker : Uses body_recordExtent ds t)
    (live : (Flow.trace TrimMir.recordExtent ds).isSome = true) :
    t.events = (Flow.trace TrimMir.recordExtent ds).getD [] := by
  have seen := (records Links.law.allTrimMir.link_recordExtent live).2 t worker
  rw [Links.law.allTrimMir.link_recordExtent.events] at seen
  rw [seen]
  rfl

theorem side (p : M1.Page) :
    (isLeft p = true ∧ buddy p = Buddy.right p.region (parent p).index p.order) ∨
    (isLeft p = false ∧ buddy p = Buddy.left p.region (parent p).index p.order) := by
  rcases Buddy.pair p with ⟨place, sibling⟩ | ⟨place, sibling⟩
  · exact .inl ⟨beq_iff_eq.mpr (congrArg M1.Page.index place).symm, sibling⟩
  · have ne : (parent p).index * 2 ≠ p.index := fun h =>
      Nat.succ_ne_self _ ((congrArg M1.Page.index place).symm.trans h.symm)
    exact .inr ⟨beq_eq_false_iff_ne.mpr ne, sibling⟩

theorem smaller (fits : MergePlan.Fits r (parent p))
    (layout : RegionLimits.Contains r p.region a) : MergePlan.Fits r p := by
  have room : RegionLimits.Valid r a (Buddy.whole p.region (parent p).index p.order) :=
    ⟨fits, layout⟩
  have children := TakePlan.halve room
  rcases Buddy.pair p with ⟨place, _⟩ | ⟨place, _⟩
  · rw [place]; exact children.size
  · rw [place]; exact children.free _ rfl (BitmapOps.same _ _ false)

theorem run (bound : Bound a p ts) (layout : RegionLimits.Contains r p.region a) :
    ∃ b, Reserve a p b ∧ MergePlan.Fits r p ∧ Checked r a p ts b := by
  induction bound with
  | mark bit worker =>
    have fit := layout _ rfl bit
    refine ⟨_, .mark bit, fit, .mark fit ?_ (ReaderFrames.completed ?_)⟩
    · rw [checkedEvents worker rfl]; rfl
    · rw [checkedEvents worker rfl]; rfl
  | @split page _ _ bit worker _ ih =>
    obtain ⟨_, reserved, fits, inner⟩ := ih layout
    have fit := smaller fits layout
    refine ⟨_, .split bit reserved, fit, .split fit ?_ inner (ReaderFrames.completed ?_)⟩
    · cases h : isLeft page <;> rw [h] at worker <;> rw [checkedEvents worker rfl] <;> rfl
    · rcases side page with ⟨h, sibling⟩ | ⟨h, sibling⟩ <;>
        rw [h] at worker <;> rw [checkedEvents worker rfl, sibling] <;> rfl

theorem law : Law := by
  refine ⟨sites, fun _ _ _ layout => ⟨fun _ => available, ?_⟩⟩
  intro ts bound
  obtain ⟨_, result, _, frames⟩ := run bound layout
  exact ⟨_, result, frames, fun _ => unique result⟩

end MVCC.TrimRecord
