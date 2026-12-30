-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimBatchClient
import TrimRecordProof
import TrimCutProof

namespace MVCC.TrimBatch
open FileSpace TrimRecord TrimCut BitmapOps TypedCalls

variable {a b c : Grid} {p : M1.Page} {r : MergePlan.Region}
  {region lo hi : Nat} {ts : List Call} {stacks : List (M1.Page × List Call)}

theorem determined (first : Checked r a p ts b) (second : Checked r a p ts c) :
    b = c := by
  induction first generalizing c with
  | mark _ _ frame =>
    cases second with
    | mark _ _ other => exact Option.some.inj (frame.1.symm.trans other.1)
    | split _ _ inner _ => cases inner
  | split _ _ inner frame ih =>
    cases second with
    | mark => cases inner
    | split _ _ below other =>
      rw [← ih below] at other
      exact Option.some.inj (frame.1.symm.trans other.1)

theorem inside (res : Reserve a p b) (space : RegionLimits.Contains r p.region a) :
    MergePlan.Fits r p ∧ RegionLimits.Contains r p.region b := by
  induction res with
  | @mark page bit =>
    refine ⟨space _ rfl bit, ?_⟩
    intro q same unset
    rcases BitmapPool.comparePage q page with eq | ne
    · subst q
      rw [BitmapOps.same] at unset
      cases unset
    rw [different _ _ _ _ ne] at unset
    exact space q same unset
  | @split _ page _ _ ih =>
    obtain ⟨large, rest⟩ := ih space
    refine ⟨smaller large space, ?_⟩
    intro q same unset
    rcases BitmapPool.comparePage q (Buddy.buddy page) with eq | ne
    · subst q
      have room : RegionLimits.Valid r a
          (Buddy.whole page.region (Buddy.parent page).index page.order) := ⟨large, space⟩
      have children := TakePlan.halve room
      rcases side page with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]; exact children.free _ rfl (BitmapOps.same _ _ false)
      · rw [h]; exact children.size
    rw [different _ _ _ _ ne] at unset
    exact rest q same unset

theorem write (walk : Remove region lo hi a b) (space : RegionLimits.Contains r region a) :
    ∃ stacks, Script r region lo hi a stacks b := by
  induction walk with
  | endAt => exact ⟨_, .endAt⟩
  | more eq first _ ih =>
    subst region
    obtain ⟨_, bound⟩ := available first
    have outcome := (TrimRecord.law.2 _ _ _ space).2 _ bound
    obtain ⟨_, _, done, unique⟩ := outcome
    obtain ⟨_, next⟩ := ih (inside first space).2
    rw [← unique _ first] at done
    exact ⟨_, .next rfl bound done next⟩

theorem read (script : Script r region lo hi a stacks b)
    (space : RegionLimits.Contains r region a) : Remove region lo hi a b := by
  induction script with
  | endAt => exact .endAt
  | next eq bound checked _ ih =>
    subst region
    obtain ⟨_, result, _, other⟩ := run bound space
    rw [determined other checked] at result
    exact .more rfl result (ih (inside result space).2)

theorem stable (first : Script r region lo hi a stacks b)
    {i j} (second : Script r region i j a stacks c) : b = c := by
  induction first generalizing c i j with
  | endAt => cases second; rfl
  | next _ _ done _ ih =>
    cases second with
    | next _ _ other rest =>
      rw [← determined done other] at rest
      exact ih rest

theorem law : Law := by
  refine ⟨fun _ _ _ _ _ _ space => ⟨fun w => write w space, fun ⟨_, s⟩ => read s space⟩,
    fun _ _ _ _ _ _ _ _ first second => stable first second, ?_⟩
  intro d s l ready force a xs k pos bits
  have checked := TrimCut.law d s l ready
  have space := checked.1.listed.inside
  exact ⟨⟨fun change => write change.walk space,
    fun ⟨_, script⟩ => ⟨read script space, bits⟩⟩,
    fun _ script => checked.2 force a xs pos ⟨read script space, bits⟩⟩

end MVCC.TrimBatch
