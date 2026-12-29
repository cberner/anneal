-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReachRepair

namespace Update.Reach
open Spec TreeFlow TreeFlow.Repair TreeFlow.RemovePath TreeEdit PageLog

variable {c : Config} {d e : Directory} {s : Store} {v : View} {h : Nat}
    {pick : Separator} {j : Job} {r : Reply} {rs : List Request}

private theorem parentIn {w : Parent} {p ps} {root : Reply} (act : Apply pick w p d s e r
    root rs ps) : w.parent ∈ ps := by
  cases act with
  | simple localAct => cases localAct <;> exact .head _
  | inner => exact .tail _ (.head _)
  | near _ _ _ _ _ near =>
    cases near with
    | spare => exact .head _
    | merge => exact .tail _ (.head _)

private theorem saved (j : Job) : Saved j.reply := by
  unfold Job.reply
  cases j.a.choice <;> exact trivial

theorem pending (j : Job) : Writes j.pending := by
  unfold Job.pending
  split
  · exact ⟨oneLeaf, trivial⟩
  · exact trivial

private theorem initial (j : Job) : Writes j.immediate := by
  unfold Job.immediate
  split
  · exact trivial
  unfold Job.requests Cut.requests
  split
  · exact ⟨oneLeaf, trivial⟩
  cases j.a.choice with
  | rebuild => exact ⟨oneLeaf, noPage, trivial⟩
  | delete | merge => exact ⟨noPage, trivial⟩

-- An off-path branch still holds all its old child roots. The
-- pre-state image proves they belong to the same bounded tree.
theorem erased {t hs ids} (tree : Starts c d s h v) (size : Limits d v)
    (op : Erase pick j d s t hs r rs ids)
    (inside : ∀ p, p ∈ ids → p ∈ v.pages) :
    Erase pick j (restrict d) s t hs r rs ids ∧ Writes rs ∧ Saved r := by
  induction op with
  | start base =>
    have grant : j.a.Grant (restrict d) j.allow j.own j.buffer :=
      fun a b => (included d).storage (base.space a b)
    exact ⟨.start { base with whereAt := retainedLeaf base.whereAt, space := grant },
      initial j, saved j⟩
  | step w cfg openPage lower act ih =>
    have here := inside w.parent (List.mem_append.mpr (.inr (parentIn act)))
    obtain ⟨done, built, saved⟩ := ih fun p mem => inside p (List.mem_append.mpr (.inl mem))
    obtain ⟨top, tail, carried⟩ := repair ((included d).batch _) openPage.keys saved act
    refine ⟨.step w cfg ⟨retained openPage.whereAt openPage.keys, openPage.saved,
      openPage.child, openPage.keys, openPage.off, ?_⟩ done top,
      built.append tail, carried⟩
    intro i q other atSlot
    have path := below tree.image here openPage.whereAt (List.mem_of_getElem? atSlot)
    exact ⟨kept tree size path, (openPage.other i q other atSlot).2⟩

theorem installed {root} (sub : Includes d e) (saved : Saved r)
    (act : Install c d r root rs) : Install c e r root rs ∧ Writes rs := by
  cases act with
  | empty => exact ⟨.empty, trivial⟩
  | tree q => exact ⟨.tree q, trivial⟩
  | child x => exact ⟨.child x, trivial⟩
  | leaf j buf grant =>
    exact ⟨.leaf j buf (sub.storage grant), oneLeaf, trivial⟩
  | branch b g grant =>
    exact ⟨.branch b g (sub.storage grant), oneBranch saved, trivial⟩

end Update.Reach
