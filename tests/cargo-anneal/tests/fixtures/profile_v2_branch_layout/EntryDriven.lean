-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySuccessSpec
import EntryReplayWrite

namespace Direct
open Spec Dispatch TreeEdit TreeFlow PageLog TreeFlow.Grow TreeFlow.RemovePath
open TreeFlow.Rebuild (Grant)

variable {d : Directory} {s : Store} {pick : Separator} {j : Job}

theorem push {w : Reads.Path} (ok : w.Allowed pick d s) : Pushed d w w.up := by
  induction w with
  | leaf t e => exact .leaf t e
  | branch l e lower ih =>
    obtain ⟨_, _, next, _, _, _, input⟩ := ok
    exact .step l e (ih next) input

theorem Pushed.unique {w u} (step : Pushed d w u) : u = w.up := by
  induction step with
  | leaf => rfl
  | step l e child input ih => rw [ih]; rfl

theorem pull {w : Cuts.Path} (ok : w.Allowed pick j d s) :
    Pulled pick j d s w (w.up j) := by
  induction w with
  | leaf => exact .leaf
  | branch p e lower ih =>
    obtain ⟨_, _, next, input⟩ := ok
    exact .step p e (ih next) input

theorem Pulled.unique {w u} (step : Pulled pick j d s w u) : u = w.up j := by
  induction step with
  | leaf => rfl
  | step p e child input ih => rw [ih]; rfl

variable {byte : Bool} {b : Instance} {c : Config} {g : Grant} {n sum : Nat}
variable {key : Bytes}

theorem insertRun {w : Reads.Path} (ok : w.Allowed pick d s)
    (path : Path.Routed c.keyWidth.isNone d s w.up.a true w.up.r w.up.rs w.up.ids)
    (ran : Rise.Written c.keyWidth.isNone d s w.up.a true w.up.r w.up.rs w.up.ids)
    (top : Raised byte b { w.up.a with n := n } w.up.r (w.up.install g).1) :
    InsertRun byte b c d s w g n := by
  obtain ⟨⟨o, done, answers⟩, all⟩ := top
  refine ⟨⟨w.up, o, push ok, path, ran, done, answers⟩, ?_⟩
  intro v obs run
  obtain ⟨steps, _, _, executed, accepted⟩ := run
  have same := steps.unique
  subst v
  exact ⟨rfl, all obs executed accepted⟩

theorem missRun {t : Driver.Search} {allow : Bool} {old : Data}
    (searched : Path.Searched c key allow false t (subtree t.p))
    (top : Observed byte c b (Driver.initial c key allow old) none
      [Driver.loaded c t.p t.image,
        Driver.descend c t.p t.image key allow false (subtree t.p)]
      [] (success absent) old) :
    MissRun byte b c t key allow old := by
  obtain ⟨⟨o, done, answers⟩, all⟩ := top
  refine ⟨⟨_, o, searched, done, answers⟩, ?_⟩
  intro r obs run
  obtain ⟨steps, executed, accepted⟩ := run
  have same : r = subtree t.p := steps.2.2.symm.trans searched.2.2
  subst r
  exact ⟨rfl, all obs executed accepted⟩

theorem deleteRun {w : Cuts.Path} (ok : w.Allowed pick j d s) :
    let u := w.up j
    let cell := endRoot (n - 1) (Cuts.install g u.r).1
    let old := present (header u.t.p sum n)
    Path.Searched c key j.allow true u.t u.r.arg →
    Repair.Ascend c.keyWidth.isNone j d s u.t u.hs u.r u.rs u.ids →
    Replay.Stored c.keyWidth.isNone c (n - 1) u.r g.p old cell →
    Observed byte c b (Driver.initial c key j.allow old)
      (some cell) (hits c j key n u) [] (success (Driver.found true)) cell →
    DeleteRun byte b c pick d s j w g key n sum := by
  intro u cell old path ran stored top
  obtain ⟨⟨o, done, answers⟩, all⟩ := top
  refine ⟨⟨(u, cell), o, pull ok, path, ran, stored, done, answers⟩, ?_⟩
  intro pair obs run
  obtain ⟨v, effect⟩ := pair
  change Deletion _ _ _ _ _ _ _ _ _ _ _ _ v effect obs at run
  obtain ⟨steps, _, _, write, executed, accepted⟩ := run
  have same := steps.unique
  subst v
  have agree : effect = cell := Replay.Ended.unique stored write
  subst effect
  exact ⟨rfl, all obs executed accepted⟩

end Direct
