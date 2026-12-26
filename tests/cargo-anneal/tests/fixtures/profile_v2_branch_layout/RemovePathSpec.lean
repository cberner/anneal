-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemovePathRootSpec

namespace TreeFlow.RemovePath
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget Repair
open Rebuild (Grant)
open Cascade (Held Protect)

def Calls (j : Job) (t : Driver.Search) (hs : List Driver.Hop) (n sum : Nat)
    (r : Reply) :=
  Driver.indexed hs ∧
    (j.single = false → Driver.Bulk j.a hs t.p sum n j.allow j.own) ∧
    (j.single = true → j.n = 1 ∧
      (∀ key, t.Calls j.a.c key j.allow true ∧
        Driver.Root j.a.c t.p t.image key sum n j.allow true r.arg ∧
        (j.allow = true → Driver.Delete j.a.c key (Driver.found true))) ∧
      (j.allow = true → ∀ i, j.a.ids = [i] →
        Driver.Pop ⟨j.a.c, j.a.p, j.a.page, i, j.a.q⟩ hs t.p sum n j.own))

def Law : Prop :=
  ∀ (j : Job) d s t hs r rs ids n sum root ts, Inputs j.a.c d s →
    Count d t.p n → j.xs.length ≤ n → hs.length < 2 ^ 64 →
    Plan j d s t hs r rs ids → Install j.a.c (final d rs) r root ts →
    let before := rs ++ ts
    let writes := before ++ j.pending
    Checked j d s t hs r rs ids ∧ Calls j t hs n sum r ∧ j.n ≤ n ∧
      Verified j.a.c d s before ∧
      (j.delayed = true → Untouched before j.a.p) ∧
      Verified j.a.c d s writes ∧ Protect d writes ids ∧
      AtRoot (final d writes) (n - j.n) root ∧
      ∃ es, Finish.Write j.a.c r.arg (n - j.n) es (endRoot (n - j.n) root)

end TreeFlow.RemovePath
