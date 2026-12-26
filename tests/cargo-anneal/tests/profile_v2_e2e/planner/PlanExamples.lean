-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanSamples
public import PlanVerified

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Anneal.Redb.KeyOrder

namespace Witness

open Trusted.Framework Anneal.MirWp.Queries

private theorem remove_first {a b : Entry} {kept : List Entry} {cut : Nat}
    (edit : Retained.Erases 0 [a,b] [0] kept cut) : kept = [b] := by
  cases edit with
  | keep _ rest =>
    have impossible : 1 ≤ 0 := (rest.bounds 0 (.head _)).1
    exact False.elim (Nat.not_le_of_lt (Nat.zero_lt_succ _) impossible)
  | erase _ rest =>
    cases rest with
    | keep _ last => cases last; rfl

abbrev survivor (fixed : Bool) : Entry :=
  if fixed then (eight 2,eight 4) else ([2],List.replicate 157 4)

abbrev query (fixed : Bool) := (site fixed).request (caller fixed)
abbrev answer (fixed : Bool) (i : Nat) :=
  TerminalOut.returned ⟨result 1 i,caller fixed⟩

def Answers (fixed : Bool) (size i : Nat) : Prop :=
  ∀ out, ReachesQueryResultTb (contracts size) (site fixed).prog (query fixed) (.done out) ↔
    out = answer fixed i

private theorem example_at (fixed : Bool) (size i : Nat) (positive : 0 < size)
    (hp : size < Retained.limit)
    (expected : decision {fmt fixed with pageSize := size, positive := positive}
      [survivor fixed] = i) :
    Answers fixed size i := by
  let layout := {fmt fixed with pageSize := size, positive := positive}
  let img := (pages fixed).image
  have pg : (site fixed).Pages (caller fixed) layout (bytes fixed) (rows fixed) [0] p (len fixed) :=
    ⟨⟨img.key,img.value,img.sliceField,img.count,img.widthFit,img.countFit,img.data,img.check,img.limit⟩,
      (pages fixed).decoded,(pages fixed).buffer,rfl⟩
  have small : (bytes fixed).length < Retained.limit := by cases fixed <;> decide +kernel
  let ⟨_,_,kept,cut,edit,run⟩ :=
    (site fixed).plan_leaf_delete_exact (valid fixed) (store fixed) pg rfl rfl hp
      (fit fixed) small (ordered fixed)
  have same : kept = [survivor fixed] := by
    cases fixed <;> exact remove_first edit
  rw [same] at run
  unfold terminal at run
  change decision layout [survivor fixed] = i at expected
  rw [expected] at run
  exact run

/-- The actual 4096-byte page query causes both concrete planners to
return Merge, with one row remaining and unchanged caller memory. -/
theorem merged (fixed : Bool) : Answers fixed 4096 1 := by
  apply example_at fixed 4096 1 (by decide) (by decide)
  cases fixed <;> decide +kernel

private theorem excludes_merge {fixed : Bool} {sz : Nat} (other : Answers fixed sz 2) :
    ¬ ReachesQueryResultTb (contracts sz) (site fixed).prog (query fixed)
      (.done (answer fixed 1)) := by
  intro wrong
  have bad := (other (answer fixed 1)).mp wrong
  cases bad

/-- A different allocator contract changes the real result for this
same variable-width page. At 170 bytes, equality with floor(512/3)
falls on the rebuild side of the strict comparison. -/
theorem wrong_page_size :
    Answers false 512 2 ∧ ¬ ReachesQueryResultTb (contracts 512) (site false).prog
      (query false) (.done (answer false 1)) := by
  have other := example_at false 512 2 (by decide) (by decide) (by decide +kernel)
  exact ⟨other,excludes_merge other⟩

end Witness
end Removals.Plan
