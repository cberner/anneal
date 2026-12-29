-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MergeEditTree

namespace MergeEdit
open Spec Dispatch TreeFlow TreeEdit PageLog Update TreeFlow.RemovePath
open TreeFlow.Repair
open TreeFlow.Rebuild (Grant)
open Hit (c row pick)
open SplitEdit (target branchBytes leafBytes sep pairs key old)

def blank : Bytes := List.replicate 64 0
def grant : Grant := ⟨target 5, blank⟩
def supply : Feed.Supply := ⟨fun _ => true, fun _ _ => grant⟩
noncomputable def job : Job :=
  ⟨⟨c, right.root, leafBytes 2 10, [0], grant.p⟩, right.rows, true, true, true, blank⟩
noncomputable def parent : Parent := ⟨⟨c, tree.root, branchBytes, children, [sep]⟩, 1⟩
noncomputable def path : Direct.Cuts.Path :=
  .branch parent (.merge job (leafBytes 0 8) left.rows (.one grant)
    [] (.child (grant.p, 999))) .leaf
def last : Grant := ⟨tree.root, []⟩

noncomputable def action :=
  Direct.Primitive.delete (supply.input c compareWords) pick dir SplitEdit.after.read
    c 1 tree.root key true

theorem siblings : Other parent dir [right.root] := by
  intro i q ne atIndex
  change children[i]? = some q at atIndex
  cases i with
  | zero =>
    change some left.root = some q at atIndex
    cases atIndex
    refine ⟨⟨_, rfl⟩, (fun h => by cases h), fun h => ?_⟩
    cases List.eq_of_mem_singleton h
  | succ i =>
    cases i with
    | zero => cases ne rfl
    | succ => cases atIndex

theorem cells : BuilderBudget.Pairs right.rows ∧ BuilderBudget.Pairs left.rows ∧
    ordered c pairs := by
  refine ⟨?_, ?_, ?_⟩
  · intro x m
    cases m with
    | head => decide
    | tail _ rest => cases List.eq_of_mem_singleton rest; decide
  · intro x m
    cases m with
    | head => decide
    | tail _ rest => cases List.eq_of_mem_singleton rest; decide
  · exact (Tree.tree_laws _ _ _ _ starts.2.1).2.1
      (fun _ _ _ h k => Nat.lt_trans h k)

theorem space : grant.Fits c (final dir job.immediate) old := by
  refine ⟨⟨?_, ⟨⟨by decide, by decide, by decide⟩, by decide, rfl,
    by decide, by decide⟩⟩, fun _ h => by cases (by decide : ¬64 < 52) h⟩
  intro p a hit
  change PageLog.put dir right.root none p = some a at hit
  unfold PageLog.put at hit
  split at hit
  · cases hit
  · rcases entries hit with rfl | rfl | rfl <;> unfold separate <;> decide

theorem submit (post : Job × Direct.Cuts.Path × Grant → Prop)
    (ok : post (job, path, last)) : action post := by
  refine ⟨⟨rfl, rfl⟩, ?_, ⟨?_, ?_, siblings⟩, Or.inr ⟨?_, cells,
    Or.inr ⟨?_, space, Or.inl ⟨rfl, rfl, ok⟩⟩⟩⟩
  · intro h
    cases h
  · intro k m
    cases List.eq_of_mem_singleton m
    decide
  · intro h
    cases List.eq_of_mem_singleton h
  · intro h
    have bad : 2 = 1 := h.1
    cases bad
  · intro h
    exact (show ¬(64 < 52 ∨ 65535 < 3) by decide) h.2

end MergeEdit
