-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlowVerify
import CallSpec
import ProbeBranch

namespace Point
open Spec Dispatch

variable {c : Config} {cmp : Compare} {s : Store} {fault : Fault}

private theorem single : Functional (services c cmp s fault) := by
  intro i xs x y a b
  exact Option.some.inj (a.symm.trans b)

theorem exactExecution {fixed tree q v}
    (run : Execution fixed c cmp s fault tree q v) :
    ∀ out, Execution fixed c cmp s fault tree q out ↔ out = v := by
  have det : Functional (services c cmp s fault) := single
  have search : Functional (withinLeaf fixed (services c cmp s fault)) :=
    det.bindBody det _ _ _
  have make : Functional (withinMap fixed (services c cmp s fault)) :=
    det.bindBody det _ _ _
  have read : Functional (withinHelper fixed (services c cmp s fault)) :=
    search.bindBody (det.bindBody (make.bindBody det _ _ _) _ _ _) _ _ _
  have get : Functional (withinGet fixed (services c cmp s fault)) :=
    read.bindBody (det.bindBody det _ _ _) _ _ _
  intro out
  exact ⟨fun h => Full.unique get h run, fun eq => eq.symm ▸ run⟩

private theorem used {branch : Bool} {a bs off ks q lo hi probes i hit rest}
    (fixed : Bool)
    (path : Checked bs off ks cmp q lo hi probes i hit)
    (read : ∀ j k, Fields.Slice bs (off j) (off (j + 1)) k →
      services c cmp s fault (if branch then 43 else 40) [a, .word j]
        (if branch then present (.bytes k) else .bytes k))
    (last : Allowed (services c cmp s fault) rest) :
    Allowed (services c cmp s fault) (calls fixed branch a q probes ++ rest) := by
  have compare : ∀ k o, cmp q k = o →
      services c cmp s fault (if fixed then 38 else 34)
        [.bytes q, .bytes k] (comparison o) := by
    intro k o eq
    subst o
    cases fixed <;> rfl
  induction path with
  | miss => exact last
  | hit step eq => exact .cons (read _ _ step.bytes) (.cons (compare _ _ eq) last)
  | left step lt _ ih => exact .cons (read _ _ step.bytes) (.cons (compare _ _ lt) ih)
  | right step gt _ ih => exact .cons (read _ _ step.bytes) (.cons (compare _ _ gt) ih)

theorem ranFind {fixed bs xs q i hit}
    (fields : Fields.LeafFields c bs xs)
    (leaf : Leaf fixed c cmp bs xs q i hit) :
    withinHelper fixed (services c cmp s fault) (if fixed then 35 else 23)
      [leafArgs c bs xs.length, .bytes q] (index i hit) := by
  let raw := services c cmp s fault
  let a := leafArgs c bs xs.length
  let ⟨probes, path, _⟩ := leaf.2.2.1
  have small : (xs.map Prod.fst).length < 65536 := by
    rw [List.length_map]
    exact fields.header.count.fits
  have allowed : Allowed raw (calls fixed false a q probes) := by
    rw [← List.append_nil (calls fixed false a q probes)]
    refine used fixed path ?_ .nil
    intro j k slice
    rw [← slice.bytes]
    rfl
  have pos : Full raw (positionBody fixed) probeMask [a, .bytes q] (pair i hit) :=
    ⟨_, positionRun fixed _ small path, .cons rfl allowed⟩
  have answer : Full (withinLeaf fixed raw) (findBody fixed) straight
      [a, .bytes q] (index i hit) := by
    refine ⟨_, findRun fixed _ q i hit, .cons ?_ .nil⟩
    cases fixed <;> exact pos
  cases fixed <;> exact answer

theorem ranBranch {fixed p bs ks q i hit childPage usedBytes ps}
    (fields : Fields.BranchFields c bs usedBytes ps ks)
    (choose : Branch fixed c cmp p bs ks q i hit childPage) :
    withinHelper fixed (services c cmp s fault) (if fixed then 37 else 33)
      [branchArgs c p bs ks.length, .bytes q] (child i childPage) := by
  let raw := services c cmp s fault
  let a := branchArgs c p bs ks.length
  let ⟨_, path, _⟩ := choose.2.2.2.2
  have answer : Full raw (branchBody fixed) probeMask
      [a, .bytes q] (child i childPage) := by
    refine ⟨_, branchRun fixed _ childPage fields.header.count.fits path,
      .cons rfl (used fixed path ?_ (.cons ?_ .nil))⟩
    · intro j k slice
      rw [← slice.bytes]
      rfl
    · rw [← choose.2.2.1.read]
      rfl
  cases fixed <;> exact answer

end Point
