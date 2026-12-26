-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CastLeaf
import CastBranch
import SplitPaths

namespace CastPath
open Spec PageLog TreeFlow TreeFlow.Proposal
open Trusted.MirAst

-- Complete calls use the observed return of the verified constructor
-- and the actual writer executions. Other operations are checked by
-- Route.dispatch. None of these observations assumes offset bounds.
def Returned (lp bp : Program) (c : Config) : Op → Prop
  | .buildLeaf old xs => LeafRun lp c old xs
  | .buildBranch old ps ks sums => BranchRun bp c old ps ks sums
  | _ => True

def Started (c : Config) : Op → Prop
  | .buildLeaf old xs => CastStart.Leaf c old xs
  | .buildBranch old _ ks _ => CastStart.Branch c old ks
  | _ => True

def Written (c : Config) : Op → Prop
  | .buildLeaf _ xs => LeafWritten c xs
  | .buildBranch old ps ks sums => BranchCast.Complete c old ps ks sums
  | _ => True

def Stopped (c : Config) : Op → Prop
  | .buildLeaf old xs => LeafStop c old xs
  | .buildBranch old ps ks sums => BranchStop c old ps ks sums
  | _ => False

variable {lp bp : Program} {c : Config} {d : Directory} {s : Store}
  {p : Page} {rs ts : List Request} {op : Op}

theorem attempt (leafSpec : LeafNew.specs.property lp)
    (branchSpec : BranchNew.specs.property bp)
    (support : Supported c) (grant : Input c d p op) :
    Started c op ∧
    ((Ready c d p op ∧ Returned lp bp c op ∧ Written c op) ∨
     (¬Ready c d p op ∧ ¬Returned lp bp c op ∧ Stopped c op)) := by
  cases op with
  | buildLeaf _ _ => exact leaf leafSpec support grant
  | buildBranch _ _ _ _ => exact branch branchSpec support grant
  | _ => exact ⟨trivial, .inl ⟨grant, trivial, trivial⟩⟩

-- For every granted build this equivalence discharges the Pass premise
-- in Narrow.LeafSuccess and Narrow.BranchSuccess from the real calls.
theorem returns (leafSpec : LeafNew.specs.property lp)
    (branchSpec : BranchNew.specs.property bp)
    (support : Supported c) (grant : Input c d p op) :
    Returned lp bp c op ↔ Narrow.Pass (conversions c op) := by
  cases classifyWrite grant with
  | inl ok =>
    cases (attempt leafSpec branchSpec support grant).2 with
    | inl wrote => exact ⟨fun _ x h => ⟨.empty, _, _, _, _, ok.1 x h .empty⟩,
        fun _ => wrote.2.1⟩
    | inr bad => exact False.elim (bad.1 ok.2)
  | inr stop =>
    obtain ⟨before, x, after, eq, _, _, bad⟩ := stop.2
    have present : x ∈ conversions c op := by
      rw [eq]
      exact List.mem_append.mpr (.inr (.head _))
    cases (attempt leafSpec branchSpec support grant).2 with
    | inl wrote => exact False.elim (stop.1 wrote.1)
    | inr failed =>
      exact ⟨fun h => False.elim (failed.2.1 h),
        fun h => False.elim (bad (h x present))⟩

def Completed (lp bp : Program) (c : Config) (d : Directory) (s : Store)
    (rs : List Request) :=
  Proposal.Exact c rs ∧ Verified c d s rs ∧
    Checked (fun c s p op => Supplied c op ∧ Route.Evidence c s p op) c d s rs ∧
    ∀ r, r ∈ rs → Started c r.op ∧ Returned lp bp c r.op ∧ Written c r.op

-- If a conversion fails, check the preceding complete writes and the
-- first failing raw builder on the next buffer, including the bytes
-- already written in that buffer. No page rollback is inferred.
def Outcome (lp bp : Program) (c : Config) (d : Directory) (s : Store)
    (rs : List Request) :=
  Completed lp bp c d s rs ∨
    ∃ before r after, rs = before ++ r :: after ∧
      Completed lp bp c d s before ∧ Fails (conversions c r.op) ∧
      Started c r.op ∧ Stopped c r.op ∧ ¬Returned lp bp c r.op

private theorem separate (input : Offered c d (rs ++ ts)) :
    Offered c d rs ∧ Offered c (final d rs) ts := by
  induction rs generalizing d with
  | nil => exact ⟨trivial, input⟩
  | cons r rs ih =>
    have tail := ih (d := PageLog.advance d r) input.2
    exact ⟨⟨input.1, tail.1⟩, tail.2⟩

private theorem completed (leafSpec : LeafNew.specs.property lp)
    (branchSpec : BranchNew.specs.property bp) (support : Supported c)
    (base : Present c s d) (input : Offered c d rs) (clean : Proposal.Exact c rs)
    (run : Verified c d s rs) : Completed lp bp c d s rs := by
  refine ⟨clean, run, Route.dispatch _ _ _ _ support base run, ?_⟩
  have ready := run.1
  clear run clean base
  induction rs generalizing d with
  | nil => exact fun _ m => nomatch m
  | cons r rs ih =>
    intro x mem
    cases mem with
    | head =>
      have start := attempt leafSpec branchSpec support (op := r.op)
        (d := d) (p := r.target) input.1
      cases start.2 with
      | inl wrote => exact ⟨start.1, wrote.2⟩
      | inr bad => exact False.elim (bad.1 ready.1)
    | tail _ rest => exact ih (d := PageLog.advance d r) input.2 ready.2 _ rest

theorem outcomes (leafSpec : LeafNew.specs.property lp)
    (branchSpec : BranchNew.specs.property bp) (support : Supported c)
    (free : Disjoint d) (base : Present c s d) (input : Offered c d rs) :
    Outcome lp bp c d s rs := by
  cases Route.proposals c d s rs support free base input with
  | inl written =>
    exact .inl (completed leafSpec branchSpec support base input written.1 written.2)
  | inr rejected =>
    obtain ⟨prev, r, rest, rfl, clean, done, invalid, failure⟩ := rejected
    have grants := separate (rs := prev) (ts := r :: rest) input
    have call := attempt leafSpec branchSpec support (op := r.op)
      (d := final d prev) (p := r.target) grants.2.1
    cases call.2 with
    | inl wrote => exact False.elim (invalid wrote.1)
    | inr stop =>
      exact .inr ⟨prev, r, rest, rfl,
        completed leafSpec branchSpec support base grants.1 clean done,
        failure, call.1, stop.2.2, stop.2.1⟩

theorem success (leafSpec : LeafNew.specs.property lp)
    (branchSpec : BranchNew.specs.property bp) (support : Supported c)
    (free : Disjoint d) (base : Present c s d) (input : Offered c d rs)
    (ran : ∀ r, r ∈ rs → Returned lp bp c r.op) :
    Completed lp bp c d s rs := by
  cases outcomes leafSpec branchSpec support free base input with
  | inl done => exact done
  | inr failed =>
    obtain ⟨_, r, _, rfl, _, _, _, _, stopped⟩ := failed
    exact False.elim (stopped (ran r (List.mem_append.mpr (.inr (.head _)))))

end CastPath
