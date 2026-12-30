-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AssemblyLink
import DispositionProofs
import BuilderGateBranch
import LeafNewSpec
import BranchNewSpec
import RoutePaths
import RouteCodeProofs
import FillInput
import ProposalProofs
import EditPatch
import InsertRouteProofs
import SpaceRouteInsert

namespace Route
open Spec PageLog TreeFlow

-- Link the paths to the page and split proofs. Each of the proofs
-- applies to the same configured widths and the same page predicates.
theorem mutations :
    PlanDelete.Law ∧ Cut.Law ∧ Redirect.Law ∧ InPlace.Law ∧ Finish.Law ∧
    Grow.Law ∧ LeafCall.Law ∧ Rebuild.PackLaw ∧ Rebuild.Law ∧
    Lift.Law ∧ Repair.Law ∧ Driver.Law ∧ Driver.CursorLaw ∧
    Packing.GreedyLaw ∧ Packing.ReplacementLaw ∧ Level.Law ∧
    Repack.Law ∧ SpliceRun.Law ∧
    Window.Law ∧
    Cascade.Law ∧
    RemovePath.Law ∧
    Prune.Law :=
  paths PageLog.law deleteLaw leafPlan BuilderSplit.leaf
    branchPlan BuilderSplit.branch SpliceLeaves.law SpliceBranches.law branchSplice

-- Classify proposed builds before assuming the conversions succeed.
theorem proposals : Proposal.Law := Proposal.law PageLog.law

-- The caller supplies the public pair limit before probing an edit.
-- Check the actual branch decision on hits and misses, including the
-- negative space test that leads to the rebuild path.
section
open Grow LeafCall Dispatch

theorem permission {a : Source} {d : Directory} {s : Store} {xs : List Entry}
    (base : Base a d s xs) (x : Slot) (pos : x.i ≤ xs.length)
    (hit : x.found = true → x.i < xs.length) :
    SpaceRoute.Cache a.p a.page ∧
    ∃ es, SpaceRoute.Check (if x.found then SpaceMir.body_1 else SpaceMir.body_0)
      (x.Permission a) 0
      (init ([SpaceRoute.host a.p a.page, .word x.i, width a.c.keyWidth,
        width a.c.valueWidth] ++
        if x.found then [.bytes a.v] else [.bytes a.k, .bytes a.v])) es := by
  have limit := base.input.2.2.2
  cases h : x.found with
  | false =>
    let ⟨cache, test⟩ := SpaceRoute.insert _ _ _ _ _ x.i a.k a.v base.valid
      base.saved pos base.extent.2 limit
    unfold Slot.Permission
    rw [h]
    exact ⟨cache, _, test⟩
  | true =>
    have small : a.v.length < 2 ^ 63 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) limit) (by decide)
    let ⟨cache, test, _⟩ := SpaceRoute.replace _ _ _ _ _ x.i a.v base.valid
      base.saved (hit h) base.extent.2 small
    unfold Slot.Permission
    rw [h]
    exact ⟨cache, _, test⟩

end

section
open Trusted.MirAst Trusted.MirSemantics PageInput BuilderBudget

-- Each constructor has its own program and receipt. Instantiate the
-- corresponding specification at the buffer the caller obtained. The
-- returned builder must refer to the initialized bytes used by Calls.
def LeafStart (c : Config) (old : Bytes) (xs : List Entry) :=
  ∀ prog, LeafNew.specs.property prog →
    let l := layout c xs
    let v := view old
    let k := width c.keyWidth
    let w := width c.valueWidth
    let n := word xs.length
    let budget := word (xs.map Prod.fst).flatten.length
    let q : Query := ⟨[v, n, k, w, budget], PageInput.supplied .mut old⟩
    let start := l.new old
    let mem := PageInput.supplied .mut start.page
    ∃ b, Trusted.MirSemantics.getElem? prog.bodies 0 = some b ∧
      ValidEntryArgsV2 b q ∧
      Exact prog 0 q (.returned ⟨LeafNew.initial v k w n budget, mem⟩) ∧
      Spec.Reads mem v start.page ∧ LeafBuild.Prefix l old [] start

def BranchStart (c : Config) (old : Bytes) (ks : List Bytes) :=
  ∀ prog, BranchNew.specs.property prog →
    let v := view old
    let k := width c.keyWidth
    let n := word ks.length
    let q : Query := ⟨[v, n, k], PageInput.supplied .mut old⟩
    let page := BranchBuild.newPage false c.keyWidth ks.length old
    let mem := PageInput.supplied .mut page
    ∃ b, Trusted.MirSemantics.getElem? prog.bodies 0 = some b ∧
      ValidEntryArgsV2 b q ∧
      Exact prog 0 q (.returned ⟨BranchNew.initial v k n, mem⟩) ∧
      Spec.Reads mem v page ∧
      BranchBuild.holds page 0 (BranchBuild.header old ks.length)

end

-- At each write, check the builder inputs and size tests or the
-- in-place controller on those bytes. A same-length patch uses the
-- source bytes with a new writable page number.
def Control (c : Config) (s : Store) (p : Page) : Op → Prop
  | .buildLeaf old xs =>
    Fill.RowsIn c xs ∧ Dispatch.Gate.Leaf c xs ∧
      Dispatch.Gate.LeafTest c xs.length (payload xs) ∧ LeafStart c old xs
  | .buildBranch old ps ks sums =>
    Fill.PartsIn c ps.length ks ∧
      Dispatch.Gate.Branch c ⟨c.keyWidth, ps, ks, sums⟩ ∧ BranchStart c old ks
  | .insert l _ k v =>
    ∃ bs, s p = some bs ∧ InsertRoute.Args.Inserting ⟨c, bs, l.length, k, v⟩
  | .replace l _ _ _ v =>
    ∃ bs, s p = some bs ∧ EditRoute.Replacing false c bs l.length v
  | .patch src l _ _ _ v =>
    ∃ bs, s src = some bs ∧ EditRoute.Wrapped c p bs l.length v
  | _ => True

def Evidence (c : Config) (s : Store) (p : Page) (op : Op) :=
  Control c s p op ∧ Calls c s p op

private theorem controller {c : Config} {d : Directory} {s : Store} {p : Page}
    {op : Op} (support : Supported c) (base : Present c s d)
    (valid : Ready c d p op) (e : Enables c s p op) : Control c s p op := by
  cases op with
  | buildLeaf old xs =>
    have fits : leafSize c xs < 2^64 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt valid.2.1.room valid.2.1.slice)
        (by decide)
    have count : xs.length < 2^64 := Nat.lt_of_le_of_lt valid.2.2.2.1 (by decide)
    refine ⟨Fill.rowsIn c xs count (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fits),
      Dispatch.Gate.leaf c xs count fits, Dispatch.Gate.leafTest _ _ _ count fits,
      ?_⟩
    intro prog spec
    let ⟨_, ⟨b, found, _⟩, _, init, _⟩ := spec
    exact ⟨b, found, init b found _ old xs (sizedLeaf valid) rfl valid.2.1.slice⟩
  | buildBranch old ps ks sums =>
    have fits : BranchBuild.size c.keyWidth ks < 2^64 :=
      Nat.lt_trans (Nat.lt_of_le_of_lt valid.2.1.room valid.2.1.slice)
        (by decide)
    have count : ks.length < 2^64 := Nat.lt_of_le_of_lt valid.2.2.2.1 (by decide)
    have arity : ps.length < 2^64 := by
      rw [valid.2.2.2.2.1]
      exact Nat.lt_of_le_of_lt (Nat.succ_le_succ valid.2.2.2.1) (by decide)
    refine ⟨Fill.partsIn c ps.length ks arity count
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fits),
      Dispatch.Gate.branch _ _ rfl fits, ?_⟩
    intro prog spec
    let ⟨_, ⟨b, found, _⟩, _, init, _⟩ := spec
    exact ⟨b, found,
      init b found c p old ps ks (sizedBranch valid) valid.2.1.slice⟩
  | insert l r k v =>
    let ⟨bs, ⟨old, stored, _, kw, vw, _⟩, room, small, _⟩ := e
    exact ⟨bs, stored, InsertRoute.insert _ _ _ _ l r _ _ old stored small kw vw room⟩
  | replace l r k prev v =>
    let ⟨bs, ⟨old, stored, _, _⟩, room, small, _⟩ := e
    exact ⟨bs, stored, EditRoute.replace _ _ _ _ l r _ _ _ old stored
      small valid.2.1 room⟩
  | patch src l r k prev v =>
    let ⟨_, ok, len, found, same⟩ := valid
    have old : leaf c s src (l ++ (k, prev) :: r) := base _ _ found
    let ⟨bs, stored, _, small⟩ := leafBuffer support old
    have moved := moveLeaf old ok len (show put s p (some bs) p = s src by
      rw [here, stored])
    exact ⟨bs, stored, (EditRoute.patch.2 c _ p bs l r k prev v moved
      (here _ p _) small support.2.1 support.2.2 same).1⟩
  | _ => trivial

theorem dispatch (c : Config) (d : Directory) (s : Store) (rs : List Request)
    (support : Supported c) (base : Present c s d) (result : Verified c d s rs) :
    Checked (fun c s p op => Supplied c op ∧ Evidence c s p op) c d s rs := by
  apply supplied _ _ _ _ _ result.1
  have logs : Prepared c d rs ∧ Checked Enables c d s rs :=
    ⟨result.1, result.2.1⟩
  clear result
  induction rs generalizing d s with
  | nil => trivial
  | cons r rs ih =>
    let ⟨⟨ready, tail⟩, enables⟩ := logs
    have call := (linked LeafExecProof.law EditTrace.insert EditTrace.replace
      (EraseTrace.single Header.cached) (EraseTrace.bulk Header.cached)
      _ _ _ _ enables).1
    let ⟨step, out, did, valid, free, rest⟩ := enables
    exact ⟨⟨controller support base ready step, call⟩, out, did, valid, free,
      ih _ _ valid ⟨tail, rest⟩⟩

end Route
