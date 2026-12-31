-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedSpec
import TableApiExamples

namespace Ordered.ProgressExamples
open Spec Point TableApi TableProgress
open TableApi.Examples (single one leaf wordWorld branchWorld allow)
open Tree.Sample (cfg)
open Point.Fork (first second)
open Dispatch (Data unit)

-- Project the contract required by the selected theorem: an example
-- using a detached progress proof would miss a regression in specs.
private theorem progress {p : Trusted.MirAst.Program} (checked : specs.property p) :
    TableProgress.Law := checked.2.2.2.2.1.progress

private theorem words : KeyOrder (Direct.words cfg) compareWords :=
  WordOrder.total { cfg with valueWidth := some 8 }

-- Three calls, just one item. Reversing after exhaustion costs a call,
-- not a second item from the singleton leaf.
theorem fixedCalls {p : Trusted.MirAst.Program} (checked : specs.property p) :
    let replies := [Scan.Reply.item (little 8 7, little 8 42), .done, .done]
    ∃ v, Scan.Starts wordWorld (some one) .unbounded .unbounded v ∧
      PublicSteps true wordWorld v (.live []) [.back, .front, .back] replies ∧
      WalkProgress.Budget wordWorld 1 3 replies := by
  obtain ⟨v, rs, start, run, _, bound, normal⟩ := (progress checked).ranges true _ _
    ⟨rfl, rfl⟩ words single allow 0 (some one) ⟨by decide, leaf⟩
      .unbounded .unbounded trivial trivial [.back, .front, .back]
  rw [normal (fun _ _ => rfl)] at run bound
  exact ⟨v, start, run, bound⟩

private theorem slices : KeyOrder (Direct.slices cfg) compareBytes :=
  ByteKeys.total { cfg with keyWidth := none, valueWidth := none }

-- No grant or constructed leaf is supplied. The empty insert reaches
-- build, rejects the allocation and leaves its root slot empty.
theorem allocationFault {p : Trusted.MirAst.Program} (checked : specs.property p) (e : Data) :
    let c := Direct.words cfg
    let k := little 8 7
    let v := little 8 42
    Fault.NoLeaf false c k v e ∧ Fault.FailedInsert true c absent k v e :=
  ((progress checked).changes.2.2.2 true _ _ ⟨rfl, rfl⟩ words).1 _ _ e
    (fun _ => rfl) (fun _ => rfl) rfl

noncomputable def rejectChild : Scan.World :=
  { branchWorld with allow := fun past _ => past.isEmpty }

-- The branch is readable; the selected leaf is not. Check both callers,
-- including the recursive argument, page release and returned error.
theorem childFault {p : Trusted.MirAst.Program} (checked : specs.property p) (e : Data) :
    let c := Direct.slices cfg
    let root := Flush.rootAt Fork.root 0
    Fault.FailedRemove false c root [2] e ∧ Fault.FailedInsert false c root [2] [] e ∧
      ∃ page x q, Fault.Chain true rejectChild [2] [] e [] Fork.root.root page 0 true x q ∧
        Fault.Denied true ⟨c, Fork.root.root, page, 0, 2, [2], []⟩ e := by
  obtain ⟨x, _, _, _, _, _, _, length, fail⟩ :=
    ((progress checked).changes.2.2.2 false _ _ ⟨rfl, rfl⟩ slices).2 Fork.pages
      rejectChild.allow 1 Fork.root Fork.tree (by decide) [2]
      ⟨by decide, fun _ impossible => by cases impossible⟩
  obtain ⟨q, no⟩ : ∃ q, Fault.failure rejectChild [] (Fault.pages x) = some q := by
    generalize Fault.pages x = path at length ⊢
    cases path with
    | nil => contradiction
    | cons a tail =>
      cases tail with
      | nil => change 1 = 2 at length; cases length
      | cons b rest => exact ⟨b, rfl⟩
  obtain ⟨del, invoke⟩ := fail q no 0 e
  obtain ⟨page, trace, root, put⟩ := invoke []
  exact ⟨del, put (fun h => by cases h) rfl, page, x, q, trace, root⟩

noncomputable def owner : Flush.Owner := ⟨Filter.pool (Direct.slices cfg), Flush.rootAt Fork.root 0⟩

noncomputable def devices : Park.Devices (Direct.slices cfg) :=
  let live : Park.Image (Direct.slices cfg) := ⟨branchWorld, rfl, slices,
    Scan.pointRouting false slices, 1, some Fork.root, 0, Fork.tree, by decide, fun _ => unit⟩
  ⟨fun _ _ _ => live, fun bs _ => bs, fun bs _ => bs,
    fun v => .ok (unit, v), fun _ => none, fun _ _ => .ok (some (.token 8)),
    fun a _ => a.unchanged, fun _ ok _ => ok⟩

def settled : Park.Facing (Direct.slices cfg) :=
  ⟨.rest (.quiet .unbounded), .rest (.quiet .unbounded), absent, false⟩

noncomputable def skip : Filter.Policy :=
  ⟨false, fun n _ => n == 1, fun _ => none, fun _ => none, TreeFlow.entryPair,
    TreeFlow.entryPair, fun _ _ v => v,
    fun _ _ hit v => if hit then settled.view owner .front else v⟩

private theorem closedLoans : Park.Coherent owner devices skip := by
  refine ⟨fun _ _ => rfl, fun _ _ _ loan => loan, ?_⟩
  intro n d b v loan
  cases b
  · exact loan
  · exact ⟨owner.unchanged, settled, fun _ _ => rfl, rfl⟩

-- The reverse call skips the longer key and extracts the shorter one.
-- The drop after that single call starts on the returned range, not the
-- original bounded one. Stopping before the first call is also legal.
theorem variableSkip {p : Trusted.MirAst.Program} (checked : specs.property p) (pred : Data) :
    let u := Filter.begin (Direct.slices cfg) owner.root pred [2] [6]
    let xs := [first, second]
    let t := Filter.Trip u skip .back 0 xs.reverse
    Filter.Open skip (Direct.slices cfg) owner.root pred [2] [6] ∧
      t.result = .found first ∧ t.tested = 2 ∧
      Park.terminal skip [.back] u 0 xs = (⟨settled.view owner .front, pred⟩, 2) ∧
      Park.Consumer owner devices skip [] u xs ∧
      Park.Consumer owner devices skip [.back] u xs := by
  obtain ⟨start, go⟩ := (progress checked).consumer _ owner.root pred devices skip closedLoans [2] [6]
  exact ⟨start, rfl, rfl, rfl, go compareBytes (some Fork.root) [],
    go compareBytes (some Fork.root) [.back]⟩

def failDiscard (e : Data) : Filter.Policy :=
  ⟨true, fun _ _ => false, fun _ => none, fun _ => some e, TreeFlow.entryPair,
    TreeFlow.entryPair, fun _ _ v => v, fun _ _ _ v => v⟩

def dirty (e : Data) : Keep.Motion :=
  ⟨fun _ s => s, fun _ _ s => {s with removed := [.word 0], detached := true, leaf := .error e}⟩

private theorem retainOne {p} (checked : specs.property p) :
    let a : Flush.Owner := ⟨Filter.pool wordWorld.cfg, Flush.rootAt one 0⟩
    ∃ es pos, Flush.Seek a.pool a.root .start es (ok unit) (present pos) ∧
      ∀ pred w m, Keep.Body wordWorld.cfg a.root pred .unbounded .unbounded w
        compareWords m one.rows (some pos) none := by
  obtain ⟨_, _, es, pos, f, _, reached, answer, seek, landing, body⟩ :=
    (progress checked).retain.2.2.1 wordWorld 0 one words (Scan.pointRouting true words) leaf
      (by decide) 0 (fun _ => unit) .unbounded .unbounded trivial
  cases reached with
  | refused no | interrupted _ _ no => cases no
  | positioned =>
    cases f with
    | some => cases answer
    | none =>
      obtain ⟨_, _, eq⟩ := landing.2
      subst pos
      exact ⟨es, _, seek, body⟩

-- The read succeeds, discarding the row fails, then closing its dirty
-- leaf fails too. Preserve the first error and propagate the poison bit.
theorem retainFault {p : Trusted.MirAst.Program} (checked : specs.property p) (pred e later : Data) :
    let a : Flush.Owner := ⟨Filter.pool wordWorld.cfg, Flush.rootAt one 0⟩
    let plan := Keep.Plan.mk a pred (failDiscard e) compareWords .unbounded (dirty later)
    ∃ es pos,
      let r := Keep.process plan .unbounded one.rows (some pos) none
      Flush.Seek a.pool a.root .start es (ok unit) (present pos) ∧
      r.tested = 1 ∧ r.error = some e ∧ r.post.endResult = some later ∧
      r.finalState.poisoned = true ∧ Keep.Body wordWorld.cfg a.root pred .unbounded
        .unbounded (failDiscard e) compareWords (dirty later) one.rows (some pos) none := by
  obtain ⟨es, pos, seek, body⟩ := retainOne checked
  exact ⟨es, pos, seek, rfl, rfl, rfl, rfl, body ..⟩

-- Closing the last row changes the header and leaves one page for the
-- outer merge. The public table must see the new root, and the helper
-- must not substitute the empty vector it started with.
def removed : Flush.Install := ⟨absent, [TreeFlow.num one.root]⟩

def discard : Filter.Policy := {failDiscard unit with actionFault := fun _ => none}

def eraseOnly : Keep.Motion :=
  ⟨fun _ s => s, fun _ _ s =>
    {s with
      removed := [.word 0]
      detached := true
      loans := {s.loans with splice := removed}}⟩

theorem mergeRetired {p} (checked : specs.property p) (pred : Data) :
    let a : Flush.Owner := ⟨Filter.pool wordWorld.cfg, Flush.rootAt one 0⟩
    let plan := Keep.Plan.mk a pred discard compareWords .unbounded eraseOnly
    let events := Keep.collect wordWorld.cfg a.root pred .unbounded .unbounded (ok unit) false removed
    ∃ es pos,
      let r := Keep.process plan .unbounded one.rows (some pos) none
      Flush.Seek a.pool a.root .start es (ok unit) (present pos) ∧
      r.tested = 1 ∧ r.error = none ∧ r.finalState.loans.now = removed ∧
      events[3]? = some ⟨.merge, [.fields [.token 8], .vector [TreeFlow.num one.root]], unit⟩ ∧
      Keep.Helper wordWorld.cfg plan .unbounded one.rows (some pos) none ∧
      Keep.Forward wordWorld.cfg a.root pred .unbounded .unbounded events (ok unit) false absent := by
  obtain ⟨es, pos, seek, body⟩ := retainOne checked
  obtain ⟨helper, publicRun⟩ := body pred discard eraseOnly
  exact ⟨es, pos, seek, rfl, rfl, rfl, rfl, helper, publicRun⟩

-- Keep the old queue, skip the page reclaimed in place, and preserve
-- the order of the other two native calls. A redirected parent with
-- no copy contributes no release at all.
theorem mixedRelease {p} (checked : specs.property p) :
    let page := Tree.Sample.page
    let before := [TreeFlow.num (page 7)]
    let immediate := fun q : Page => decide (q.index = 2)
    let later := [TreeFlow.num (page 1), TreeFlow.num (page 3)]
    Flush.Retires cfg immediate before
      ([page 1, page 2, page 3].map (TreeFlow.released cfg)) (before ++ later) ∧
    ∀ (a : TreeFlow.SpliceRun.Frame) x k,
      (a.redir x).copied a.own = false →
      Flush.Retires a.p.c immediate before
        ((a.direct x k).releases.map (TreeFlow.released a.p.c)) before := by
  let page := Tree.Sample.page
  let immediate := fun q : Page => decide (q.index = 2)
  have releases := (progress checked).flush.1
  exact ⟨releases.1 cfg immediate [TreeFlow.num (page 7)] [page 1, page 2, page 3],
    fun a x k same => releases.2 a x k same immediate [TreeFlow.num (page 7)]⟩

end Ordered.ProgressExamples
