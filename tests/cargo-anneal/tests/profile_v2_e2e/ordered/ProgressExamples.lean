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

-- Reverse [2, 6) across two single-entry leaves. A peek settles the
-- back gap at one. Both actions move it to zero and clear settlement.
-- Only the removal detaches guards and records a pending index.
noncomputable def backLoan (t : View) (i : Nat) (pending : Bool) (ready : Data) :=
  let bs := (Fork.pages t.root).getD []
  let tip := Pop.tip (TreeFlow.immutable t.root bs) i 1
  let s := Park.state (present (Pop.atLeaf tip)) (if pending then [0] else []) pending false none
  Park.ends owner .back (Park.live s) (Park.idle (.included [2])) ready false

def detachedPair :=
  let backing := Data.tagged 3 [.page ((Fork.pages Fork.left.root).getD [])]
  Data.fields [Update.oldGuard backing 12 1 absent, Update.oldGuard backing 13 0 absent]

-- A single entry follows the count and two four-byte end offsets.
def guards (x : Entry) :=
  let t := if x.1 = first.1 then Fork.left else Fork.right
  let backing := Data.tagged 3 [.page ((Fork.pages t.root).getD [])]
  Data.fields [Update.oldGuard backing 12 x.1.length absent,
    Update.oldGuard backing (12 + x.1.length) x.2.length absent]

theorem guardOffsets :
    let backing := Data.tagged 3 [.page ((Fork.pages Fork.right.root).getD [])]
    guards first = detachedPair ∧
    guards second = .fields [Update.oldGuard backing 12 2 absent, Update.oldGuard backing 14 2 absent] :=
  ⟨rfl, rfl⟩

noncomputable def reverseScan : Filter.Policy :=
  ⟨false, fun n _ => n == 1, fun _ => none, fun _ => none, TreeFlow.entryPair, guards,
    fun n _ _ =>
      backLoan (if n = 0 then Fork.right else Fork.left) 1 false (present (Filter.side .back)),
    fun n _ hit _ => backLoan (if n = 0 then Fork.right else Fork.left) 0 hit absent⟩

private theorem closedLoans (w : Park.Devices (Direct.slices cfg))
    (read : Park.Readable w.read owner.root) : Park.Coherent owner w reverseScan := by
  have loan (n i : Nat) (hit : Bool) (ready : Data) :
      Park.Supported owner w (backLoan (if n = 0 then Fork.right else Fork.left) i hit ready) := by
    let t := if n = 0 then Fork.right else Fork.left
    let x := if n = 0 then second else first
    let tip : Park.Focus := ⟨Pop.pathRef, t.root, (Fork.pages t.root).getD [], i, 1,
      fun _ => x.1, fun _ => x.1⟩
    have save : Park.CanSave (Direct.slices cfg) tip (if hit then [0] else []) hit := by
      intro dirty
      cases hit with
      | false => exact False.elim (dirty rfl)
      | true =>
        have stored : Spec.leaf (Direct.slices cfg) Fork.pages t.root [x] := by
          unfold t x
          cases n with
          | zero =>
            change Spec.leaf _ _ Fork.right.root [second]
            exact ⟨List.cons_ne_nil _ _, by decide, Fork.singleton _,
              (by change 14 < 4294967296; decide), (by change 16 < 4294967296; decide),
              0, Tree.Sample.valid 2 (by decide), by decide, Tree.Sample.zeros 48, rfl, rfl, by decide⟩
          | succ n =>
            change Spec.leaf _ _ Fork.left.root [first]
            exact ⟨List.cons_ne_nil _ _, by decide, Fork.singleton _,
              (by change 13 < 4294967296; decide), (by change 13 < 4294967296; decide),
              0, Tree.Sample.valid 1 (by decide), by decide, Tree.Sample.zeros 51, rfl, rfl, by decide⟩
        obtain ⟨bs, eq, fields⟩ := Fields.leaf_fields stored
        have small : x.1.length < 2 ^ 63 := by
          unfold x
          split <;> decide
        refine ⟨rfl, fun d => ⟨?_, [x], ?_, ?_⟩⟩
        · unfold Park.Focus.bound
          split <;> exact ⟨small, fun _ h => by cases h⟩
        · change Fields.LeafFields _ ((Fork.pages t.root).getD []) _
          rw [eq]
          exact fields
        · intro j mem
          cases List.eq_of_mem_singleton mem
          exact Nat.zero_lt_succ _
    exact ⟨owner.unchanged,
      ⟨.rest (.quiet (.included [2])), .active (.on tip (if hit then [0] else []) hit none save),
        ready, false⟩, read, rfl⟩
  exact ⟨read, fun n _ _ _ => loan n 1 false _, fun n _ hit _ _ => loan n 0 hit _⟩

-- Drop must start on the returned live end with index zero pending.
-- Retain the device premise so the same caller can run with different
-- installation and failure policies.
theorem variableSkip {p} (checked : specs.property p) (pred : Data)
    (w : Park.Devices (Direct.slices cfg)) (read : Park.Readable w.read owner.root) :
    let u := Filter.begin (Direct.slices cfg) owner.root pred [2] [6]
    let xs := [first, second]
    Filter.Open reverseScan (Direct.slices cfg) owner.root pred [2] [6] ∧
      Park.terminal reverseScan [.back] u 0 xs = (⟨backLoan Fork.left 0 true absent, pred⟩, 2) ∧
      Park.Consumer owner w reverseScan [] u xs ∧
      Park.Consumer owner w reverseScan [.back] u xs := by
  obtain ⟨start, go⟩ := (progress checked).consumer _ owner.root pred w reverseScan
    (closedLoans w read) [2] [6]
  exact ⟨start, rfl, go compareBytes (some Fork.root) [], go compareBytes (some Fork.root) [.back]⟩

theorem reverseExtraction {p} (checked : specs.property p) (pred : Data) (f : Filter.Finish) :
    let c := Filter.begin (Direct.slices cfg) owner.root pred [2] [6]
    let t := Filter.Trip c reverseScan .back 0 [second, first]
    let skipped := backLoan Fork.right 0 false absent
    let taken := backLoan Fork.left 0 true absent
    t.tested = 2 ∧ t.result = .found first ∧ t.finishAt.range = taken ∧
      (t.events f)[4]? = some ⟨.retreat, [backLoan Fork.right 1 false (present (Filter.side .back))],
        Filter.returned (ok (.word 1)) skipped⟩ ∧
      (t.events f)[5]? = some ⟨.inspectPrev, [skipped],
        Filter.returned (ok (present (TreeFlow.entryPair first)))
          (backLoan Fork.left 1 false (present (Filter.side .back)))⟩ ∧
      (t.events f)[9]? = some ⟨.harvestPrev, [backLoan Fork.left 1 false (present (Filter.side .back))],
        Filter.returned (ok (present detachedPair)) taken⟩ ∧
      Filter.ScanCall c reverseScan .back f t ∧
      Filter.Step c ⟨taken, pred⟩ reverseScan .back f (.found first) := by
  have session := ((progress checked).extract.2.2 reverseScan (Direct.slices cfg)
    owner.root pred [2] [6]).2 compareBytes (some Fork.root) f [.back]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, session.2.1, session.2.2.1⟩

-- Inject failures on discard and cleanup to exercise error precedence.
-- A settled singleton can normally record index zero without storage.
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

-- Preserve the first injected error and propagate the poison bit.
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

-- Discard advances past the singleton without detaching a guard.
-- The next peek closes that exhausted leaf and reseeks the empty
-- tree. The final finish sees the already updated root and queue.
def removed : Flush.Install := ⟨absent, [TreeFlow.num one.root]⟩

def discard : Filter.Policy := {failDiscard unit with actionFault := fun _ => none}

def advanceOnly (s : Keep.Pending) :=
  let tip := Pop.tip (TreeFlow.immutable one.root TableApi.Examples.raw) 1 1
  {s with pos := some (Pop.atLeaf tip), removed := [.word 0]}

def pastEnd (s : Keep.Pending) :=
  {s with pos := none, removed := [], loans := Keep.fixedLoans removed}

def eraseOnly : Keep.Motion :=
  ⟨fun n s => if n = 0 then s else pastEnd s, fun _ _ s => advanceOnly s⟩

theorem mergeRetired {p} (checked : specs.property p) (pred : Data) :
    let a : Flush.Owner := ⟨Filter.pool wordWorld.cfg, Flush.rootAt one 0⟩
    let plan := Keep.Plan.mk a pred discard compareWords .unbounded eraseOnly
    let events := Keep.collect wordWorld.cfg a.root pred .unbounded .unbounded (ok unit) false removed
    ∃ es pos,
      let r := Keep.process plan .unbounded one.rows (some pos) none
      let start := plan.clean (some pos)
      let moved := advanceOnly start
      Flush.Seek a.pool a.root .start es (ok unit) (present pos) ∧
      r.steps[7]? = some ⟨.discard, [plan.atState start],
        Filter.returned (ok (.word 1)) (plan.atState moved)⟩ ∧
      moved.pos = some (Pop.atLeaf
        (Pop.tip (TreeFlow.immutable one.root TableApi.Examples.raw) 1 1)) ∧
      moved.removed = [.word 0] ∧ moved.detached = false ∧ moved.loans.now = a.unchanged ∧
      r.steps[8]? = some (plan.peek moved (pastEnd moved) (ok absent)) ∧
      r.pending.loans.now = removed ∧ r.pending.pos = none ∧ r.pending.removed = [] ∧
      r.tested = 1 ∧ r.error = none ∧ r.finalState.loans.now = removed ∧
      events[3]? = some ⟨.merge, [.fields [.token 8], .vector [TreeFlow.num one.root]], unit⟩ ∧
      Keep.Helper wordWorld.cfg plan .unbounded one.rows (some pos) none ∧
      Keep.Forward wordWorld.cfg a.root pred .unbounded .unbounded events (ok unit) false absent := by
  obtain ⟨es, pos, seek, body⟩ := retainOne checked
  obtain ⟨helper, publicRun⟩ := body pred discard eraseOnly
  exact ⟨es, pos, seek, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, helper, publicRun⟩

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
