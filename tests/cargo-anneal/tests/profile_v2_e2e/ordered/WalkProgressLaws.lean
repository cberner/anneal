-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WalkProgressSpec
import ScanIterate
import ScanLaws
import PointExamples

namespace WalkProgress
open Spec Scan

variable {w : World} {h : Nat} {source : Option View} {a b : Endpoint Bytes}
variable {xs : List Entry} {v : Data}

private theorem positive {d : Side} {path a : List Frame} {p : Page}
    (up : Swing w d path (some (a, p))) : 0 < a.length := by
  generalize eq : some (a, p) = result at up
  induction up with
  | root => cases eq
  | skip _ _ _ _ _ ih => exact ih eq
  | found =>
    cases eq
    rw [List.length_append, List.length_singleton]
    exact Nat.succ_pos _

private theorem cross (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search) : Crossing w := by
  intro h t x l r small path d past spent
  have depth := path.depth small
  cases crossing (d := d) ord route path spent with
  | inl stop =>
    exact .inl ⟨stop.1, stop.2, move_end stop.2 depth past⟩
  | inr moved =>
    let ⟨z, move, _, nextPath⟩ := moved
    have run := move_leaf move depth (nextPath.depth small) past
    cases move with
    | @go a p y up down =>
      have levels := nextPath.length
      change (a ++ y.path).length = h at levels
      rw [List.length_append] at levels
      exact .inr ⟨a, p, y, up, down, levels,
        Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_left (positive up)) levels, nextPath, run⟩

private theorem cursors (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search) : Cursors w := by
  intro h t x l r small path
  exact ⟨path.length, fun past =>
    ⟨Scan.next ord route small path past, Scan.prev ord route small path past⟩⟩

private theorem charge {n k : Nat} {rs : List Reply} (e : Entry)
    (bound : Budget w n k rs) : Budget w (n + 1) (k + 1) (.item e :: rs) := by
  let ⟨items, tail, total, outcome⟩ := bound
  refine ⟨e :: items, tail, ?_, ?_⟩
  · rw [List.length_cons, Nat.add_right_comm, total]
  · cases outcome with
    | inl clean =>
      left
      refine ⟨Nat.succ_le_succ clean.1, ?_, ?_⟩
      · cases clean.2.1 with
        | inl empty => exact .inl empty
        | inr full => exact .inr (congrArg Nat.succ full)
      · rw [clean.2.2]; rfl
    | inr error =>
      let ⟨past, p, count, denied, le, size, replies⟩ := error
      exact .inr ⟨past, p, count, denied, Nat.succ_le_succ le, size,
        congrArg (List.cons (Reply.item e)) replies⟩

-- Once the driver has closed the range there is no second search. In
-- particular it cannot report a storage failure on a later empty call.
private theorem closedTail (w : World) (a b : Endpoint Bytes) (past : List Page)
    (ds : List Side) :
    Executes w (closed (bound a) (bound b)) (.live past) ds
      (List.replicate ds.length .done) ∧
    Answers [] ds (List.replicate ds.length .done) ∧
    List.replicate ds.length Reply.done = normal [] ds := by
  induction ds with
  | nil => exact ⟨.stop, .stop, rfl⟩
  | cons d ds ih =>
    rw [List.length_cons, List.replicate_succ]
    refine ⟨.done (exhausted_driver w a b d past) ih.1, .empty d ih.2.1, ?_⟩
    rw [ih.2.2]
    cases d <;> rfl

private theorem deniedTail (w : World) (s : Slots) (past : List Page)
    (p : Page) (ds : List Side) :
    Executes w (s.value true) (.failed past p) ds
      (List.replicate ds.length .previousIo) := by
  induction ds with
  | nil => exact .stop
  | cons d ds ih =>
    rw [List.length_cons, List.replicate_succ]
    exact .previousIo (previous_io w s _ d) ih

-- Induct on requests, not on a presumed successful execution. Each item
-- decreases the residual window by exactly one, including a back step.
private theorem run (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (domain : Snapshot w h source) (inv : Remaining w h a b source xs v)
    (past : List Page) (ds : List Side) :
    ∃ rs, Executes w v (.live past) ds rs ∧ Answers xs ds rs ∧
      Budget w xs.length ds.length rs ∧ (Reliable w → rs = normal xs ds) := by
  induction ds generalizing xs v past with
  | nil =>
    exact ⟨[], .stop, .stop, ⟨[], 0, rfl, .inl ⟨Nat.zero_le _, .inl rfl, rfl⟩⟩,
      fun _ => rfl⟩
  | cons d ds ih =>
    cases progress ord route domain inv d past with
    | @done done lo hi empty _ proof =>
      subst xs
      let ⟨rest, answers, same⟩ := closedTail w lo hi done ds
      refine ⟨_, .done proof rest, .empty d answers, ?_, ?_⟩
      · refine ⟨[], ds.length + 1, Nat.zero_add _, .inl ⟨Nat.zero_le _, .inr rfl, ?_⟩⟩
        rw [List.replicate_succ]; rfl
      · intro _
        rw [same]
        cases d <;> rfl
    | @item done e rest output g pop backed rem _ proof =>
      let ⟨rs, trace, answers, budget, same⟩ := ih rem done
      refine ⟨_, .item backed proof trace, ?_, ?_, ?_⟩
      · cases pop with
        | front => exact .front _ answers
        | back => exact .back _ answers
      · cases pop with
        | front => exact charge e budget
        | back =>
          rw [List.length_append, List.length_singleton]
          exact charge e budget
      · intro reliable
        rw [same reliable]
        cases pop with
        | front => rfl
        | back => simp [normal, List.reverse_append]
    | @failed done p s denied _ proof =>
      refine ⟨_, .failed denied proof (deniedTail w s done p ds), .error d p,
        ⟨[], ds.length + 1, Nat.zero_add _,
          .inr ⟨done, p, ds.length, denied, Nat.zero_le _, rfl, rfl⟩⟩, ?_⟩
      intro reliable
      rw [reliable done p] at denied
      cases denied

theorem law : Law := by
  intro w ord route
  refine ⟨seek_law ord route, cross ord route, cursors ord route, ?_⟩
  intro h source domain a b _ _ ds
  let ⟨v, start, inv⟩ := start_range ord route domain a b
  let ⟨rs, trace, answers, budget, same⟩ := run ord route domain inv [] ds
  let ⟨raw, decoded, unique⟩ := trace.observed start
  exact ⟨v, rs, raw, start, trace, answers, budget, same, decoded, unique⟩

namespace Examples
open Tree.Sample (cfg)
open Point.Fork (root pages tree first second)

private noncomputable def image : World :=
  ⟨slices cfg, pages, compareBytes, probes false (slices cfg) compareBytes,
    fun _ _ => true⟩

private def checks (a b : Endpoint Bytes) (ds : List Side) (rs : List Reply) :=
  ∃ v, Starts image (some root) a b v ∧ Executes image v (.live []) ds rs ∧
    Budget image (selectedRows image.cmp a b (some root)).length ds.length rs

private theorem sample (a b : Endpoint Bytes) (lo : Legal image.cfg a)
    (hi : Legal image.cfg b) (ds : List Side) :
    checks a b ds (normal (selectedRows image.cmp a b (some root)) ds) := by
  have family := Scan.claim.2.2.2.2 cfg
  have ranges := (law image family.1 family.2.1).2.2.2
  let ⟨v, rs, _, start, calls, _, bound, expected, _⟩ :=
    ranges 1 (some root) ⟨by decide, tree⟩ a b lo hi ds
  rw [← expected (fun _ _ => rfl)]
  exact ⟨v, start, calls, bound⟩

-- Stop after a single request, without demanding the other leaf.
theorem early : checks .unbounded .unbounded [.back] [.item second] :=
  sample .unbounded .unbounded True.intro True.intro _

theorem across : checks .unbounded .unbounded [.back, .front, .front, .back]
    [.item second, .item first, .done, .done] :=
  sample .unbounded .unbounded True.intro True.intro _

-- Skip the first leaf's only row, then include the exact upper endpoint.
theorem boundary : checks (.excluded [2]) (.included [5, 0]) [.front, .back]
    [.item second, .done] :=
  sample (.excluded [2]) (.included [5, 0])
    ⟨by decide, fun _ eq => by cases eq⟩ ⟨by decide, fun _ eq => by cases eq⟩ _

theorem gap : checks (.included [3]) (.included [3]) [.front, .back] [.done, .done] :=
  sample (.included [3]) (.included [3])
    ⟨by decide, fun _ eq => by cases eq⟩ ⟨by decide, fun _ eq => by cases eq⟩ _

private noncomputable def denied : World := { image with allow := fun _ _ => false }

-- Even an empty selection may require a read. The error costs one call;
-- reversing direction afterwards cannot restart the search.
theorem refusal :
    let k : Endpoint Bytes := .included [3]
    selectedRows denied.cmp k k (some root) = [] ∧
    ∃ v rs, Starts denied (some root) k k v ∧
      Executes denied v (.live []) [.back, .front] rs ∧ Budget denied 0 2 rs ∧
      rs = [.error root.root, .previousIo] := by
  let k : Endpoint Bytes := .included [3]
  have valid : Legal denied.cfg k := ⟨by decide, fun _ eq => by cases eq⟩
  have steps : Laws denied := (Scan.claim.2.2.2.2 cfg).2.2.1 pages _
  let ⟨start, _, error⟩ := steps.firstFailure root.root k k valid valid rfl .back [] rfl
  exact ⟨rfl, _, _, start, .failed rfl error (.previousIo (steps.latched _ _ _) .stop),
    ⟨[], 2, rfl, .inr ⟨[], root.root, 1, rfl, Nat.zero_le _, rfl, rfl⟩⟩, rfl⟩

end Examples

end WalkProgress
