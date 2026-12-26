-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WindowRange
import SplicePacked
import WindowContractSpec
import NarrowLimits

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {z : Band} {p : Parent} {d : Directory} {s : Store}
  {c : Config} {n i lo hi : Nat} {xs : List Entry} {rs : List Splice.Child}

theorem oldIds (h : w.Inputs d s) (endAt : i+n ≤ w.p.n) :
    (pages w.p i n).length = n ∧
      ∀ q, q ∈ pages w.p i n → ∃ xs, d q = some (.leaf xs) := by
  induction n generalizing i with
  | zero => exact ⟨rfl, fun _ m => nomatch m⟩
  | succ n ih =>
    have last : i+1+n ≤ w.p.n := by rw [Nat.add_right_comm]; exact endAt
    have more := Nat.le_trans (Nat.le_add_right _ _) last
    let ⟨len, found⟩ := ih last
    rw [pages, List.length_cons, len]
    refine ⟨rfl, ?_⟩
    intro q m
    cases m with
    | head => exact ⟨w.old i, (h.originals i more).1⟩
    | tail _ m => exact found _ m

theorem build (h : w.Inputs d s) (ok : Bounded w w.selected)
    (greedy : Packing.GreedyLaw) (replace : Packing.ReplacementLaw)
    (grant : Packing.Grants w.c w.grants d 0 w.plan) :
    Leaves w d s ∧ Level.Sound w.c (w.leaves.map stem) := by
  let ⟨_, _, _, input, keys⟩ := ok
  let ⟨flat, sized, make⟩ := replace w.c w.selected.rows input
  let ⟨call, length, write⟩ := make w.grants w.sep
  have eq : w.plan.flatten = w.selected.rows := flat
  have low := Packing.countLimit _ (fun _ m => (sized _ m).1)
  rw [flat] at low
  let ⟨support, free, base, _⟩ := h.valid
  exact ⟨⟨(greedy _ _ input).1, call, Nat.le_trans (Nat.le_of_eq length) low,
    write d s support free base grant⟩,
      SpliceRun.indexed sized h.encoder (fun _ m => keys _ (eq ▸ m)) grant⟩

theorem formed (valid : w.p.Valid) (range : z.Inside w.p)
    (sound : Level.Sound w.c (rs.map stem)) :
    Level.Sound w.c (z.arms w.p rs) ∧ Level.Known (z.arms w.p rs) := by
  have left : 0 + z.lo < w.p.n := by
    rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le range.1 range.2
  have right : z.hi + z.remaining w.p ≤ w.p.n :=
    Nat.le_of_eq (Nat.add_sub_of_le range.2)
  have middle : Level.Complete (rs.map stem) := by
    intro x m
    obtain ⟨y, _, rfl⟩ := Level.origin m
    rfl
  exact ⟨Level.appendSound (Level.appendSound
    (Repack.safe valid (Nat.le_of_lt left)) sound) (Repack.safe valid right),
      Level.appendKnown (Level.appendComplete (Repack.allKeys valid left) middle)
        (Repack.most valid right)⟩

theorem length (range : z.Inside p) (rs : List Splice.Child) :
    (z.arms p rs).length = z.total p rs := by
  rw [Band.arms, List.length_append, List.length_append, List.length_map,
    Repack.keepCount, Repack.keepCount]
  exact sum range rs

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {p : Parent} {d : Directory} {s : Store} {c : Config}
  {n lo count : Nat} {as_ : List Arm}

theorem keys (safe : Level.Sound c as_) (known : Level.Known as_) :
    Keys (parts as_).keys ∧ Width c.keyWidth (parts as_).keys := by
  have good : ∀ k, k ∈ (parts as_).keys → Key c k := by
    intro k m
    obtain ⟨x, index, rfl⟩ := Level.origin m
    exact (safe _ (List.dropLast_subset _ index)).2 _ (known x index)
  exact ⟨fun k m => (good k m).2, fun k m => (good k m).1⟩

theorem bytes (safe : Level.Sound c as_) (known : Level.Known as_)
    (count : as_.length ≤ 65536 + 2^32) : (parts as_).size c < 2^64 := by
  have len : (parts as_).keys.length ≤ 65536 + 2^32 := by
    unfold parts
    rw [List.length_map, List.length_dropLast]
    exact Nat.le_trans (Nat.sub_le _ _) count
  exact Nat.lt_of_le_of_lt (BuilderLimit.branch_le c (keys safe known).1 len)
    (by decide)

theorem fit (safe : Level.Sound c as_) (known : Level.Known as_) (ne : as_ ≠ [])
    (count : as_.length ≤ 65536) : Parts.Fits c (parts as_) := by
  let ⟨size, width⟩ := keys safe known
  have lo : 1 ≤ as_.length := List.length_pos_iff.mpr ne
  refine ⟨?_, ?_, ?_, width, size⟩
  · change (as_.map _).length = (as_.dropLast.map Arm.key).length + 1
    rw [List.length_map, List.length_map, List.length_dropLast,
      Nat.sub_add_cancel lo]
  · change (as_.dropLast.map Arm.key).length ≤ 65535
    rw [List.length_map, List.length_dropLast]
    exact Nat.sub_le_sub_right count 1
  intro q m
  obtain ⟨x, atX, rfl⟩ := Level.origin m
  obtain ⟨y, pos, rfl⟩ := Level.origin atX
  exact (safe y pos).1

theorem output (h : w.Inputs d s) (valid : w.p.Valid) (ok : Bounded w w.selected)
    (leaves : Leaves w d s) (safe : Level.Sound w.c (w.leaves.map stem)) :
    Output w d := by
  have range := ok.1.1
  have size := length range w.leaves
  have count : w.nodes.length ≤ 65536 + 2^32 := by
    unfold Work.nodes
    rw [size]
    exact Nat.add_le_add (Nat.le_trans (Nat.sub_le _ _) (Repack.smallCount valid))
      (Nat.le_trans leaves.2.2.1 ok.2.1)
  have done := formed valid range safe
  have endAt : w.selected.lo + w.selected.width ≤ w.p.n := by
    rw [Band.width, Nat.add_sub_of_le (Nat.le_of_lt range.1)]
    exact range.2
  exact ⟨valid, reads valid, Driver.positions _, oldIds h endAt, size, count,
    done.1, done.2, bytes done.1 done.2 count⟩

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {z : Band} {p : Parent} {n i j lo hi count : Nat} {es : List Event}
  {ys : List Entry} {rs : List Splice.Child} {as_ : List Arm}

theorem one (x : Arm) (id : Nat) (key : id = Site.pushSlice ∨ id = Site.pushBorrowed)
    (len : j+1+as_.length = count) (tail : Filled es as_) :
    Filled (pushChild (x.p, x.sum) :: (keyCall id j count x.key ++ es))
      (x :: as_) := by
  unfold keyCall
  cases as_ with
  | nil =>
    have stop : ¬j+1 < count := Nat.not_lt_of_ge (Nat.le_of_eq len.symm)
    rw [ite_eq_right stop]
    exact .child _ tail
  | cons y ys =>
    have more : j+1 < count :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ ys.length))
        (Nat.le_of_eq len)
    rw [ite_eq_left more]
    exact .child _ (.key id x.key key tail)

theorem reuse (p : Parent) (len : j+n+as_.length = count) (tail : Filled es as_) :
    Filled (oldPush p count i j n ++ es) (Repack.keepNodes p i n ++ as_) := by
  induction n generalizing i j with
  | zero => exact tail
  | succ n ih =>
    have left : j+1+n+as_.length = count := by
      rw [Nat.add_right_comm j 1]; exact len
    rw [Repack.keepNodes, List.cons_append, oldPush, List.append_assoc,
      List.cons_append, List.cons_append, List.append_assoc]
    refine .read p i (one (Repack.original p i) Site.pushSlice (.inl rfl) ?_
      (ih (i := i+1) left))
    rw [List.length_append, Repack.keepCount, ← Nat.add_assoc, left]

theorem newly (len : j+rs.length+as_.length = count) (tail : Filled es as_) :
    Filled (fresh count j rs ++ es) (rs.map stem ++ as_) := by
  induction rs generalizing j with
  | nil => exact tail
  | cons x rs ih =>
    have left : j+1+rs.length+as_.length = count := by
      rw [Nat.add_right_comm j 1]; exact len
    rw [List.map_cons, List.cons_append, fresh, List.cons_append, List.append_assoc]
    refine one (stem x) Site.pushBorrowed (.inr rfl) ?_ (ih left)
    rw [List.length_append, List.length_map, ← Nat.add_assoc, left]

theorem feed (range : z.Inside p) (rs : List Splice.Child) : Feed z p rs := by
  have len := sum range rs
  have last := reuse (es := []) (as_ := []) (i := z.hi) (n := z.remaining p)
    (j := z.lo + rs.length) (count := z.total p rs) p len Pushed.done
  rw [List.append_nil, List.append_nil] at last
  have mid := newly (rs := rs) (j := z.lo) (count := z.total p rs)
    (by rw [Repack.keepCount]; exact len) last
  unfold Feed Band.arms
  rw [List.append_assoc]
  refine reuse p ?_ mid
  rw [Nat.zero_add, List.length_append, List.length_map, Repack.keepCount,
    ← Nat.add_assoc, len]

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {p : Parent} {d : Directory} {s : Store} {c : Config}
  {xs : List Entry} {out : Data} {ts : List Driver.Hop}

theorem ran (h : w.Inputs d s) (bounds : Bounded w w.selected)
    (ok : Output w d) (tag : Driver.Returned out) (zero : w.nodes = [] → out = gone) :
    w.Executed out := by
  let ⟨valid, _, _, _, len, higher, _⟩ := ok
  have small : w.selected.total w.p w.leaves < 2^64 := by
    rw [← len]; exact Nat.lt_of_le_of_lt higher (by decide)
  apply start h valid
  refine replacement h valid bounds.1.1 small ?_ tag
  intro eq
  exact zero (List.length_eq_zero_iff.mp (len.trans eq))

theorem held (h : w.Inputs d s) (ok : Output w d) :
    SpliceRun.Held d w.retire := by
  intro q mem
  cases mem with
  | head => exact ⟨_, h.valid.2.2.2.1⟩
  | tail _ m =>
    obtain ⟨xs, found⟩ := ok.2.2.2.1.2 _ m
    exact ⟨.leaf xs, found⟩

theorem applyLog {log : List Request} (pages : PageLog.Law)
    (h : w.Inputs d s) (ok : Output w d) (action : w.Executed out)
    (ready : Prepared w.c d log)
    (stay : ∀ p node, d p = some node → Untouched log p) :
    w.Applied d s out log := by
  let ⟨support, free, base, _⟩ := h.valid
  refine ⟨action, verified pages support free base ready, ?_, ?_⟩
  · intro q m
    obtain ⟨node, found⟩ := held h ok q m
    exact stay q node found
  intro distinct ts checked safe
  have after : SpliceRun.Held (final (final d log) ts) w.retire := by
    intro q m
    obtain ⟨node, found⟩ := held h ok q m
    exact ⟨node, (SpliceRun.preserved (safe q m)).trans
      ((SpliceRun.preserved (stay q node found)).trans found)⟩
  exact verified pages support free base (SpliceRun.combine ready
    (SpliceRun.combine checked (SpliceRun.retiring after distinct)))

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {d : Directory} {c : Config}

theorem lower (c : Config) (ks : List Bytes) :
    ks.length ≤ BranchBuild.size c.keyWidth ks :=
  Nat.le_trans (Nat.le_succ _) (Nat.le_trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 24))
    (Nat.le_trans (Nat.le_add_left _ 8)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

theorem counts (h : Output w d) : w.Counts := by
  let b := parts w.nodes
  let ⟨_, _, _, _, _, _, _, _, bound⟩ := h
  have le := lower w.c b.keys
  have small := Nat.lt_of_le_of_lt le bound
  have len : b.keys.length = w.nodes.length - 1 := by
    change (w.nodes.dropLast.map Arm.key).length = _
    rw [List.length_map, List.length_dropLast]
  have check := Narrow.branchCountChecks.2 b.keys.length small
  have big : 65536 < w.nodes.length →
      b.keys ≠ [] ∧ Narrow.branchCount.Panics b.keys.length ∧
      (w.c.pageSize ≤ 4096 → Nat.div w.c.pageSize 3 ≤ b.size w.c) := by
    intro many
    have large : 65536 ≤ b.keys.length := by
      rw [len]; exact Nat.sub_le_sub_right many 1
    have pos := Nat.lt_of_lt_of_le (by decide : 0 < 65536) large
    refine ⟨List.length_pos_iff.mp pos, check.2.2 large, ?_⟩
    intro bound
    exact Nat.le_trans (Nat.div_le_self _ 3) (Nat.le_trans bound
      (Nat.le_trans (by decide : 4096 ≤ 65536) (Nat.le_trans large le)))
  refine ⟨fun ne => Narrow.branch w.c b.keys ne small bound, big, ?_⟩
  intro prod pass
  apply Nat.le_of_not_lt
  intro more
  have large : 65536 ≤ b.keys.length := by
    rw [len]; exact Nat.sub_le_sub_right more 1
  have multi := Nat.lt_of_lt_of_le (by decide : 1 < 65536) large
  have oversized := Nat.lt_of_le_of_lt prod
    (Nat.lt_of_lt_of_le (by decide : 4096 < 65536) (Nat.le_trans large le))
  exact Narrow.denied (big more).2.1 (pass multi oversized _ (.head _))

end TreeFlow.Window

namespace TreeFlow.Window
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow BuilderBudget
open Splice (Arm)
open SpliceRun (stem)

variable {w : Work} {p : Parent} {d : Directory} {s : Store} {c : Config}
  {out : Data}

theorem outcomes (pages : PageLog.Law) (h : w.Inputs d s)
    (bounds : Bounded w w.selected) (ok : Output w d) (leaves : Leaves w d s)
    (funded : Packing.Grants w.c w.grants d 0 w.plan) : w.Outcomes d s := by
  let b := parts w.nodes
  have write := leaves.2.2.2
  have stay : ∀ p node, d p = some node → Untouched w.requests p :=
    fun _ _ found => SpliceRun.freshLeaves found funded
  have result := fun (v : Data) (tag : Driver.Returned v)
      (zero : w.nodes = [] → v = gone) =>
    applyLog pages h ok (ran h bounds ok tag zero) write.1 stay
  refine ⟨fun _ => result gone ⟨1, [], rfl⟩ (fun _ => rfl), ?_⟩
  intro live few
  let ⟨_, _, _, _, _, _, sound, known, _⟩ := ok
  have good := fit sound known live few
  have complete := Repair.finalized pages w.c b h.valid.1 good
  refine ⟨complete, ?_, ?_, ?_⟩
  · intro empty
    obtain ⟨x, eq, call⟩ := complete.2.1 empty
    exact ⟨x, eq, call, result _ ⟨4, _, rfl⟩ (fun nil => False.elim (live nil))⟩
  · intro small
    exact ⟨(complete.2.2 small.1).2.1 small,
      result _ ⟨3, _, rfl⟩ (fun nil => False.elim (live nil))⟩
  intro has big g grant
  refine ⟨(complete.2.2 has).2.2.1 big g.p, ?_⟩
  obtain ⟨db, step⟩ := SpliceRun.next write
  have packed := (complete.2.2 has).2.2.2 _ db g step.2.2.2 step.2.2.1 grant
  have call := ran (out := subtree g.p) h bounds ok ⟨0, _, rfl⟩
    (fun nil => False.elim (live nil))
  refine applyLog pages h ok call (SpliceRun.combine write.1 packed.1.1) ?_
  intro q node found
  have unchanged := stay q node found
  refine SpliceRun.untouched unchanged ?_
  intro r m
  cases List.eq_of_mem_singleton m
  exact different grant.1.1 ((SpliceRun.preserved unchanged).trans found)

theorem law (pages : PageLog.Law) (greedy : Packing.GreedyLaw)
    (replace : Packing.ReplacementLaw) : Law := by
  intro w d s h
  have valid := Repair.valid pages h.valid
  have safe := bounded h valid (selected h)
  refine ⟨sources h pages, bounded h valid (initial h), safe, ?_⟩
  intro grants
  let ⟨leaves, sound⟩ := build h safe greedy replace grants
  have ok := output h valid safe leaves sound
  exact ⟨leaves, ok, feed safe.1.1 _, counts ok, outcomes pages h safe ok leaves grants⟩

end TreeFlow.Window
