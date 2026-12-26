-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BulkScanSpec
import BulkBounds
import BulkMovesSpec

namespace EraseRoute.Bulk.Args
open Spec Dispatch LeafErase EraseMir

-- Three indexed reads share a block shape. The first assignment
-- selects a slice and the second looks up one element. Factor out the
-- lookup to use the length and contents of the two collected vectors.
def withItem (pc : Nat) (s : Regs) (slot : Nat) (item : Option Data) : Block := do
  let block ← body_16.basicBlocks[pc]?
  let t ← statements s (block.statements.take 1)
  let u ← (do
    let v ← item.bind some
    statements (put t slot (some v)) (block.statements.drop 2))
  finish u block.terminator

def pending (a : Args) (pre : List Removal) (i : Nat) :=
  [(1, a.m), (2, .word a.pointer), (3, a.record), (4, .word pre.length),
    (5, .word (total Removal.key pre)), (6, .word (total Removal.value pre)),
    (11, .range (i + 1) a.n), (19, .word i)]

def lookup (a : Args) (pre : List Removal) (i : Nat) :=
  pack ((27, Data.word pre.length) :: a.pending pre i)

theorem item {a : Args} {pre ds : List Removal} {d : Removal}
    (split : a.ds = pre ++ d :: ds) (f : Removal → Data) :
    (a.ds.map f)[pre.length]? = some (f d) := by
  rw [split, List.getElem?_map, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem found {a : Args} {pre ds : List Removal} {d : Removal}
    (split : a.ds = pre ++ d :: ds) (i : Nat) :
    step body_16 9 (a.lookup pre i) =
      withItem 9 (a.lookup pre i) 26 (some (index d)) := by
  rw [← item split index]
  rfl

def keyState (a : Args) (pre : List Removal) (i : Nat) :=
  pack ((35, Data.word pre.length) :: a.pending pre i)

def valState (a : Args) (pre : List Removal) (d : Removal) (i : Nat) :=
  pack [(42, Data.word pre.length), (1, a.m), (2, .word a.pointer), (3, a.record),
    (4, .word pre.length), (5, .word (total Removal.key pre + d.key.len)),
    (6, .word (total Removal.value pre)), (11, .range (i + 1) a.n)]

theorem keyFound {a : Args} {pre ds : List Removal} {d : Removal}
    (split : a.ds = pre ++ d :: ds) (i : Nat) :
    step body_16 11 (a.keyState pre i) =
      withItem 11 (a.keyState pre i) 34 (some (key d)) := by
  rw [← item split key]
  rfl

theorem valFound {a : Args} {pre ds : List Removal} {d : Removal}
    (split : a.ds = pre ++ d :: ds) (i : Nat) :
    step body_16 14 (a.valState pre d i) =
      withItem 14 (a.valState pre d i) 41 (some (val d)) := by
  rw [← item split val]
  rfl

def point (a : Args) (pre : List Removal) (i : Nat) :=
  pack [(1, a.m), (2, .word a.pointer), (3, a.record), (4, .word pre.length),
    (5, .word (total Removal.key pre)), (6, .word (total Removal.value pre)),
    (11, .range i a.n)]

theorem removed {a : Args} (ok : Bounds a) {pre ds : List Removal} {d : Removal}
    (split : a.ds = pre ++ d :: ds) (i : Nat) (eq : d.index = i)
    (es : List Dispatch.Event)
    (rest : Run body_16 Dispatch.unit 2 (a.point (pre ++ [d]) (i + 1)) es) :
    Run body_16 Dispatch.unit 9 (a.lookup pre i) es := by
  have lt : pre.length < a.ds.length := by
    rw [split, List.length_append, List.length_cons]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have next := Nat.not_le_of_gt (Nat.lt_of_le_of_lt lt (Nat.lt_trans ok.someLeft ok.limit))
  have keyFits : pre.length < (a.ds.map key).length := by
    rw [List.length_map]
    exact lt
  have valFits : pre.length < (a.ds.map val).length := by
    rw [List.length_map]
    exact lt
  have more : a.ds = pre ++ [d] ++ ds := by
    rw [List.append_assoc]
    exact split
  let ⟨ks, vs, _⟩ := ok.safe.prefix_bound more
  rw [total_append] at ks vs
  have fit := Nat.lt_trans ok.fit (by decide : 2 ^ 63 < 2 ^ 64)
  have keys : ¬2 ^ 64 ≤ total Removal.key pre + d.key.len :=
    Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_trans ks
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) fit)
  have vals : ¬2 ^ 64 ≤ total Removal.value pre + d.value.len :=
    Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_trans vs (Nat.le_add_left _ _)) fit)
  refine .yes (found split i) eq (.check rfl keyFits ?_)
  refine .trim [35, 1, 2, 3, 4, 5, 6, 11, 19] ?_
  refine .jump (keyFound split i) (.check rfl keys (.check rfl valFits ?_))
  refine .trim [42, 1, 2, 3, 4, 5, 6, 11] ?_
  refine .jump (valFound split i) (.check rfl vals (.check rfl next (.jump rfl ?_)))
  unfold point at rest
  rw [List.length_append, total_append, total_append] at rest
  exact .trim [1, 2, 3, 4, 5, 6, 11] rest

def dk (a : Args) (pre : List Removal) := a.pointer + total Removal.key pre

def dv (a : Args) (pre : List Removal) :=
  a.pointer + total Removal.key a.ds + total Removal.value pre

def calls (a : Args) (pre : List Removal) (i : Nat) :=
  a.callIf true i (a.dk pre) ++ a.callIf false i (a.dv pre)

theorem deltas {a : Args} (ok : Bounds a) {pre ds : List Removal}
    (split : a.ds = pre ++ ds) :
    a.dk pre < 2 ^ 63 ∧ a.dv pre < 2 ^ 63 := by
  let ⟨ks, vs, _⟩ := ok.safe.prefix_bound split
  exact ⟨Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.add_le_add_left ks _) (Nat.le_add_right _ _)) ok.fit,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left vs _) ok.fit⟩

theorem keepValue (a : Args) (pre : List Removal) (i : Nat)
    (fit : a.dv pre < 2 ^ 63) (es : List Dispatch.Event)
    (rest : Run body_16 Dispatch.unit 2 (a.point pre (i + 1)) es) :
    Run body_16 Dispatch.unit 29 (pack (a.pending pre i))
      (a.callIf false i (a.dv pre) ++ es) := by
  have limit := Nat.lt_trans fit (by decide : 2 ^ 63 < 2 ^ 64)
  have base := Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit)
  have sum := Nat.not_le_of_gt limit
  cases a with
  | mk c page n used ds =>
    cases c with
    | mk size kw vw lt =>
      cases vw with
      | some _ =>
        exact .jump rfl (.jump rfl (.jump rfl (.jump rfl
          (.trim [1, 2, 3, 4, 5, 6, 11] rest))))
      | none =>
        refine .jump rfl (.jump rfl (.check rfl base (.check rfl sum ?_)))
        refine .check rfl fit (.jump rfl (.check rfl (notMin _) (.call rfl ?_)))
        exact .jump rfl (.jump rfl (.trim [1, 2, 3, 4, 5, 6, 11] rest))

theorem survivor {a : Args} (ok : Bounds a) {pre ds : List Removal}
    (split : a.ds = pre ++ ds) (i : Nat) (es : List Dispatch.Event)
    (rest : Run body_16 Dispatch.unit 2 (a.point pre (i + 1)) es) :
    Run body_16 Dispatch.unit 20 (pack (a.pending pre i))
      (a.calls pre i ++ es) := by
  let ⟨fit, value⟩ := deltas ok split
  have next := a.keepValue pre i value es rest
  have sum := Nat.not_le_of_gt (Nat.lt_trans fit (by decide : 2 ^ 63 < 2 ^ 64))
  unfold calls
  rw [List.append_assoc]
  cases a with
  | mk c page n used ds =>
    cases c with
    | mk size kw vw lt =>
      cases kw with
      | some _ =>
        exact .jump rfl (.jump rfl (.jump rfl (.trim [1, 2, 3, 4, 5, 6, 11, 19] next)))
      | none =>
        refine .jump rfl (.jump rfl (.check rfl sum (.check rfl fit ?_)))
        refine .jump rfl (.check rfl (notMin _) (.call rfl (.jump rfl ?_)))
        exact .trim [1, 2, 3, 4, 5, 6, 11, 19] next

theorem alignedIf (a : Args) (k : Bool) (i d : Nat) (hi : i < a.n)
    (fit : d < 2 ^ 63) {es ss} (rest : Aligned a.c a.n a.m es ss) :
    Aligned a.c a.n a.m (a.callIf k i d ++ es)
      (shifts (if k then a.c.keyWidth else a.c.valueWidth)
        (if k then 4 else a.vt) i d ++ ss) := by
  by_cases fixed : (if k then a.c.keyWidth else a.c.valueWidth).isSome
  · unfold callIf shifts
    rw [ite_eq_left fixed, ite_eq_left fixed]
    exact rest
  · unfold callIf
    rw [ite_eq_right fixed]
    exact .step hi fit rest

def Checking (a : Args) (pre ds : List Removal) (i n : Nat) :=
  let es := a.scanCalls n i ds (a.dk pre) (a.dv pre)
  Run body_16 Dispatch.unit 2 (a.point pre i) es ∧
  Aligned a.c a.n a.m es (adjustments a.c a.vt n i ds (a.dk pre) (a.dv pre))

theorem keep {a : Args} (ok : Bounds a) {pre ds : List Removal}
    (split : a.ds = pre ++ ds) (i n : Nat) (hi : i < a.n)
    (stay : nextRemoval i ds = none) (next : a.Checking pre ds (i + 1) n)
    (branch : ∀ es, Run body_16 Dispatch.unit 20 (pack (a.pending pre i)) es →
      Run body_16 Dispatch.unit 2 (a.point pre i) es) :
    a.Checking pre ds i (n + 1) := by
  unfold Checking
  dsimp only
  rw [scanCalls, adjustments, stay]
  refine ⟨branch _ (survivor ok split i _ next.1), ?_⟩
  let ⟨k, v⟩ := deltas ok split
  rw [List.append_assoc, List.append_assoc]
  exact alignedIf a true i _ hi k (alignedIf a false i _ hi v next.2)

theorem skipOne {a : Args} (ok : Bounds a) {pre ds : List Removal} {d : Removal}
    (split : a.ds = pre ++ d :: ds) (i n : Nat) (hi : i < a.n)
    (eq : d.index = i) (next : a.Checking (pre ++ [d]) ds (i + 1) n) :
    a.Checking pre (d :: ds) i (n + 1) := by
  have lt : pre.length < a.ids.length := by
    rw [indicesFit, split, List.length_append, List.length_cons]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have kd : a.dk pre + d.key.len = a.dk (pre ++ [d]) := by
    unfold dk
    rw [total_append, Nat.add_assoc]
    rfl
  have vd : a.dv pre + d.value.len = a.dv (pre ++ [d]) := by
    unfold dv
    rw [total_append, Nat.add_assoc]
    rfl
  unfold Checking
  dsimp only
  rw [scanCalls, adjustments, nextRemoval, ite_eq_left eq]
  dsimp only
  rw [kd, vd]
  refine ⟨?_, next.2⟩
  refine .more rfl hi (.jump rfl (.jump rfl (.yes rfl lt (.check rfl lt ?_))))
  exact .trim [27, 1, 2, 3, 4, 5, 6, 11, 19] (removed ok split i eq _ next.1)

theorem scanAll {a : Args} (ok : Bounds a) (n i : Nat) (endPos : i + n = a.n)
    (pre ds : List Removal) (split : a.ds = pre ++ ds) : a.Checking pre ds i n := by
  induction n generalizing i pre ds with
  | zero =>
    have stop := Nat.le_of_eq endPos.symm
    refine ⟨.stop rfl stop (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl)))), .done⟩
  | succ n ih =>
    have hi : i < a.n := by
      rw [← endPos]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have eq : i + 1 + n = a.n := by
      rw [Nat.add_right_comm]
      exact endPos
    cases ds with
    | nil =>
      have endList : ¬pre.length < a.ids.length := by
        rw [indicesFit, split, List.append_nil]
        exact Nat.lt_irrefl _
      refine keep ok split i n hi rfl (ih _ eq pre [] split) ?_
      intro es cont
      refine .more rfl hi (.jump rfl (.jump rfl (.no rfl endList (.jump rfl ?_))))
      exact .trim [1, 2, 3, 4, 5, 6, 11, 19] cont
    | cons d ds =>
      by_cases hit : d.index = i
      · refine skipOne ok split i n hi hit (ih _ eq _ ds ?_)
        rw [List.append_assoc]
        exact split
      · have miss : nextRemoval i (d :: ds) = none := by
          rw [nextRemoval, ite_eq_right hit]
        have lt : pre.length < a.ids.length := by
          rw [indicesFit, split, List.length_append, List.length_cons]
          exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
        refine keep ok split i n hi miss (ih _ eq pre _ split) ?_
        intro es cont
        refine .more rfl hi (.jump rfl (.jump rfl (.yes rfl lt (.check rfl lt ?_))))
        refine .trim [27, 1, 2, 3, 4, 5, 6, 11, 19] ?_
        exact .no (found split i) hit (.jump rfl (.trim [1, 2, 3, 4, 5, 6, 11, 19] cont))

theorem patched : OnSelection Patched := by
  intro c s p xs page ids h hp small legal pos left
  have ok := bound c s p xs page ids h hp small legal pos left
  have run := scanAll ok xs.length 0 (Nat.zero_add _) [] _ rfl
  exact ⟨.jump rfl (.jump rfl (.trim [1, 2, 3, 4, 5, 6, 11] run.1)), run.2⟩

end EraseRoute.Bulk.Args
