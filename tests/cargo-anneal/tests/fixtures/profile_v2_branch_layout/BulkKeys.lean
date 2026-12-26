-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BulkBounds
import BulkMovesSpec

namespace EraseRoute.Bulk.Args
open Spec Dispatch LeafErase

def cursor (a : Args) (pre rest : List Removal) :=
  pack [(1, a.m), (2, .vector a.ids), (10, a.rd),
    (41, .buffer a.ids.length (pre.map key)),
    (44, .buffer a.ids.length (pre.map val)),
    (47, .word (total Removal.key pre)), (48, .word (total Removal.value pre)),
    (52, .vector (rest.map index))]

theorem scan (a : Args) (ok : Bounds a) (pre rest : List Removal)
    (split : a.ds = pre ++ rest) :
    Run EraseMir.body_1 Dispatch.unit 23 (a.cursor pre rest) (a.collect rest) := by
  induction rest generalizing pre with
  | nil =>
    rw [List.append_nil] at split
    subst pre
    refine .jump rfl (.jump rfl (.call rfl (.call rfl ?_)))
    refine .jump rfl (.jump rfl (.call rfl (.jump rfl ?_)))
    exact .jump rfl (.done rfl rfl)
  | cons d rest ih =>
    have room : pre.length < a.ids.length := by
      rw [indicesFit, split, List.length_append, List.length_cons]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have more : a.ds = pre ++ [d] ++ rest := by
      rw [List.append_assoc]
      exact split
    let ⟨ks, vs, _⟩ := ok.safe.prefix_bound more
    rw [total_append] at ks vs
    have fit := Nat.lt_trans ok.fit (by decide : 2 ^ 63 < 2 ^ 64)
    have keys : ¬2 ^ 64 ≤ total Removal.key pre + d.key.len :=
      Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_trans ks
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) fit)
    have vals : ¬2 ^ 64 ≤ total Removal.value pre + d.value.len :=
      Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_trans vs
        (Nat.le_add_left _ _)) fit)
    have keySpace : (pre.map key).length < a.ids.length := by
      rw [List.length_map]
      exact room
    have valSpace : (pre.map val).length < a.ids.length := by
      rw [List.length_map]
      exact room
    refine .jump rfl (.jump rfl (.call rfl (.jump rfl ?_)))
    refine .jump rfl (.check rfl keys (.jump rfl (.check rfl vals ?_)))
    refine .check rfl keySpace (.check rfl valSpace (.jump rfl ?_))
    have next := ih (pre ++ [d]) more
    unfold cursor at next
    rw [List.map_append, List.map_append, total_append, total_append] at next
    exact .trim [1, 2, 10, 41, 44, 47, 48, 52] next

theorem collectAll (a : Args) (ok : Bounds a) : Collected a := by
  let ⟨i, last, hi⟩ := ok.last
  have pos : a.ids.length ≠ 0 := by
    rw [indicesFit]
    exact Nat.ne_of_gt ok.has
  have left : a.ids.length < a.n := by
    rw [indicesFit]
    exact ok.someLeft
  refine ⟨ok.pairs, ?_⟩
  refine .call rfl (.jump rfl (.no rfl pos (.jump rfl ?_)))
  refine .windows rfl (.jump rfl (.last rfl last (.jump rfl ?_)))
  refine .call rfl (.yes rfl hi (.jump rfl (.call rfl (.yes rfl left ?_))))
  refine .trim [1, 2, 10] ?_
  change Run _ _ 16 (pack [(1, a.m), (2, .vector a.ids), (10, a.rd)]) _
  refine .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl ?_)))))
  exact .trim [1, 2, 10, 41, 44, 47, 48, 52] (scan a ok [] a.ds rfl)

theorem collected : OnSelection Collected :=
  fun c s p xs page ids h hp small legal pos left =>
    collectAll _ (bound c s p xs page ids h hp small legal pos left)

def payload (a : Args) (src dst : Nat) :=
  [(1, a.m), (2, a.record), (85, Data.word (a.n - a.ds.length)),
    (103, .word src), (104, .word dst)]

theorem values (a : Args) (ds : List Removal) (src dst : Nat) :
    a.Sweep 84 (pack ((197, Data.vector (ds.map val)) :: a.payload src dst))
      src dst (ds.map Removal.value) := by
  induction ds generalizing src dst with
  | nil =>
    refine .jump rfl (.jump rfl (.cursors rfl (.jump rfl (.jump rfl (.cut ?_)))))
    exact ⟨rfl, _, _, rfl, rfl, rfl⟩
  | cons d ds ih =>
    refine .jump rfl (.jump rfl (.jump rfl (.cursors rfl (.jump rfl ?_))))
    exact .trim [197, 1, 2, 85, 103, 104] (ih _ _)

theorem keys (a : Args) (ds : List Removal) (src dst : Nat) :
    a.Sweep 77 (pack ((178, Data.vector (ds.map key)) :: a.payload src dst))
      src dst (ds.map Removal.key ++ a.ds.map Removal.value) := by
  induction ds generalizing src dst with
  | nil =>
    refine .jump rfl (.jump rfl (.jump rfl (.jump rfl ?_)))
    exact .trim [197, 1, 2, 85, 103, 104] (a.values a.ds src dst)
  | cons d ds ih =>
    refine .jump rfl (.jump rfl (.jump rfl (.cursors rfl (.jump rfl ?_))))
    exact .trim [178, 1, 2, 85, 103, 104] (ih _ _)

def data (a : Args) := a.ds.map Removal.key ++ a.ds.map Removal.value

theorem body (a : Args) (src dst : Nat) :
    a.Sweep 75 (pack (a.payload src dst)) src dst a.data := by
  refine .jump rfl (.jump rfl ?_)
  exact .trim [178, 1, 2, 85, 103, 104] (a.keys a.ds src dst)

def gap (w : Option Nat) (base : Nat) (d : Removal) : Span :=
  let start := slot w base d.index
  ⟨start, start + stride w⟩

theorem skip {w : Option Nat} (h : ¬stride w ≠ 0)
    (base : Nat) (ds : List Removal) : slots false w base ds = [] := by
  cases w with
  | none => exact False.elim (h (by decide : 4 ≠ 0))
  | some v => rfl

theorem table {w : Option Nat} (h : stride w ≠ 0)
    (base : Nat) (ds : List Removal) : slots false w base ds = ds.map (gap w base) := by
  cases w with
  | none => rfl
  | some v => exact False.elim (h rfl)

theorem slotFits (base : Nat) (hb : base ≤ 4 + 4 * 65536)
    (w : Option Nat) (d : Removal) (hi : d.index < 65536) :
    ¬2 ^ 64 ≤ stride w * d.index ∧
    ¬2 ^ 64 ≤ slot w base d.index ∧
    ¬2 ^ 64 ≤ slot w base d.index + stride w := by
  have hw := EraseCalc.strideBound w
  have p := Nat.mul_le_mul hw (Nat.le_of_lt hi)
  have loc := Nat.add_le_add hb p
  exact ⟨Nat.not_le_of_gt (Nat.lt_of_le_of_lt p (by decide)),
    Nat.not_le_of_gt (Nat.lt_of_le_of_lt loc (by decide)),
    Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.add_le_add loc hw) (by decide))⟩

theorem baseFit {a : Args} (ok : Bounds a) : a.vt ≤ 4 + 4 * 65536 :=
  Nat.add_le_add_left (Nat.mul_le_mul (EraseCalc.strideBound _)
    (Nat.le_of_lt ok.safe.2.1)) _

def valueCursor (a : Args) (ds : List Removal) (src dst : Nat) :=
  pack ((148, Data.vector (ds.map index)) :: (140, .word a.vt) ::
    (82, .word a.vw) :: a.payload src dst)

theorem valueSlots {a : Args} (ok : Bounds a) (ds : List Removal)
    (inPage : ∀ d, d ∈ ds → d ∈ a.ds) (src dst : Nat) :
    a.Sweep 66 (valueCursor a ds src dst) src dst
      (ds.map (gap a.c.valueWidth a.vt) ++ a.data) := by
  induction ds generalizing src dst with
  | nil =>
    refine .jump rfl (.jump rfl (.jump rfl ?_))
    exact .trim [1, 2, 85, 103, 104] (a.body _ _)
  | cons d ds ih =>
    have hi := Nat.lt_trans (ok.indices _ (inPage d (.head _))) ok.safe.2.1
    let ⟨mul, add, stop⟩ := slotFits _ (baseFit ok) a.c.valueWidth d hi
    refine .jump rfl (.jump rfl (.check rfl mul (.check rfl add ?_)))
    refine .check rfl stop (.cursors rfl (.jump rfl ?_))
    exact .trim [148, 140, 82, 1, 2, 85, 103, 104]
      (ih (fun e h => inPage e (.tail d h)) _ _)

def tail (a : Args) :=
  slots false a.c.valueWidth a.vt a.ds ++ a.data

def columns (a : Args) (src dst : Nat) :=
  (3, Data.vector a.ids) :: (79, .word a.kw) :: (82, .word a.vw) ::
    a.payload src dst

theorem valueTable {a : Args} (ok : Bounds a) (src dst : Nat) :
    a.Sweep 61 (pack (columns a src dst)) src dst a.tail := by
  unfold tail
  by_cases var : stride a.c.valueWidth ≠ 0
  · rw [table var]
    have prod := Nat.mul_le_mul (EraseCalc.strideBound a.c.keyWidth)
      (Nat.le_of_lt ok.safe.2.1)
    have mul := Nat.not_le_of_gt (Nat.lt_of_le_of_lt prod (by decide : 4 * 65536 < 2 ^ 64))
    have add := Nat.not_le_of_gt
      (Nat.lt_of_le_of_lt (baseFit ok) (by decide : 4 + 4 * 65536 < 2 ^ 64))
    refine .yes rfl var (.check rfl mul (.check rfl add (.jump rfl (.jump rfl ?_))))
    exact .trim [148, 140, 82, 1, 2, 85, 103, 104] (valueSlots ok _ (fun _ h => h) _ _)
  · rw [skip var]
    exact .no rfl var (.jump rfl (.trim [1, 2, 85, 103, 104] (a.body src dst)))

def keyCursor (a : Args) (ds : List Removal) (src dst : Nat) :=
  pack ((110, Data.vector (ds.map index)) :: columns a src dst)

theorem keySlots {a : Args} (ok : Bounds a) (ds : List Removal)
    (inPage : ∀ d, d ∈ ds → d ∈ a.ds) (src dst : Nat) :
    a.Sweep 51 (keyCursor a ds src dst) src dst
      (ds.map (gap a.c.keyWidth 4) ++ a.tail) := by
  induction ds generalizing src dst with
  | nil =>
    refine .jump rfl (.jump rfl (.jump rfl ?_))
    exact .trim [3, 79, 82, 1, 2, 85, 103, 104] (valueTable ok _ _)
  | cons d ds ih =>
    have hi := Nat.lt_trans (ok.indices _ (inPage d (.head _))) ok.safe.2.1
    let ⟨mul, add, stop⟩ := slotFits 4 (Nat.le_add_right _ _) a.c.keyWidth d hi
    refine .jump rfl (.jump rfl (.check rfl mul (.check rfl add ?_)))
    refine .check rfl stop (.cursors rfl (.jump rfl ?_))
    exact .trim [110, 3, 79, 82, 1, 2, 85, 103, 104]
      (ih (fun e h => inPage e (.tail d h)) _ _)

def initial (a : Args) :=
  pack [(1, a.m), (2, a.record), (3, .vector a.ids), (79, .word a.kw),
    (82, .word a.vw), (85, .word (a.n - a.ds.length))]

theorem keyTable {a : Args} (ok : Bounds a) :
    a.Sweep 48 a.initial 4 4 (holes false a.c a.n a.ds) := by
  unfold holes
  rw [List.append_assoc, List.append_assoc]
  by_cases var : stride a.c.keyWidth ≠ 0
  · rw [table var]
    refine .yes rfl var (.jump rfl (.jump rfl ?_))
    exact .trim [110, 3, 79, 82, 1, 2, 85, 103, 104]
      (keySlots ok _ (fun _ h => h) _ _)
  · rw [skip var]
    exact .no rfl var (.jump rfl
      (.trim [3, 79, 82, 1, 2, 85, 103, 104] (valueTable ok _ _)))

def widths (a : Args) :=
  pack [(1, a.m), (2, a.record), (3, .vector a.ids),
    (79, .word a.kw), (82, .word a.vw)]

theorem beginMoves {a : Args} (ok : Bounds a) :
    a.Reach 42 a.widths
      (a.shift :: moves a.page a.limit 4 4 (holes false a.c a.n a.ds)) := by
  have sub := Nat.not_lt_of_ge (Nat.le_of_lt ok.someLeft)
  have sum := Nat.not_le_of_gt
    (Nat.lt_of_le_of_lt (Nat.add_le_add (EraseCalc.strideBound a.c.keyWidth)
      (EraseCalc.strideBound a.c.valueWidth)) (by decide : 4 + 4 < 2 ^ 64))
  have fit : a.pointer < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) ok.fit
  have mul := Nat.not_le_of_gt (Nat.lt_trans fit (by decide : 2 ^ 63 < 2 ^ 64))
  have count := indicesFit a
  refine .jump rfl (.trim [1, 2, 3, 79, 82, 86, 87] ?_)
  change a.Reach 43 (pack [(1, a.m), (2, a.record), (3, .vector a.ids),
    (79, .word a.kw), (82, .word a.vw), (86, .word a.n), (87, .word a.ids.length)]) _
  rw [count]
  refine .check rfl sub (.check rfl sum (.jump rfl ?_))
  refine .trim [1, 2, 3, 79, 82, 85, 91, 95] ?_
  change a.Reach 46 (pack [(1, a.m), (2, a.record), (3, .vector a.ids),
    (79, .word a.kw), (82, .word a.vw), (85, .word (a.n - a.ds.length)),
    (91, .word (a.kw + a.vw)), (95, .word a.ids.length)]) _
  rw [count]
  exact .check rfl mul (.call rfl (.trim [1, 2, 3, 79, 82, 85] (keyTable ok)))

theorem removing (a : Args) (ok : Bounds a) : Removing a := by
  have next := beginMoves ok
  refine .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl ?_))))
  refine .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl ?_))))
  refine .trim [1, 2, 3] ?_
  change a.Reach 34 (pack [(1, a.m), (2, a.record), (3, .vector a.ids)]) _
  cases a with
  | mk c page n limit ds =>
    cases c with
    | mk size kw vw lt =>
      cases kw <;> cases vw <;>
        refine .jump rfl (.jump rfl (.jump rfl ?_))
      all_goals exact .jump rfl (.jump rfl (.jump rfl (.trim [1, 2, 3, 79, 82] next)))

theorem remove : OnSelection Removing :=
  fun c s p xs page ids h hp small legal pos left =>
    removing _ (bound c s p xs page ids h hp small legal pos left)

end EraseRoute.Bulk.Args
