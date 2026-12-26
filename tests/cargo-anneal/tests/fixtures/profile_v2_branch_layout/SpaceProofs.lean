-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpaceReplace
import LeafEditProofs

namespace Space
open Spec Trusted.MirAst Trusted.MirSemantics SpaceMir
open Anneal.MirWp TbTrace
open LeafSlice (putLive)

private def pc (h : Context) (bb : Nat) (t : StateTb) :=
  t.mem = h.state.mem ∧ t.memTags = h.state.memTags ∧
    ∃ f, t.frames = f :: h.state.frames ∧ f.frame.defId = 0 ∧
      f.frame.blockIdx = bb ∧ f.frame.stmtIdx = 0

private theorem goes {h : Context} {bb : Nat} {s : StateTb}
    (run : Chain (entryProgForBody program 0) tbProgramMeta
      (fun _ => False) (pc h bb) s) : Goes h s bb :=
  path run

theorem count (h : Context) (n : Nat) (small : n < 2 ^ 64) :
    if 65535 ≤ n then Segment h 0 (countStart h n) 5 3 0 (.bool false)
    else Goes h (countStart h n) 6 := by
  have test := SharedArith.ge small (by decide : 65535 < 2 ^ 64)
  cases Nat.lt_or_ge n 65535 with
  | inl ok =>
    rw [decide_eq_false (Nat.not_le_of_gt ok)] at test
    rw [ite_eq_right (Nat.not_le_of_gt ok)]
    apply goes
    refine steps 3 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedArith.binary rfl rfl test) rfl (putLive rfl rfl) rfl ?_
    refine steps 1 rfl ?_
    exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl⟩
  | inr full =>
    rw [decide_eq_true full] at test
    rw [ite_eq_left full]
    apply segment
    refine steps 3 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedArith.binary rfl rfl test) rfl (putLive rfl rfl) rfl ?_
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump]
    refine steps 1 rfl ?_
    exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem position (h : Context) (i n : Nat) (index : i < 2 ^ 64)
    (small : n < 2 ^ 64) :
    if i < n then Segment h 0 (positionStart h i n) 10 3 0 (.bool false)
    else Goes h (positionStart h i n) 11 := by
  have test := SharedArith.lt index small
  cases Nat.lt_or_ge i n with
  | inl earlier =>
    rw [decide_eq_true earlier] at test
    rw [ite_eq_left earlier]
    apply segment
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedArith.binary rfl rfl test) rfl (putLive rfl rfl) rfl ?_
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump]
    refine steps 1 rfl ?_
    exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩
  | inr last =>
    rw [decide_eq_false (Nat.not_lt_of_ge last)] at test
    rw [ite_eq_right (Nat.not_lt_of_ge last)]
    apply goes
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedArith.binary rfl rfl test) rfl (putLive rfl rfl) rfl ?_
    refine steps 1 rfl ?_
    exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl⟩

open Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec

theorem order (h : Context) (n : Nat) (valid : n ≤ 20) :
    Goes h (orderStart h n) (if 0 < n then 8 else 12) := by
  have bound : n < intWidthModulus .i8 := Nat.lt_of_le_of_lt valid (by decide)
  have bits : (BitVec.ofNat 128 n).toNat = n :=
    bv_toNat_ofNat_of_lt (Nat.lt_trans bound (by decide))
  have small : (BitVec.ofNat 128 n).toNat < intWidthModulus .i8 := by
    rw [bits]
    exact bound
  have test := gt_unsigned small (by decide :
    (BitVec.ofNat 128 0).toNat < intWidthModulus .i8)
  rw [bits] at test
  cases Nat.eq_zero_or_pos n with
  | inl zero =>
    rw [zero]
    apply goes
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump]
    refine steps 1 rfl ?_
    exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl⟩
  | inr pos =>
    rw [ite_eq_left pos]
    rw [decide_eq_true (show (BitVec.ofNat 128 0).toNat < n from pos)] at test
    apply goes
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (unsigned_ok small) (putLive rfl rfl) rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedArith.scalarBinary rfl rfl test) rfl (putLive rfl rfl) rfl ?_
    refine steps 1 rfl ?_
    exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl⟩

end Space

namespace Space
open Spec Trusted.MirAst Trusted.MirSemantics SpaceMir
open Anneal.MirWp TbTrace
open LeafSlice (putLive)

-- Isolate the capacity comparison from the preceding arithmetic. A
-- strict inequality here would reject an exact fit.
private theorem capacity {b : BasicBlock}
    (found : Trusted.MirSemantics.getElem? body_0.basicBlocks 37 = some b) :
    Trusted.MirSemantics.getElem? b.statements 9 = some (.assign ⟨0, []⟩
      (.binaryOp .le (.move ⟨64, []⟩) (.move ⟨65, []⟩))) := by
  have code :
      (Trusted.MirSemantics.getElem? body_0.basicBlocks 37).bind
        (fun block => Trusted.MirSemantics.getElem? block.statements 9) =
      some (.assign ⟨0, []⟩
      (.binaryOp .le (.move ⟨64, []⟩) (.move ⟨65, []⟩))) := rfl
  rw [found] at code
  exact code

private theorem insertAux (h : Context) (used free delta : Nat)
    (hu : used < 2 ^ 64) (hf : free < 2 ^ 64) (hd : delta < 2 ^ 64)
    (fit : used + delta < 2 ^ 64)
    (above : Bool) (test : evalBinOp .gt (wide (used + delta))
      (wide 4294967295) = .ok (.bool above)) :
    let answer := !above && decide (delta ≤ free)
    Segment h 0 (insertStart h used free delta)
      (if above then 36 else 37) (if above then 3 else 10) 0 (.bool answer) := by
  apply segment
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (GuardWide.cast hu rfl) (GuardWide.ok hu) (putLive rfl rfl) rfl ?_
  refine steps 3 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (SharedArith.word_ok hd) (putLive rfl rfl) rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (GuardWide.cast hd rfl) (GuardWide.ok hd) (putLive rfl rfl) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.scalarBinary rfl rfl (GuardWide.add hu hd fit))
    (GuardWide.pair_ok fit) (putLive rfl rfl) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (GuardWide.ok fit) (putLive rfl rfl) rfl ?_
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.scalarBinary rfl rfl test) rfl (putLive rfl rfl) rfl ?_
  cases above with
  | true =>
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump]
    refine steps 1 rfl ?_
    exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump]
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump]
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (SharedArith.word_ok hd) (putLive rfl rfl) rfl ?_
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (SharedArith.word_ok hf) (putLive rfl rfl) rfl ?_
    refine TbTrace.assign rfl rfl rfl (capacity rfl) rfl
      (SharedArith.binary rfl rfl (SharedArith.le hd hf))
      rfl (putLive rfl rfl) rfl ?_
    exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem insertCheck (h : Context) (used free delta : Nat)
    (hu : used < 2 ^ 64) (hf : free < 2 ^ 64) (hd : delta < 2 ^ 64)
    (fit : used + delta < 2 ^ 64) :
    let above := decide (4294967295 < used + delta)
    let answer := !above && decide (delta ≤ free)
    Segment h 0 (insertStart h used free delta)
      (if above then 36 else 37) (if above then 3 else 10) 0 (.bool answer) :=
  insertAux h used free delta hu hf hd fit _
    (GuardWide.gt fit (by decide : 4294967295 < intWidthModulus .i64))

theorem remaining (h : Context) (insert : Bool) (cap used : Nat)
    (hc : cap < 2 ^ 64) (hu : used < 2 ^ 64) (le : used ≤ cap) :
    Remaining h insert cap used := by
  have fit : cap - used < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hc
  cases insert
  all_goals
    apply segment
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedArith.binary rfl rfl (SharedArith.sub hc hu le))
      (SharedArith.pair_ok fit) (putLive rfl rfl) rfl ?_
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (SharedArith.word_ok fit) (putLive rfl rfl) rfl ?_
    exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem growth (h : Context) (k v : Nat) (hk : k < 2 ^ 64) (hv : v < 2 ^ 64)
    (fit : k + v < 2 ^ 64) :
    Segment h 0 (growthStart h k v) 20 1 37 (word (k + v)) := by
  apply segment
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.binary rfl rfl (SharedArith.add hk hv fit))
    (SharedArith.pair_ok fit) (putLive rfl rfl) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (SharedArith.word_ok fit) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem slot (h : Context) (key : Bool) (w : Option Nat) (n : Nat)
    (small : n < 2 ^ 64) (bound : n + 4 < 2 ^ 64) :
    Slot h key w n := by
  cases w with
  | some fixed =>
    cases key
    all_goals
      apply segment
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump]
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump]
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump]
      refine steps 1 rfl ?_
      exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    cases key
    all_goals
      apply segment
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump]
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump]
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump]
      refine steps 1 rfl ?_
      refine TbTrace.assign rfl rfl rfl rfl rfl
        (SharedArith.binary rfl rfl (SharedArith.add small (by decide) bound))
        (SharedArith.pair_ok bound) (putLive rfl rfl) rfl ?_
      refine steps 1 rfl ?_
      refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
        (SharedArith.word_ok bound) (putLive rfl rfl) rfl ?_
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump]
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump]
      refine steps 1 rfl ?_
      exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

end Space

namespace Space
open Spec

private theorem fits32 (n : Nat) :
    (!decide (4294967295 < n)) = true ↔ n < 4294967296 := by
  cases Nat.lt_or_ge n 4294967296 with
  | inl fits =>
    have small : n ≤ 4294967295 := Nat.le_of_lt_succ fits
    rw [decide_eq_false (Nat.not_lt_of_ge small)]
    exact ⟨fun _ => fits, fun _ => rfl⟩
  | inr large =>
    rw [decide_eq_true (show 4294967295 < n from large)]
    exact ⟨(fun h => nomatch h), fun h => False.elim (Nat.not_lt_of_ge large h)⟩

private theorem allowed (order n i : Nat) :
    (!decide (0 < order) || decide (n ≤ i)) = true ↔
      (0 < order → n ≤ i) := by
  cases Nat.eq_zero_or_pos order with
  | inl zero =>
    subst order
    exact ⟨fun _ h => False.elim (Nat.lt_irrefl 0 h), fun _ => rfl⟩
  | inr pos =>
    rw [decide_eq_true (show 0 < order from pos)]
    change decide (n ≤ i) = true ↔ _
    exact ⟨fun h _ => of_decide_eq_true h, fun h => decide_eq_true (h pos)⟩

private theorem wordBound {n : Nat} (h : n < 2 ^ 63) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem slotBound (w : Option Nat) : offsetBytes 1 w.isSome ≤ 4 := by
  cases w with
  | none => decide
  | some _ => exact Nat.zero_le _

theorem insert : InsertLaw := by
  intro c s p xs page i k v valid saved index small limit n used free pair
    delta above answer early
  let ⟨pairs, endPos, room, _⟩ := LeafEdit.positions valid saved
  have countFit : n < 2 ^ 64 := by
    rw [show n = xs.length from pairs]
    exact Nat.lt_trans valid.2.1 (by decide)
  have indexFit := Nat.lt_of_le_of_lt index
    (Nat.lt_trans valid.2.1 (by decide : 65536 < 2 ^ 64))
  have cap : used ≤ page.length := Nat.le_trans (Nat.le_of_eq endPos) room
  have bytes := Nat.lt_of_le_of_lt cap small
  have growthFit : pair + 8 < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right limit 8) (by decide)
  have pairFit := wordBound (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) growthFit)
  have key := slotBound c.keyWidth
  have both := Nat.add_le_add key (slotBound c.valueWidth)
  have before := Nat.lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.le_trans key (by decide : 4 ≤ 8)) pair) (wordBound growthFit)
  have fit : delta < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left both _) growthFit
  let ⟨_, _, _, _, _, _, good, _⟩ := valid
  constructor
  · unfold early answer above LeafEdit.sufficientInsert
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      fits32, allowed, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  · intro h
    refine ⟨⟨count h n countFit, order h p.order good.2.1,
      position h i n indexFit countFit⟩, remaining h true _ _
      (wordBound small) (wordBound bytes) cap, growth h _ _ ?_ ?_ pairFit,
      slot h true _ _ pairFit ?_, slot h false _ _ before ?_,
      insertCheck h _ _ _ (wordBound bytes) (wordBound
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small)) (wordBound fit)
        (Nat.add_lt_add bytes fit)⟩
    · exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) pairFit
    · exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) pairFit
    · exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (by decide : 4 ≤ 8) _) (wordBound growthFit)
    · rw [Nat.add_assoc]
      exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.add_le_add_right key 4) _) (wordBound growthFit)

theorem replace : ReplaceLaw := by
  intro c s p xs page i v valid saved index small newFit used free old base new
    above answer
  have hi : i + 1 ≤ LeafEdit.count page := by
    rw [(LeafEdit.positions valid saved).1]
    exact index
  let ⟨_, _, _, last, cap⟩ :=
    LeafEdit.cuts_le valid saved (Nat.le_add_right i 1) hi
  have le : old ≤ used := Nat.le_trans (Nat.sub_le _ _) last
  have bytes := Nat.lt_of_le_of_lt cap small
  have oldFit := Nat.lt_of_le_of_lt le bytes
  have baseFit : base < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) bytes
  constructor
  · unfold answer above LeafEdit.sufficientReplace
    rw [Bool.and_eq_true, fits32, decide_eq_true_eq]
  · intro h
    exact ⟨remaining h false _ _ (wordBound small) (wordBound bytes) cap,
      deltaCheck h _ _ oldFit newFit,
      baseCheck h _ _ (wordBound bytes) (wordBound oldFit) le,
      replaceCheck h _ _ _ _ (wordBound baseFit) oldFit newFit
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small)
        (Nat.add_lt_add baseFit newFit)⟩

end Space
