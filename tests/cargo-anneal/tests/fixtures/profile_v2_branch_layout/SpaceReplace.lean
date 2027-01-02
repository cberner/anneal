-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpaceSpec
import TbSteps
import SharedArith
import GuardSigned
import GuardConvert
import GuardWide

namespace Space
open Spec Trusted.MirAst Trusted.MirSemantics SpaceMir
open Anneal.MirWp TbTrace

variable {fn bb stmt dst : Nat} {h : Context} {v : Val} {s : StateTb}

theorem path {check : StateTb → Prop}
    (run : Chain (entryProgForBody program fn) tbProgramMeta
      (fun _ => False) check s) :
    ∃ t, ReachesTbWith (entryProgForBody program fn) tbProgramMeta s t ∧ check t := by
  induction run with
  | reached hit => exact ⟨_, .refl _, hit⟩
  | step e _ ih =>
    let ⟨t, reach, hit⟩ := ih
    exact ⟨t, reachesTbWith_prepend (TbChoice.step_of_eval e) reach, hit⟩
  | done _ h => exact False.elim h

theorem segment (run : Chain (entryProgForBody program fn) tbProgramMeta
    (fun _ => False) (At h fn bb stmt dst v) s) :
    Segment h fn s bb stmt dst v :=
  path run

end Space

namespace Space
open Spec Trusted.MirAst Trusted.MirSemantics SpaceMir
open Anneal.MirWp TbTrace
open LeafSlice (putLive)

-- Isolate the capacity comparison from the preceding arithmetic. A
-- strict inequality here would reject an exact fit.
private theorem capacity {b : BasicBlock}
    (found : Trusted.MirSemantics.getElem? body_1.basicBlocks 24 = some b) :
    Trusted.MirSemantics.getElem? b.statements 1 = some (.assign ⟨0, []⟩
      (.binaryOp .le (.move ⟨52, []⟩) (.move ⟨53, []⟩))) := by
  have code :
      (Trusted.MirSemantics.getElem? body_1.basicBlocks 24).bind
        (fun block => Trusted.MirSemantics.getElem? block.statements 1) =
      some (.assign ⟨0, []⟩
      (.binaryOp .le (.move ⟨52, []⟩) (.move ⟨53, []⟩))) := rfl
  rw [found] at code
  exact code

theorem deltaCheck (h : Context) (old new : Nat)
    (ho : old < 2 ^ 63) (hn : new < 2 ^ 63) :
    Segment h 1 (deltaStart h old new) 15 1 26
      (signed (LeafEdit.delta old new)) := by
  apply segment
  refine steps 1 rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (GuardConvert.toSigned _ _ hn rfl rfl) rfl
    (EditSigned.result_ok (EditSigned.signed_ok _)) (putLive rfl rfl) ?_
  refine steps 1 rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (EditSigned.resultUnwrap _ _ (EditSigned.signed_ok _) rfl) rfl
    (EditSigned.signed_ok _) (putLive rfl rfl) ?_
  refine steps 3 rfl ?_
  dsimp only [advance, jump]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (SharedArith.word_ok (Nat.lt_trans ho (by decide))) (putLive rfl rfl) rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (GuardConvert.toSigned _ _ ho rfl rfl) rfl
    (EditSigned.result_ok (EditSigned.signed_ok _)) (putLive rfl rfl) ?_
  refine steps 1 rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (EditSigned.resultUnwrap _ _ (EditSigned.signed_ok _) rfl) rfl
    (EditSigned.signed_ok _) (putLive rfl rfl) ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.scalarBinary rfl rfl (GuardSigned.sub hn ho))
    (EditSigned.pair_ok _) (putLive rfl rfl) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (EditSigned.signed_ok _) (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem baseCheck (h : Context) (used old : Nat)
    (hu : used < 2 ^ 64) (ho : old < 2 ^ 64) (le : old ≤ used) :
    Segment h 1 (baseStart h used old) 17 1 36 (wide (used - old)) := by
  apply segment
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (GuardWide.cast hu rfl) (GuardWide.ok hu) (putLive rfl rfl) rfl ?_
  refine steps 3 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (SharedArith.word_ok ho) (putLive rfl rfl) rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (GuardWide.cast ho rfl) (GuardWide.ok ho) (putLive rfl rfl) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.scalarBinary rfl rfl (GuardWide.sub hu ho le))
    (GuardWide.pair_ok (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hu))
    (putLive rfl rfl) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (GuardWide.ok (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hu))
    (putLive rfl rfl) rfl ?_
  exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

private theorem replaceAux (h : Context) (base old new free : Nat)
    (hb : base < 2 ^ 64) (ho : old < 2 ^ 63) (hn : new < 2 ^ 63)
    (hf : free < 2 ^ 63) (fit : base + new < 2 ^ 64)
    (above : Bool) (test : evalBinOp .gt (wide (base + new))
      (wide 4294967295) = .ok (.bool above)) :
    let answer := !above && decide (LeafEdit.delta old new ≤ Int.ofNat free)
    Segment h 1 (replaceStart h base old new free)
      (if above then 21 else 24) (if above then 3 else 2) 0 (.bool answer) := by
  have hw : new < intWidthModulus .i64 := Nat.lt_trans hn (by decide)
  apply segment
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (GuardWide.cast hw rfl) (GuardWide.ok hw) (putLive rfl rfl) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.scalarBinary rfl rfl (GuardWide.add hb hw fit))
    (GuardWide.pair_ok fit) (putLive rfl rfl) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (GuardWide.ok fit) (putLive rfl rfl) rfl ?_
  refine steps 3 rfl ?_
  dsimp only [advance, jump]
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (GuardWide.ok fit) (putLive rfl rfl) rfl ?_
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.scalarBinary rfl rfl test) rfl (putLive rfl rfl) rfl ?_
  cases above with
  | true =>
    refine steps 3 rfl ?_
    dsimp only [advance, jump]
    refine steps 1 rfl ?_
    exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    refine steps 3 rfl ?_
    dsimp only [advance, jump]
    refine steps 3 rfl ?_
    dsimp only [advance, jump]
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (EditSigned.signed_ok _) (putLive rfl rfl) rfl ?_
    refine steps 3 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (SharedArith.word_ok (Nat.lt_trans hf (by decide)))
      (putLive rfl rfl) rfl ?_
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (GuardConvert.toSigned _ _ hf rfl rfl) rfl
      (EditSigned.result_ok (EditSigned.signed_ok _)) (putLive rfl rfl) ?_
    refine steps 1 rfl ?_
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (EditSigned.resultUnwrap _ _ (EditSigned.signed_ok _) rfl) rfl
      (EditSigned.signed_ok _) (putLive rfl rfl) ?_
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl (capacity rfl) rfl
      (SharedArith.scalarBinary rfl rfl
        (GuardSigned.le (GuardSigned.range hn ho) (GuardSigned.ofNat_range hf)))
      rfl (putLive rfl rfl) rfl ?_
    exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem replaceCheck (h : Context) (base old new free : Nat)
    (hb : base < 2 ^ 64) (ho : old < 2 ^ 63) (hn : new < 2 ^ 63)
    (hf : free < 2 ^ 63) (fit : base + new < 2 ^ 64) :
    let above := decide (4294967295 < base + new)
    let answer := !above && decide (LeafEdit.delta old new ≤ Int.ofNat free)
    Segment h 1 (replaceStart h base old new free)
      (if above then 21 else 24) (if above then 3 else 2) 0 (.bool answer) :=
  replaceAux h base old new free hb ho hn hf fit _
    (GuardWide.gt fit (by decide : 4294967295 < intWidthModulus .i64))

end Space
