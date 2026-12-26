-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadWidth

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

abbrev flagWord (w : Option Nat) := if w.isSome then 1 else 0
abbrev disc (w : Option Nat) := Val.scalar ⟨.isize, true, BitVec.ofNat 128 (flagWord w)⟩

def PlainWidthTag (bs : List AllocByte) (w : Option Nat) : Prop :=
  tbBytesHaveNoProv (bs.take 8) = true ∧
    ∃ raw, initBytes? (bs.take 8) = some raw ∧ decodeUInt .little raw = flagWord w

variable {m : MemoryState} {s : StateTb} {aid : Nat} {off : UInt64} {w : Option Nat}
  {t : TbTagVal} {bs : List AllocByte}

theorem tag_of_width (decoded : decodeValV2 .little widthTy bs = .ok (some (optWidth w)))
    (plain : tbBytesHaveNoProv (bs.take 8) = true) : PlainWidthTag bs w := by
  change (if !Nat.beq bs.length 16 then Except.error FaultKind.unsupported else
    match initBytes? (bs.take 8) with
    | none => .ok (none : Option Val)
    | some raw =>
      if Nat.beq (decodeUInt .little raw) 0 then .ok (some (.optionVal none))
      else if Nat.beq (decodeUInt .little raw) 1 then
        match decodeValV2 .little uint (bs.drop 8) with
        | .ok (some v) => .ok (some (.optionVal (some v)))
        | .ok none => .ok none
        | .error k => .error k
      else .ok none) = _ at decoded
  refine ⟨plain, ?_⟩
  cases sized : Nat.beq bs.length 16 with
  | false => rw [sized] at decoded; cases decoded
  | true =>
    rw [sized, ite_bool_false (show (!true) = false from rfl)] at decoded
    cases readTag : initBytes? (bs.take 8) with
    | none => rw [readTag] at decoded; cases decoded
    | some raw =>
      refine ⟨raw, rfl, ?_⟩
      rw [readTag] at decoded
      dsimp only at decoded
      cases zero : Nat.beq (decodeUInt .little raw) 0 with
      | true =>
        rw [ite_bool_true zero] at decoded
        cases w with
        | none => exact (nat_beq_iff _ _).mp zero
        | some _ => cases decoded
      | false =>
        rw [ite_bool_false zero] at decoded
        cases one : Nat.beq (decodeUInt .little raw) 1 with
        | false => rw [ite_bool_false one] at decoded; cases decoded
        | true =>
          rw [ite_bool_true one] at decoded
          cases w with
          | some _ => exact (nat_beq_iff _ _).mp one
          | none =>
            cases payload : decodeValV2 .little uint (bs.drop 8) with
            | error _ => rw [payload] at decoded; cases decoded
            | ok v => cases v <;> rw [payload] at decoded <;> cases decoded

theorem Width.tag_at {d extent : Nat} (h : Width m aid off d w extent) :
    ∃ bs, readBytes m ⟨aid,startByte off d⟩ 16 3 = .ok bs ∧ PlainWidthTag bs w := by
  let ⟨a, base, _, decoded, plain⟩ := h.backing
  refine ⟨_, readBytes_ok_of_alloc (place := ⟨aid,startByte off d⟩) (size := 16)
    base.find base.live (nat_ble_true (Nat.le_trans h.bound base.bound)) (Width.aligned base), ?_⟩
  apply tag_of_width decoded
  rw [Anneal.MirWp.V2Memory.Internal.list_take_take_le _ _ _ (by decide : 8 ≤ 16)]
  exact plain

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {s : StateTb} {m : MemoryState} {aid d extent : Nat} {off : UInt64} {w : Option Nat}
  {t : TbTagVal}

theorem tag_read_range {d : Nat} (h : Width s.mem aid off d w extent)
    (shared : Range s ⟨some aid,off,.isize⟩ t extent) :
    ∃ u, tbAccessMem s (some aid) (tbExtractPtrTag? t) (startByte off d) 8 .read = .ok u ∧
      Stable s u :=
  shared.read
    (Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _) h.bound)

theorem discr_read_range {d : Nat} (h : Width s.mem aid off d w extent)
    (shared : Range s ⟨some aid,off,.isize⟩ t extent) :
    ∃ u, tbReadMemDiscriminant s aid (startByte off d) (tbExtractPtrTag? t) widthTy (.int .isize true) =
      .ok (disc w, u) ∧ Stable s u := by
  let ⟨bs,bytesOk,data⟩ := h.tag_at
  let ⟨plain,raw,init,tag⟩ := data
  let ⟨u,touch,keep⟩ := tag_read_range h shared
  refine ⟨u,?_,keep⟩
  dsimp only [tbReadMemDiscriminant, widthTy, uint]
  rw [show layoutOfTyV2 (.option (.int .isize false)) = some ⟨16,3⟩ from rfl]
  rw [show optionSomeOffsetV2 (.int .isize false) = some 8 from rfl]
  dsimp only
  rw [bytesOk,Nat.add_zero,touch]
  dsimp only
  rw [show bs.drop 0 = bs by cases bs <;> rfl,plain,init]
  dsimp only
  rw [show profileV2TargetEndian = TargetEndian.little from rfl, tag]
  cases w <;> rfl

theorem downcast_read_range {d : Nat} {width : Nat} (h : Width s.mem aid off d (some width) extent)
    (shared : Range s ⟨some aid,off,.isize⟩ t extent) :
    ∃ u, tbDowncastOptionTag s aid (startByte off d) (tbExtractPtrTag? t) uint 8 = .ok u ∧
      Stable s u := by
  let ⟨bs,bytesOk,data⟩ := h.tag_at
  let ⟨plain,raw,init,tag⟩ := data
  let ⟨u,touch,keep⟩ := tag_read_range h shared
  refine ⟨u,?_,keep⟩
  dsimp only [tbDowncastOptionTag, widthTy, uint]
  rw [show layoutOfTyV2 (.option (.int .isize false)) = some ⟨16,3⟩ from rfl]
  dsimp only
  rw [bytesOk,Nat.add_zero,touch]
  dsimp only
  rw [show bs.drop 0 = bs by cases bs <;> rfl,plain,init]
  dsimp only
  rw [show profileV2TargetEndian = TargetEndian.little from rfl, tag]
  rfl

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

theorem disc_valid (w : Option Nat) : checkValV2 (disc w) (.int .isize true) = true := by
    have fit : Fits (flagWord w) := by
      cases w with
      | none => exact Nat.zero_lt_succ _
      | some _ => exact (show 1 < Nat.pow 2 64 from by decide)
    have wf : (ScalarVal.mk .isize true (BitVec.ofNat 128 (flagWord w))).wf = true := by
      dsimp only [ScalarVal.wf]
      rw [truncateBits_of_toNat_lt fit.encoded, beq_self_eq_true]
    dsimp only [disc, checkValV2, checkVal, Val.ty?]
    rw [wf, ite_bool_true rfl]
    rfl

theorem eval_switch {p : Program} {k : Link} {s : StateTb}
    {id b i next : Nat} {ls ls' : List LocalSlot} {ts ts' : List TbTagVal}
    {body : Body} {bb : BasicBlock} {op : Operand} {targets : SwitchTargets} {bits : BitVec 128}
    (hb : Anneal.MirWp.Borrowed.get p.bodies id = some body) (bbok : Anneal.MirWp.Borrowed.get body.basicBlocks b = some bb)
    (pc : i = bb.statements.length)
    (term : bb.terminator = .switchInt op targets)
    (hmeta : lookupBodyTbMeta id body.tbMeta ({} : TbProgramMeta).bodyMeta = {})
    (htb : evalPrimitiveOperandTb body.locals ls ts (k.atPc s id b i ls ts) op =
      .ok (.scalar ⟨.isize,true,bits⟩,ls',ts',k.atPc s id b i ls ts))
    (hv : evalPrimitiveOperandV2 body.locals ls s.mem op =
      .ok (.scalar ⟨.isize,true,bits⟩,ls',s.mem))
    (branch : evalSwitchBranches .isize bits targets.otherwise targets.branches = .ok next) :
    evalStepTbWith p ({} : TbProgramMeta) 0 (k.atPc s id b i ls ts) =
      .step (k.atPc s id next 0 ls' ts') := by
  have hstep : evalStepTbWithState p ({} : TbProgramMeta) 0 (k.atPc s id b i ls ts) =
      evalTerminatorTb p {} body bb (k.frame id b i ls ts) k.rest (k.atPc s id b i ls ts)
        p.panicStrategy p.hasLocalPanicHandler p.overflowChecks := by
    unfold Anneal.MirWp.Borrowed.get at hb bbok
    unfold evalStepTbWithState
    dsimp only [Link.atPc, Link.frame, FrameTb.mk, activeFrameBody]
    rw [hb]
    dsimp only
    rw [bbok]
    dsimp only
    have missing : Trusted.MirSemantics.getElem? bb.statements i = none := by
      rw [pc]
      generalize bb.statements = stmts
      induction stmts with
      | nil => rfl
      | cons _ _ h => exact h
    rw [missing]
    dsimp only
    rw [pc, Nat.beq_refl, term, hmeta]
    rfl
  unfold evalStepTbWith
  rw [hstep]
  unfold evalTerminatorTb
  rw [term]
  dsimp only [Link.frame, FrameTb.mk]
  rw [htb]
  dsimp only
  unfold evalTerminatorV2
  rw [term]
  dsimp only [Link.atPc]
  rw [hv]
  dsimp only
  rw [branch]
  rfl

end Search
