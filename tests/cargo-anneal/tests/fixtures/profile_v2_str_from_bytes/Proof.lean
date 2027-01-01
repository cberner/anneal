-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Spec
import Expected
import Anneal.MirWp
import Anneal.MirWp.V2Memory
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield
import Anneal.MirWp.LeBytesBridge

/-!
`text` turns its byte into a `str` only if the byte is an ASCII character. The
model runs that `transmute` because the byte is UTF-8 (`HasByte.transmute`).
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private abbrev u8 : MirTy := .int .i8 false

private noncomputable abbrev prog : Program :=
  entryProgForBody Captured.program 0

/-- The memory `m` has the initialized byte `b` at `off` of allocation `id`. -/
private structure HasByte (m : MemoryState) (id : AllocId) (off : UInt64)
    (a : Allocation) (b : UInt8) (prov : Option AllocId) : Prop where
  find : findAllocation id m.allocations = some a
  live : a.live = true
  bounds : isInBounds a off.toNat 1 = true
  bytes : (a.bytes.drop off.toNat).take 1 = [.init b prov]

variable {m : MemoryState} {id : AllocId} {off : UInt64} {a : Allocation}
  {b : UInt8} {prov : Option AllocId}

private theorem aligned (a : Allocation) (off : Nat) :
    isAligned a off 0 = true := by
  change (Nat.ble 0 a.alignLog2 && Nat.beq (off % 1) 0) = true
  rw [Nat.mod_one, Nat.beq_refl, Nat.ble_eq.mpr (Nat.zero_le _)]
  rfl

private theorem ptr_lt : Nat.blt (off.toNat + 0) (Nat.pow 2 64) = true :=
  Nat.ble_eq.mpr off.toBitVec.isLt

private theorem decode_byte :
    decodeValV2 profileV2TargetEndian u8 [.init b prov] =
      .ok (some (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)) := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  have hbits : truncateBits .i8 (BitVec.ofNat 128 b.toNat) =
      BitVec.ofNat 128 b.toNat := by
    apply bitVec_eq_of_toNat_eq
    rw [toNat_truncateBits, BitVec.toNat_ofNat]
    change (b.toNat % Nat.pow 2 128) % 256 = b.toNat % Nat.pow 2 128
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)), Nat.mod_eq_of_lt hlt]
  change (match evalConstLit u8
      (.scalar (BitVec.ofNat 128 (b.toNat + 256 * 0))) with
    | .ok v => Except.ok (some v)
    | .error k => Except.error k) = _
  rw [Nat.mul_zero, Nat.add_zero]
  dsimp only [evalConstLit]
  rw [hbits, ite_bool_false (bne_self_eq_false _)]

private theorem HasByte.load (h : HasByte m id off a b prov) :
    loadIndirectV2 m u8 ⟨id, off.toNat⟩ =
      .ok (some (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)) := by
  change (match readBytes m ⟨id, off.toNat⟩ 1 0 with
    | .error k => Except.error k
    | .ok bytes => decodeValV2 profileV2TargetEndian u8 bytes) = _
  have hr : readBytes m ⟨id, off.toNat⟩ 1 0 = .ok [.init b prov] := by
    unfold readBytes
    dsimp only
    rw [h.find]
    dsimp only
    rw [h.live, h.bounds, aligned, h.bytes]
    rfl
  rw [hr]
  exact decode_byte

private theorem HasByte.slice_check (h : HasByte m id off a b prov) :
    sliceFromRawPartsCheck m false 1 0 ⟨some id, off, .isize⟩ 1 =
      .ok (.slicePtr ⟨some id, off, .isize⟩ 1) := by
  have hr : sliceRefRawCheck m false 1 0 ⟨some id, off, .isize⟩ 1 =
      .ok (some a) := by
    unfold sliceRefRawCheck
    dsimp only
    rw [h.find]
    dsimp only
    rw [h.live, show isInBounds a off.toNat (UInt64.toNat 1 * 1) = true from
      h.bounds, aligned]
    rfl
  unfold sliceFromRawPartsCheck
  dsimp only
  rw [hr]
  change (if !isSliceAllInit ((a.bytes.drop off.toNat).take 1) then _
    else _) = _
  rw [h.bytes]
  rfl

private theorem HasByte.slice (h : HasByte m id off a b prov) :
    refValidInMem m .shared (.slice u8) (.slicePtr ⟨some id, off, .isize⟩ 1) =
      .ok () := by
  change (match sliceFromRawPartsCheck m false 1 0 ⟨some id, off, .isize⟩ 1 with
    | .error k => Except.error k
    | .ok _ => Except.ok ()) = _
  rw [h.slice_check]

private theorem HasByte.str (h : HasByte m id off a b prov) :
    refValidInMem m .shared .str (.slicePtr ⟨some id, off, .isize⟩ 1) =
      .ok () := by
  change (match sliceFromRawPartsCheck m false 1 0 ⟨some id, off, .isize⟩ 1 with
    | .ok _ => Except.ok ()
    | .error k => Except.error k) = _
  rw [h.slice_check]

/-- An ASCII character is UTF-8. -/
private theorem HasByte.utf8 (h : HasByte m id off a b prov)
    (hb : Nat.blt b.toNat 0x80 = true) :
    strSliceUtf8InMem m ⟨some id, off, .isize⟩ 1 = true := by
  change (match findAllocation id m.allocations with
    | none => false
    | some a =>
      let slice := (a.bytes.drop off.toNat).take 1
      if !Nat.beq slice.length 1 then false
      else match initBytes? slice with
        | none => false
        | some raw => validUtf8Bytes raw) = true
  rw [h.find]
  dsimp only
  rw [h.bytes]
  change (if Nat.blt b.toNat 0x80 then true else _) = true
  rw [hb]
  rfl

/-- A valid reference to an array of one byte points to one. -/
private theorem has_byte {p : PtrVal}
    (h : refValidInMem m .shared (.array u8 1) (.ptr p) = .ok ()) :
    ∃ id a b prov, p.allocId = some id ∧
      HasByte m id p.offsetBytes a b prov := by
  unfold refValidInMem at h
  dsimp only at h
  rw [ite_bool_false (by decide), show layoutOfTyV2 (.array u8 1) =
    some ⟨1, 0⟩ from rfl] at h
  dsimp only at h
  rw [ite_bool_false (by decide), ite_bool_false (by decide)] at h
  cases hid : p.allocId with
  | none =>
    rw [hid] at h
    dsimp only at h
    rw [ite_bool_true (by cases Nat.beq p.offsetBytes.toNat 0 <;> rfl)] at h
    cases h
  | some id =>
    rw [hid] at h
    dsimp only at h
    cases hfind : findAllocation id m.allocations with
    | none => rw [hfind] at h; cases h
    | some a =>
      rw [hfind] at h
      dsimp only at h
      rw [aligned] at h
      cases hlive : a.live with
      | false => rw [hlive] at h; cases h
      | true =>
        cases hin : isInBounds a p.offsetBytes.toNat 1 with
        | false => rw [hlive, hin] at h; cases h
        | true =>
          rw [hlive, hin] at h
          cases hdrop : a.bytes.drop p.offsetBytes.toNat with
          | nil => rw [hdrop] at h; cases h
          | cons x bs =>
            rw [hdrop] at h
            cases x with
            | uninit => cases h
            | init b prov =>
              exact ⟨id, a, b, prov, rfl, hfind, hlive, hin,
                by rw [hdrop]; rfl⟩

/-- The state of `text` at statement `i` of block `bb` with the locals `ls`. -/
private noncomputable abbrev at_ (cm : CallerMemory) (bb i : Nat)
    (ls : List LocalSlot) : State :=
  ⟨[⟨0, bb, i, ls, none, none, none⟩], cm, entryMemoryWithCaller cm⟩

/-- The state `n` steps after `s`. -/
private noncomputable def after : Nat → State → Option State
  | 0, s => some s
  | n + 1, s =>
    match evalStepV2 prog s with
    | .step t => after n t
    | _ => none

/-- The run from `s` ends with `out`. -/
private def Ends (out : TerminalOut) (s : State) : Prop :=
  ∃ fuel, execOutcomeStateV2 prog (fun o => o = out) (fun _ => False) fuel s

private theorem steps {out : TerminalOut} {t : State} :
    ∀ (n : Nat) {s : State}, after n s = some t → Ends out t → Ends out s
  | 0, _, h, hk => by injection h with h; subst h; exact hk
  | n + 1, s, h, hk => by
    unfold after at h
    cases hs : evalStepV2 prog s with
    | step u =>
      rw [hs] at h
      let ⟨fuel, hu⟩ := steps n h hk
      exact ⟨fuel + 1, execOutcomeStateV2_step hs hu⟩
    | done _ => rw [hs] at h; cases h
    | fault _ => rw [hs] at h; cases h

private theorem step {out : TerminalOut} {s t : State}
    (h : evalStepV2 prog s = .step t) : Ends out t → Ends out s :=
  steps 1 (by unfold after; rw [h]; rfl)

/-- A step that assigns the value `v` to local `d` and leaves the memory. -/
private theorem assign {cm : CallerMemory} {bb i d : Nat} {block : BasicBlock}
    {ls ls' ls'' : List LocalSlot} {rv : Rvalue} {ty : MirTy} {v : Val}
    {old : Option Val}
    (hb : Trusted.MirSemantics.getElem? Captured.body_0.basicBlocks bb =
      some block)
    (hs : Trusted.MirSemantics.getElem? block.statements i =
      some (.assign ⟨d, []⟩ rv))
    (ht : Trusted.MirSemantics.getElem? Captured.body_0.locals d = some ty)
    (hv : evalRvalueV2 Captured.body_0.locals ls (entryMemoryWithCaller cm) ty
      rv [] = .ok (v, ls', entryMemoryWithCaller cm))
    (hc : checkValV2 v ty = true)
    (ho : Trusted.MirSemantics.getElem? ls' d = some (.immediate old))
    (hw : Trusted.MirSemantics.setElem? ls' d (.immediate (some v)) =
      some ls'')
    (hz : checkAssignCopyHazardV2 Captured.body_0.locals ls
      (entryMemoryWithCaller cm) (.local d) ty rv = .ok ()) :
    evalStepV2 prog (at_ cm bb i ls) = .step (at_ cm bb (i + 1) ls'') := by
  unfold evalStepV2
  dsimp only [at_]
  rw [show activeFrameBody prog ⟨0, bb, i, ls, none, none, none⟩ =
    some Captured.body_0 from rfl]
  dsimp only
  rw [hb]
  dsimp only
  rw [hs]
  dsimp only
  unfold evalStatementV2
  dsimp only
  unfold placeStaticTyV2
  rw [ht]
  dsimp only
  rw [resolvePlaceDestV2_local_ok]
  dsimp only
  rw [show Captured.body_0.vtables = [] from rfl, hv]
  dsimp only
  rw [writePlaceDestV2_immediate_ok hc ho hw]
  dsimp only
  rw [hz]
  rfl

private theorem same_prov (id : AllocId) : ∀ raw : List UInt8,
    provMatch (some id) (raw.map fun b => .init b (some id)) = some (some id)
  | [] => rfl
  | _ :: raw => by
    change provMatch (if Nat.beq id id then some id else none)
      (raw.map fun b => .init b (some id)) = _
    rw [Nat.beq_refl]
    exact same_prov id raw

/-- The bytes of a `&[u8]` to one byte are those of the same `&str`. -/
private theorem decode_encode : ∃ bytes,
    encodeValV2 profileV2TargetEndian (.ref .shared (.slice u8))
        (.slicePtr ⟨some id, off, .isize⟩ 1) = .ok bytes ∧
      decodeValV2 profileV2TargetEndian (.ref .shared .str) bytes =
        .ok (some (.slicePtr ⟨some id, off, .isize⟩ 1)) := by
  refine ⟨_, rfl, ?_⟩
  let raw := encodeUInt .little 8 off.toNat
  change (match readPtrProv? (raw.map fun b => .init b (some id)) with
    | some prov => Except.ok (some (Val.slicePtr
        ⟨prov, UInt64.ofNat (decodeUInt .little raw), .isize⟩ 1))
    | none => Except.ok none) = _
  rw [show readPtrProv? (raw.map fun b => .init b (some id)) =
    some (some id) from same_prov id (leBytesOfNat 7 (Nat.div off.toNat 256)),
    LeBytesBridge.decodeUInt_encodeUInt]
  change Except.ok (some (Val.slicePtr
    ⟨some id, UInt64.ofNat (off.toNat % 2 ^ 64), .isize⟩ 1)) = _
  rw [show off.toNat % 2 ^ 64 = off.toNat from
    Nat.mod_eq_of_lt off.toBitVec.isLt, uint64_ofNat_toNat]

private theorem HasByte.transmute (h : HasByte m id off a b prov)
    (hb : Nat.blt b.toNat 0x80 = true) :
    evalTransmuteV2 m (.ref .shared (.slice u8))
        (.slicePtr ⟨some id, off, .isize⟩ 1) (.ref .shared .str) =
      .ok (.slicePtr ⟨some id, off, .isize⟩ 1) := by
  let ⟨bytes, henc, hdec⟩ := decode_encode (id := id) (off := off)
  change (if true && !strSliceUtf8InMem m ⟨some id, off, .isize⟩ 1 then
      Except.error FaultKind.unsupported
    else match encodeValV2 profileV2TargetEndian (.ref .shared (.slice u8))
        (.slicePtr ⟨some id, off, .isize⟩ 1) with
      | .error k => Except.error k
      | .ok bytes =>
        match decodeValV2 profileV2TargetEndian (.ref .shared .str) bytes with
        | .error k => Except.error k
        | .ok none => Except.error FaultKind.undefined
        | .ok (some v) =>
          match refValidInMem m .shared .str v with
          | .error k => Except.error k
          | .ok () => Except.ok v) = _
  rw [h.utf8 hb, henc]
  change (match decodeValV2 profileV2TargetEndian (.ref .shared .str) bytes with
    | .error k => Except.error k
    | .ok none => Except.error FaultKind.undefined
    | .ok (some v) =>
      match refValidInMem m .shared .str v with
      | .error k => Except.error k
      | .ok () => Except.ok v) = _
  rw [hdec]
  dsimp only
  rw [h.str]

section Run

variable {cm : CallerMemory}

/-- The byte as the machine loads it. -/
private abbrev loaded (b : UInt8) : Val :=
  .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩

private theorem load_step {ls : List LocalSlot}
    (h : HasByte (entryMemoryWithCaller cm) id off a b prov)
    (h1 : Trusted.MirSemantics.getElem? ls 1 =
      some (.immediate (some (.ptr ⟨some id, off, .isize⟩))))
    (h4 : Trusted.MirSemantics.getElem? ls 4 =
      some (.immediate (some (.scalar ⟨.isize, false, 0⟩)))) :
    readPlaceV2 Captured.body_0.locals ls (entryMemoryWithCaller cm) false
      ⟨1, [.deref, .index 4]⟩ =
        .ok (u8, some (loaded b), ls, entryMemoryWithCaller cm) := by
  have hidx : resolveIndexProjsV2 Captured.body_0.locals ls
      (entryMemoryWithCaller cm) [.index 4] =
        .ok [.constantIndex 0 1 false] := by
    unfold resolveIndexProjsV2 readIndexLocalV2
    rw [h4]
    rfl
  unfold readPlaceV2
  rw [h1]
  change (match resolveIndexProjsV2 Captured.body_0.locals ls
      (entryMemoryWithCaller cm) [.index 4] with
    | .error k => Except.error k
    | .ok rest => readDerefProjectedV2 ls (entryMemoryWithCaller cm) true
        (.array u8 1) (.immediate (some (.ptr ⟨some id, off, .isize⟩)))
        rest) = _
  rw [hidx]
  change (match findAllocation id (entryMemoryWithCaller cm).allocations with
    | none => Except.error FaultKind.undefined
    | some a =>
      if !isAligned a off.toNat 0 ||
          (true && (!a.live || !isInBounds a off.toNat 1)) || false ||
          !Nat.blt (off.toNat + 0) (Nat.pow 2 64) then
        Except.error FaultKind.undefined
      else
        match loadIndirectV2 (entryMemoryWithCaller cm) u8
            ⟨id, off.toNat + 0⟩ with
        | .error k => Except.error k
        | .ok v => Except.ok (u8, v, ls, entryMemoryWithCaller cm)) = _
  rw [h.find]
  dsimp only
  rw [aligned, h.live, h.bounds, ptr_lt, Nat.add_zero, h.load]
  rfl

/-- The locals of `text`: the result, the argument, and the others. -/
private abbrev locals (id : AllocId) (off : UInt64) (ret : Option Val)
    (rest : List LocalSlot) : List LocalSlot :=
  .immediate ret :: .immediate (some (.ptr ⟨some id, off, .isize⟩)) :: rest

/-- The result if the byte is an ASCII character. -/
private abbrev str (id : AllocId) (off : UInt64) : Val :=
  .slicePtr ⟨some id, off, .isize⟩ 1

/-- The locals before the branch. Local 2 is the condition `cond`, local 3 the
byte `byte`, and local 4 its index. -/
private abbrev before (id : AllocId) (off : UInt64) (cond byte : Option Val) :
    List LocalSlot :=
  locals id off none [.immediate cond, .immediate byte,
    .immediate (some (.scalar ⟨.isize, false, 0⟩)), .immediate none, .dead,
    .dead, .dead, .dead]

private theorem reborrow {ls : List LocalSlot} {l : LocalId} {pt : MirTy}
    {v : Val}
    (hty : Trusted.MirSemantics.getElem? Captured.body_0.locals l =
      some (.ref .shared pt))
    (hls : Trusted.MirSemantics.getElem? ls l = some (.immediate (some v)))
    (hv : refValidInMem (entryMemoryWithCaller cm) .shared pt v = .ok ())
    (hdyn : tyHasDynV2 pt = false := by rfl) :
    evalRvalueV2 Captured.body_0.locals ls (entryMemoryWithCaller cm)
      (.ref .shared pt) (.ref .shared ⟨l, [.deref]⟩) [] =
        .ok (v, ls, entryMemoryWithCaller cm) :=
  evalRefRvalueV2_deref_ok hty hls rfl hv hdyn

private abbrev retTy : MirTy := .option (.ref .shared .str)

private theorem returns {v : Val} {rest : List LocalSlot}
    (hcm : validCallerMemory cm = true)
    (hstay : refsStayInCallerMem cm retTy v = true)
    (hvalid : refsValidInMem (entryMemoryWithCaller cm) retTy v = true)
    (hspans : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) retTy v) = true) :
    evalStepV2 prog (at_ cm 4 1 (locals id off (some v) rest)) =
      .done (.returned ⟨v, cm⟩) := by
  have h := evalTerminatorV2_return_ok (body := Captured.body_0)
    (bb := ⟨[.storageDead 2], .return_, false⟩)
    (frame := ⟨0, 4, 1, locals id off (some v) rest, none, none, none⟩)
    (mem := entryMemoryWithCaller cm) (callerMem := cm) (ps := .abort)
    (hLocal := false) (oc := false) (retTy := retTy) rfl rfl rfl rfl hstay
    hvalid hspans
  rw [extractReturnMemoryV2_entry_eq _ hcm] at h
  exact h

/-- `text` returns the argument as a `str` if the byte is less than 0x80. -/
private theorem returns_str
    (h : HasByte (entryMemoryWithCaller cm) id off a b prov)
    (harray : refValidInMem (entryMemoryWithCaller cm) .shared (.array u8 1)
      (.ptr ⟨some id, off, .isize⟩) = .ok ())
    (hcm : validCallerMemory cm = true) (hb : Nat.blt b.toNat 0x80 = true) :
    Ends (.returned ⟨.optionVal (some (str id off)), cm⟩)
      (at_ cm 2 0 (before id off none none)) := by
  let ptr : Val := .ptr ⟨some id, off, .isize⟩
  refine steps 6 (t := at_ cm 2 6 (locals id off none [.immediate none,
    .dead, .dead, .immediate none, .immediate none, .immediate none,
    .immediate none, .immediate none])) rfl ?_
  have h6 : evalStepV2 prog (at_ cm 2 6 (locals id off none [.immediate none,
      .dead, .dead, .immediate none, .immediate none, .immediate none,
      .immediate none, .immediate none])) =
      .step (at_ cm 2 7 (locals id off none [.immediate none,
        .dead, .dead, .immediate none, .immediate none, .immediate none,
        .immediate none, .immediate (some ptr)])) :=
    assign rfl rfl rfl (reborrow rfl rfl harray) rfl rfl rfl rfl
  have h7 : evalStepV2 prog (at_ cm 2 7 (locals id off none [.immediate none,
        .dead, .dead, .immediate none, .immediate none, .immediate none,
        .immediate none, .immediate (some ptr)])) =
      .step (at_ cm 2 8 (locals id off none [.immediate none,
        .dead, .dead, .immediate none, .immediate none, .immediate none,
        .immediate (some (str id off)), .immediate none])) := by
    refine assign (ls' := locals id off none [.immediate none,
        .dead, .dead, .immediate none, .immediate none, .immediate none,
        .immediate none, .immediate none]) (v := str id off) rfl rfl rfl ?_ rfl
      rfl rfl rfl
    change (match refValidInMem (entryMemoryWithCaller cm) .shared
        (.array u8 1) ptr with
      | .error k => Except.error k
      | .ok () =>
        match refValidInMem (entryMemoryWithCaller cm) .shared (.slice u8)
            (str id off) with
        | .error k => Except.error k
        | .ok () => Except.ok (str id off, _, entryMemoryWithCaller cm)) = _
    rw [harray]
    dsimp only
    rw [h.slice]
    rfl
  have h9 : evalStepV2 prog (at_ cm 2 9 (locals id off none [.immediate none,
        .dead, .dead, .immediate none, .immediate none, .immediate none,
        .immediate (some (str id off)), .dead])) =
      .step (at_ cm 2 10 (locals id off none [.immediate none,
        .dead, .dead, .immediate none, .immediate none,
        .immediate (some (str id off)), .immediate none, .dead])) := by
    refine assign (ls' := locals id off none [.immediate none,
        .dead, .dead, .immediate none, .immediate none, .immediate none,
        .immediate none, .dead]) (v := str id off) rfl rfl rfl ?_ rfl
      rfl rfl rfl
    change (match evalTransmuteV2 (entryMemoryWithCaller cm)
        (.ref .shared (.slice u8)) (str id off) (.ref .shared .str) with
      | .error k => Except.error k
      | .ok v => Except.ok (v, _, entryMemoryWithCaller cm)) = _
    rw [h.transmute hb]
    rfl
  have h10 : evalStepV2 prog (at_ cm 2 10 (locals id off none [.immediate none,
        .dead, .dead, .immediate none, .immediate none,
        .immediate (some (str id off)), .immediate none, .dead])) =
      .step (at_ cm 2 11 (locals id off none [.immediate none,
        .dead, .dead, .immediate none, .immediate (some (str id off)),
        .immediate (some (str id off)), .immediate none, .dead])) :=
    assign rfl rfl rfl (reborrow rfl rfl h.str) rfl rfl rfl rfl
  refine step h6 (step h7 (steps 1 rfl (step h9 (step h10 ?_))))
  refine steps 6 (t := at_ cm 4 1 (locals id off
    (some (.optionVal (some (str id off)))) [.dead, .dead, .dead,
      .immediate none, .dead, .dead, .dead, .dead])) rfl ?_
  refine ⟨1, execOutcomeStateV2_done (returns hcm ?_ ?_ rfl) rfl⟩
  · change ((findAllocation id cm.allocations).isSome && true) = true
    rw [show findAllocation id cm.allocations = some a from h.find]
    rfl
  · change (match refValidInMem (entryMemoryWithCaller cm) .shared .str
        (str id off) with
      | .ok () => true
      | .error _ => false) = true
    rw [h.str]

private theorem returns_none (hcm : validCallerMemory cm = true) :
    Ends (.returned ⟨.optionVal none, cm⟩)
      (at_ cm 3 0 (before id off none none)) :=
  steps 5 (t := at_ cm 4 1 (locals id off (some (.optionVal none)) [.dead,
    .dead, .dead, .immediate none, .dead, .dead, .dead, .dead])) rfl
    ⟨1, execOutcomeStateV2_done (returns hcm rfl rfl rfl) rfl⟩

private theorem less : ∀ n, n < 256 →
    decide (decodeScalar ⟨.i8, false, BitVec.ofNat 128 n⟩ < 128) =
      Nat.blt n 0x80 := by
  decide +kernel

private theorem valid_byte : ∀ n, n < 256 →
    checkValV2 (.scalar ⟨.i8, false, BitVec.ofNat 128 n⟩) u8 = true := by
  decide +kernel

private theorem loads (h : HasByte (entryMemoryWithCaller cm) id off a b prov) :
    evalStepV2 prog (at_ cm 1 0 (before id off none none)) =
      .step (at_ cm 1 1 (before id off none (some (loaded b)))) := by
  refine assign (ls' := before id off none none) (v := loaded b) rfl rfl rfl ?_
    (valid_byte b.toNat b.toBitVec.isLt) rfl rfl rfl
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [load_step h rfl rfl]
  rfl

/-- The comparison and the branch. -/
private theorem compares {c : Bool} (hc : Nat.blt b.toNat 0x80 = c) :
    after 2 (at_ cm 1 1 (before id off none (some (loaded b)))) =
      some (at_ cm (if c then 2 else 3) 0 (before id off none none)) := by
  have h : evalStepV2 prog
      (at_ cm 1 1 (before id off none (some (loaded b)))) =
      .step (at_ cm 1 2 (before id off (some (.bool c)) none)) := by
    refine assign (ls' := before id off none none) (v := .bool c) rfl rfl rfl ?_
      rfl rfl rfl rfl
    change Except.ok (Val.bool (decide (decodeScalar
      ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩ < 128)), _, _) = _
    rw [less b.toNat b.toBitVec.isLt, hc]
    rfl
  unfold after
  rw [h]
  cases c <;> rfl

private theorem starts
    (hq : ValidEntryArgsV2 Captured.body_0 ⟨[.ptr ⟨some id, off, .isize⟩], cm⟩) :
    initStateV2 prog ⟨[.ptr ⟨some id, off, .isize⟩], cm⟩ =
      .ok (at_ cm 0 0 (locals id off none [.dead, .dead, .dead,
        .immediate none, .dead, .dead, .dead, .dead])) := by
  let ⟨hcm, hargs, hrefs, hspans, _⟩ := hq
  exact initStateV2_ok_of rfl rfl hcm rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) hargs hrefs hspans rfl rfl rfl

/-- The call returns the argument as a `str` if the byte is less than 0x80. -/
private theorem runs
    (h : HasByte (entryMemoryWithCaller cm) id off a b prov)
    (harray : refValidInMem (entryMemoryWithCaller cm) .shared (.array u8 1)
      (.ptr ⟨some id, off, .isize⟩) = .ok ())
    (hcm : validCallerMemory cm = true) :
    Ends (.returned ⟨.optionVal
        (if Nat.blt b.toNat 0x80 then some (str id off) else none), cm⟩)
      (at_ cm 0 0 (locals id off none [.dead, .dead, .dead, .immediate none,
        .dead, .dead, .dead, .dead])) := by
  refine steps 6 (t := at_ cm 1 0 (before id off none none)) rfl
    (step (loads h) ?_)
  cases hb : Nat.blt b.toNat 0x80 with
  | true => exact steps 2 (compares hb) (returns_str h harray hcm hb)
  | false => exact steps 2 (compares hb) (returns_none hcm)

end Run

private theorem getElem_of_drop {x : AllocByte} :
    ∀ {off : Nat} {bs : List AllocByte}, (bs.drop off).take 1 = [x] →
      Trusted.MirSemantics.getElem? bs off = some x
  | 0, [], h => by cases h
  | 0, _ :: _, h => by injection h with h; subst h; rfl
  | _ + 1, [], h => by cases h
  | off + 1, _ :: bs, h => getElem_of_drop (off := off) (bs := bs) h

/-- A valid call has one argument, which points to a byte. -/
private theorem call {q : Query} (hq : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ p b, q.args = [.ptr p] ∧ Spec.byteAt q.callerMem p = some b ∧
      WellFormedV2 prog q ∧ BehaviorV2 prog q (.returned ⟨.optionVal
        (if Nat.blt b.toNat 0x80 then some (.slicePtr p 1) else none),
        q.callerMem⟩) := by
  let ⟨v, hargs, hv⟩ := checkArgsMatchV2_singleton_inv
    (t0 := .ref .shared (.array u8 1)) hq.2.1
  let ⟨p, hp, hw⟩ := (checkValV2_ref_sized_iff rfl).mp hv
  subst hp
  cases q with
  | mk args cm =>
    dsimp only at hargs
    subst hargs
    have harray : refValidInMem (entryMemoryWithCaller cm) .shared
        (.array u8 1) (.ptr p) = .ok () := by
      have h : ((match refValidInMem (entryMemoryWithCaller cm) .shared
          (.array u8 1) (.ptr p) with
        | .ok () => true
        | .error _ => false) && true) = true := hq.2.2.1
      cases hr : refValidInMem (entryMemoryWithCaller cm) .shared (.array u8 1)
        (.ptr p) with
      | ok => rfl
      | error => rw [hr] at h; cases h
    let ⟨id, a, b, prov, hid, h⟩ := has_byte harray
    cases p with
    | mk alloc off w =>
      dsimp only at hid hw h
      subst hid
      subst hw
      let ⟨fuel, hrun⟩ := runs h harray hq.1
      have hexec : execProgV2 prog fuel ⟨[.ptr ⟨some id, off, .isize⟩], cm⟩
          (fun o => o = .returned ⟨.optionVal
            (if Nat.blt b.toNat 0x80 then some (str id off) else none),
            cm⟩) := by
        unfold execProgV2
        rw [starts hq]
        exact hrun
      have hres := spec_and_behaviorV2_of_exec_eq hexec
      refine ⟨⟨some id, off, .isize⟩, b, rfl, ?_, hres.1, hres.2.1⟩
      unfold Spec.byteAt
      dsimp only
      rw [show findAllocation id cm.allocations = some a from h.find]
      dsimp only
      rw [getElem_of_drop h.bytes]

theorem verify : Expected.claim := by
  refine ⟨rfl, ?_⟩
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, Captured.body_0, rfl, rfl, ?_⟩
  · intro i body hbody
    cases i with
    | zero =>
      cases hbody
      refine ⟨rfl, rfl, fun q hq _ => ?_⟩
      let ⟨_, _, _, _, hwf, _⟩ := call hq
      exact hwf
    | succ => cases hbody
  · intro q hq
    let ⟨p, b, hargs, hb, _, hret⟩ := call hq
    exact ⟨p, b, hargs, hb, hret⟩

end Proof
