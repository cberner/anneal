-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageCodec
import Anneal.MirWp
import Anneal.MirWp.ProofErgonomics
import Anneal.MirSymExec.V2.Program.Contract
import Anneal.MirSymExec.V2.Program.Arguments
import Init.Data.UInt.Lemmas

/-!
# Decoding a u64 key

Follow the shared reborrow, fallible slice-to-array copy, unwrap and
little-endian conversion. The same steps run at the root and under a
caller's frame. A second call may already have a live stack allocation.
-/

namespace WordDecode
open Spec Captured Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec

abbrev u8Ty := MirTy.int .i8 false
abbrev arrTy := MirTy.array u8Ty 8
abbrev sharedTy := MirTy.ref .shared (.slice u8Ty)
abbrev key (p : PtrVal) (n : UInt64) := Val.slicePtr p n
abbrev valid (m : MemoryState) (p : PtrVal) (n : UInt64) :=
  refValidInMem m .shared (.slice u8Ty) (key p n) = .ok ()

-- The array load follows the same byte checks as the GetU64 canary.
-- Keep the actual bytes so the result can be related to the map order.
private theorem decodeByte (b : UInt8) (prov : Option AllocId) :
    decodeValV2 profileV2TargetEndian u8Ty [.init b prov] =
      .ok (some (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)) := by
  have h := truncateBits_ofNat_of_lt .i8 (n := b.toNat) b.toBitVec.isLt
  change (match evalConstLit (.int .i8 false)
      (.scalar (BitVec.ofNat 128 b.toNat)) with
    | .ok v => Except.ok (some v)
    | .error k => Except.error k) = _
  unfold evalConstLit
  dsimp only
  rw [h, bne_self_eq_false]
  rfl

private theorem copy (m : MemoryState) :
    ∀ bs : List AllocByte, isSliceAllInit bs = true →
    ∃ xs, initBytes? bs = some xs ∧ xs.length = bs.length ∧
      let vs := (xs.map UInt8.toBitVec).map byteVal
      decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian u8Ty)
        bs.length bs = .ok (some vs) ∧
      checkValUniformV2 (fun v => checkValV2 v u8Ty) vs = true ∧
      refsValidInMemArray m u8Ty vs = true
  | [], _ => ⟨[], rfl, rfl, rfl, rfl, rfl⟩
  | .uninit :: _, h => by cases h
  | .init b prov :: bs, h => by
    let ⟨xs, read, len, decoded, typed, refs⟩ := copy m bs h
    refine ⟨b :: xs, ?_, congrArg Nat.succ len, ?_, ?_, refs⟩
    · rw [initBytes?, read]
    · dsimp only [List.length_cons, decodeFixedChunks]
      have head : (.init b prov :: bs).take 1 = [.init b prov] := rfl
      have tail : (.init b prov :: bs).drop 1 = bs := rfl
      rw [head, tail, decodeByte, decoded]
      rfl
    · have small : (BitVec.ofNat 128 b.toNat).toNat < intWidthModulus .i8 :=
        Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.toBitVec.isLt
      exact Bool.and_eq_true_iff.mpr ⟨unsigned_ok small, typed⟩

private theorem load {m : MemoryState} {p : PtrVal} (hv : valid m p 8) :
    ∃ id xs, p.allocId = some id ∧
      wordSource m (key p 8) = some xs ∧ xs.length = 8 ∧
      loadIndirectV2 m arrTy ⟨id, p.offsetBytes.toNat⟩ =
        .ok (some (arrayVal xs)) ∧ checkValV2 (arrayVal xs) arrTy = true ∧
      refsValidInMem m arrTy (arrayVal xs) = true := by
  let ⟨_, _, empty, full⟩ :=
    sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem hv)
  cases hid : p.allocId with
  | none =>
    exact False.elim ((by decide : (8 : UInt64).toNat ≠ 0) (empty hid).2)
  | some id =>
    let ⟨a, find, live, room, _, init⟩ := full id hid
    let bs := (a.bytes.drop p.offsetBytes.toNat).take 8
    have bytes : bs.length = 8 :=
      list_drop_take_len p.offsetBytes.toNat 8 a.bytes room
    let ⟨xs, read, len, decoded, typed, refs⟩ := copy m bs init
    have get : readBytes m ⟨id, p.offsetBytes.toNat⟩ 8 0 = .ok bs :=
      readBytes_ok_of_alloc find live (Nat.ble_eq_true_of_le room)
        (isAligned_zero a _)
    have size : (xs.map UInt8.toBitVec).length = 8 := by
      rw [List.length_map, len, bytes]
    refine ⟨id, xs.map UInt8.toBitVec, rfl, ?_, size, ?_, ?_, refs⟩
    · dsimp only [wordSource, key]
      have eq : (8 : UInt64).toNat = 8 := rfl
      rw [ite_eq_left eq, hid]
      dsimp only
      rw [get]
      dsimp only
      rw [read]
      rfl
    · unfold loadIndirectV2
      rw [show layoutOfTyV2 arrTy = some ⟨8, 0⟩ from rfl]
      dsimp only
      rw [get]
      change decodeValV2 profileV2TargetEndian (.array u8Ty 8) bs = _
      change (if !Nat.beq bs.length 8 then Except.error FaultKind.unsupported
        else match decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian u8Ty)
            8 bs with
          | .error k => .error k
          | .ok none => .ok none
          | .ok (some vs) => .ok (some (Val.array vs))) = _
      rw [bytes] at decoded
      rw [bytes, decoded]
      rfl
    · refine Bool.and_eq_true_iff.mpr ⟨?_, typed⟩
      change Nat.beq ((xs.map UInt8.toBitVec).map byteVal).length 8 = true
      rw [List.length_map, size]
      rfl

private theorem precheck {m : MemoryState} {p : PtrVal} {n : UInt64}
    (hv : valid m p n) : sliceChunkPrecheckV2 m u8Ty 8 p n = .ok 1 := by
  change (match refValidInMem m .shared (.slice u8Ty) (key p n) with
    | .error k => Except.error k
    | .ok () => .ok 1) = _
  rw [show refValidInMem m .shared (.slice u8Ty) (key p n) =
    .ok () from hv]

private abbrev failure := Val.adtVal 1 (.tuple [.tuple [.unit]])
private abbrev success (xs : Bytes) := Val.adtVal 0 (.tuple [arrayVal xs])

private theorem wrong_size {m : MemoryState} {p : PtrVal} {n : UInt64}
    (hv : valid m p n) (ne : n.toNat ≠ 8) :
    execCoreCallOpWithMemOutcome m (.arrayTryFromSlice u8Ty 8)
      [(sharedTy, key p n)] ty_21 = .ok failure m := by
  have mismatch : Nat.beq n.toNat 8 = false := by
    cases h : Nat.beq n.toNat 8 with
    | false => rfl
    | true => exact False.elim (ne (Nat.eq_of_beq_eq_true h))
  change execSliceToArrayCall m (.arrayTryFromSlice u8Ty 8)
    [(sharedTy, key p n)] ty_21 = _
  dsimp only [execSliceToArrayCall, sharedTy, key, ty_21, ty_19, ty_20]
  rw [precheck hv, mismatch]
  rfl

private theorem array_copy {m : MemoryState} {p : PtrVal} {id : AllocId}
    {xs : Bytes} (hv : valid m p 8) (hid : p.allocId = some id)
    (copy : loadIndirectV2 m arrTy ⟨id, p.offsetBytes.toNat⟩ =
      .ok (some (arrayVal xs))) (ok : checkValV2 (arrayVal xs) arrTy = true) :
    execCoreCallOpWithMemOutcome m (.arrayTryFromSlice u8Ty 8)
      [(sharedTy, key p 8)] ty_21 = .ok (success xs) m := by
  change execSliceToArrayCall m (.arrayTryFromSlice u8Ty 8)
    [(sharedTy, key p 8)] ty_21 = _
  dsimp only [execSliceToArrayCall, sharedTy, key, ty_21, ty_19, ty_20]
  unfold arrTy at copy ok
  rw [precheck hv, hid]
  dsimp only
  rw [copy]
  dsimp only
  rw [ok]
  rfl

private theorem unpack {m : MemoryState} {xs : Bytes}
    (ok : checkValV2 (arrayVal xs) arrTy = true)
    (refs : refsValidInMem m arrTy (arrayVal xs) = true) :
    execCoreCallOpWithMemOutcome m (.resultUnwrap arrTy ty_18)
      [(ty_21, success xs)] arrTy = .ok (arrayVal xs) m := by
  change (if !checkValV2 (arrayVal xs) arrTy ||
      !refsValidInMem m arrTy (arrayVal xs)
    then CoreCallOutcome.fault .undefined else .ok (arrayVal xs) m) = _
  rw [ok, refs]
  rfl

private theorem decode {m : MemoryState} {xs : Bytes}
    (ok : checkValV2 (arrayVal xs) arrTy = true) :
    execCoreCallOpWithMemOutcome m (.intFromLeBytes .i64 false)
      [(arrTy, arrayVal xs)] (.int .i64 false) =
      .ok (uint64 (readNat 8 xs)) m ∧
    readNat 8 xs < intWidthModulus .i64 := by
  have out := PageCodec.fromBytes (m := m) (vs := xs.map byteVal) ok
  let ⟨len, small⟩ := PageCodec.rawBound (vs := xs.map byteVal) ok
  rw [PageCodec.fromArray, len, PageCodec.byte_roundtrip] at out small
  unfold scalarResult at out
  rw [Nat.mod_eq_of_lt small] at out
  exact ⟨out, small⟩

theorem typed {n : Nat} (h : n < intWidthModulus .i64) :
    checkValV2 (uint64 n) (.int .i64 false) = true :=
  unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) h)

-- Stop just before return. The caller may still own a live temporary
-- holding the first decoded word. Its frame and memory must survive.
noncomputable def finished (link : Link) (cm : CallerMemory) (m : MemoryState)
    (v : Val) (x : Nat) :=
  stackStateV2 (callFrameV2 8 3 1 [
    .immediate (some (uint64 x)), .immediate (some v), .dead, .dead, .dead]
    link.dst link.target :: link.callers) cm m

def After (caller : DefId) (link : Link) (cm : CallerMemory)
    (m : MemoryState) (v : Val) (post : TerminalOut → Prop) :
    Option Bytes → Prop
  | none => post (.aborted (extractCallerMemory cm m))
  | some xs => xs.length = 8 → readNat 8 xs < intWidthModulus .i64 →
    RunsV2 (entryProgForBody program caller) post
      (finished link cm m v (readNat 8 xs))

theorem run (caller : DefId) (link : Link) (cm : CallerMemory) (m : MemoryState)
    (p : PtrVal) (n : UInt64) (hw : p.width = .isize) (hv : valid m p n)
    {post : TerminalOut → Prop} {input : Option Bytes}
    (data : wordSource m (key p n) = input)
    (next : After caller link cm m (key p n) post input) :
    RunsV2 (entryProgForBody program caller) post
      (enter link 8 body_8 cm m [key p n]) := by
  cases p
  rename_i aid off w
  change w = .isize at hw
  subst w
  let p : PtrVal := ⟨aid, off, .isize⟩
  refine runsV2_step (evalStepV2_storageLive_callers_immediate_none
    rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive_callers_immediate_none
    rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive_callers_immediate_none
    rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local_callers (cm := cm) (m := m)
    rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok (srcMut := .shared) rfl rfl rfl hv rfl)
    rfl rfl) ?_
  by_cases eight : n.toNat = 8
  · have eq : n = 8 := UInt64.toNat_inj.mp eight
    subst n
    let ⟨id, xs, hid, actual, size, loaded, ok, refs⟩ := load hv
    rw [← data, actual] at next
    have chk : checkValV2 (success xs) ty_21 = true :=
      Bool.and_eq_true_iff.mpr ⟨ok, rfl⟩
    let ⟨read, small⟩ := decode (m := m) ok
    refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl
      rfl (array_copy hv hid loaded ok)
      (writePlaceV2_immediate_ok chk rfl rfl)) ?_
    refine runsV2_step (evalStepV2_storageDead_callers
      rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl
      rfl (unpack ok refs) (writePlaceV2_immediate_ok ok rfl rfl)) ?_
    refine runsV2_step (evalStepV2_storageDead_callers
      rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl
      rfl read (writePlaceV2_immediate_ok (typed small) rfl rfl)) ?_
    refine runsV2_step (evalStepV2_storageDead_callers
      rfl rfl rfl rfl rfl rfl rfl) ?_
    exact next size small
  · rw [← data] at next
    dsimp only [wordSource, key] at next
    rw [ite_eq_right eight] at next
    refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl
      rfl (wrong_size hv eight) rfl) ?_
    refine runsV2_step (evalStepV2_storageDead_callers
      rfl rfl rfl rfl rfl rfl rfl) ?_
    exact runsV2_done (evalStepV2_coreCall_panicked rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (by intro h; cases h) rfl rfl rfl rfl) next

theorem reader : Establishes program 8 body_8 fromWord := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  let ⟨id, off, n, args, hc, hv⟩ :=
    validEntryArgsV2_slice_u8_inv (reqMut := .shared) rfl hq
  let p : PtrVal := ⟨id, off, .isize⟩
  refine ⟨match wordInput q.callerMem (key p n) with
    | none => .aborted q.callerMem
    | some bs => .returned ⟨uint64 (readNat 8 bs), q.callerMem⟩, ?_, ?_⟩
  · unfold fromWord
    rw [args]
    rfl
  rw [args]
  refine run 8 root _ _ p n rfl hv (input := wordInput q.callerMem (key p n))
    rfl ?_
  cases wordInput q.callerMem (key p n) with
  | none =>
    dsimp only [After]
    rw [extractCallerMemory_entry _ hc]
  | some xs =>
    intro _ _
    exact runsV2_done (evalStepV2_return_entry_ok hc rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

end WordDecode
