-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterSpill
import WriterEntry
import WriterFields

namespace WriterSpill
open Trusted.MirAst Trusted.MirSemantics WriterHeap WriterRoots
open Anneal.MirWp Anneal.InitLemmas
open Anneal.MirSymExec.V2.ProgramExec (unsigned_ok)
open TbTrace (Slots Tags slot tag)
open SharedUse (usize)
open WriterEntry (byte)
open LeafRecord (Plain wordBytes wordField)
open Spec (Bytes byteVal arrayVal word)
open PageInput (storage)

private theorem byte_ok (b : BitVec 8) : checkValV2 (byteVal b) byte = true :=
  unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.isLt)

private theorem byte_field (b : BitVec 8) :
    Plain byte (byteVal b) [.init (UInt8.ofBitVec b) none] := by
  have enc : encodeValV2 profileV2TargetEndian byte (byteVal b) =
      .ok [.init (UInt8.ofBitVec b) none] := by
    change (if !checkValV2 (byteVal b) byte then
      Except.error FaultKind.unsupported
      else encodeVal profileV2TargetEndian byte (byteVal b)) = _
    unfold encodeVal
    rw [byte_ok, show checkVal (byteVal b) byte = true from byte_ok b]
    change Except.ok ((encodeUInt profileV2TargetEndian 1
      (BitVec.ofNat 128 b.toNat).toNat).map
        (fun x => AllocByte.init x none)) = _
    rw [bv_toNat_ofNat_of_lt (Nat.lt_trans b.isLt (by decide)),
      LeBytesBridge.encodeUInt_singleton,
      show Nat.mod b.toNat 256 = b.toNat from Nat.mod_eq_of_lt b.isLt]
    exact congrArg (fun x => Except.ok [AllocByte.init x none])
      (UInt8.ofNat_toNat (x := UInt8.ofBitVec b))
  let ⟨_, same, _, dec⟩ :=
    Anneal.MirSymExec.V2.decodeValV2_encodeValV2_int (byte_ok b)
  refine ⟨enc, ?_, rfl⟩
  rw [Except.ok.inj (enc.symm.trans same)]
  exact dec

private theorem array_bytes (bs : Bytes) :
    checkValUniformV2 (fun v => checkValV2 v byte) (bs.map byteVal) = true ∧
    encodeValListWith (encodeValV2 profileV2TargetEndian byte)
      (bs.map byteVal) = .ok (storage bs) ∧
    decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian byte)
      bs.length (storage bs) = .ok (some (bs.map byteVal)) ∧
    tbBytesHaveNoProv (storage bs) = true := by
  induction bs with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons b bs ih =>
    let ⟨good, enc, dec, clean⟩ := ih
    refine ⟨Bool.and_eq_true_iff.mpr ⟨byte_ok b, good⟩, ?_, ?_, clean⟩
    · rw [List.map_cons, encodeValListWith, (byte_field b).encoded, enc]
      rfl
    · change decodeFixedChunks 1 _ (bs.length + 1)
        (.init (UInt8.ofBitVec b) none :: storage bs) = _
      rw [decodeFixedChunks]
      dsimp only [List.take, List.drop]
      rw [(byte_field b).decoded, dec]
      rfl

variable {bs : Bytes} {k n : Nat}

/-- Byte arrays use the same initialized, provenance-free bytes as pages. -/
theorem arrayField (len : bs.length = k) :
    Plain (.array byte k) (arrayVal bs) (storage bs) := by
  subst k
  let ⟨good, enc, dec, clean⟩ := array_bytes bs
  have count : Nat.beq (bs.map byteVal).length bs.length = true := by
    rw [List.length_map, Nat.beq_refl]
  have valid : checkValV2 (arrayVal bs) (.array byte bs.length) = true :=
    Bool.and_eq_true_iff.mpr ⟨count, good⟩
  refine ⟨?_, ?_, clean⟩
  · unfold arrayVal at valid ⊢
    rw [encodeValV2, valid, count]
    exact enc
  · dsimp only [decodeValV2] at dec ⊢
    rw [show layoutOfTyV2 byte = some ⟨1, 0⟩ from rfl]
    dsimp only
    have len : (storage bs).length = bs.length := List.length_map _
    rw [len, Nat.mul_one, Nat.beq_refl, dec]
    rfl

theorem array_layout (k : Nat) :
    layoutOfTyV2 (.array byte k) = some ⟨k, 0⟩ := by
  change some (LayoutData.mk (k * 1) 0) = _
  rw [Nat.mul_one]

theorem array_tags (id k : Nat) (bs : Bytes) (tv : TbTagVal)
    (tags : List MemPtrTag) :
    tbRecordValTags id 0 (.array byte k) (arrayVal bs) tv tags = tags := by
  have seq (off : Nat) (ts : Tags) :
      tbRecordArrayTags id off byte 1 (bs.map byteVal) ts tags = tags := by
    induction bs generalizing off ts with
    | nil => rfl
    | cons b bs ih =>
      cases ts with
      | nil => rfl
      | cons t ts => exact ih (off + 1) ts
  cases tv with
  | seq ts => exact seq 0 ts
  | _ => rfl

variable {m : MemoryState}

private theorem array_owned (m : MemoryState) (id : Nat)
    (len : bs.length = k) :
    recOwnedValidFromV2 m false [id] (.array byte k) (arrayVal bs) =
      .ok () := by
  subst k
  let walk := recOwnedWalkV2 m false
    (recOwnedValidAtV2 m false (m.allocations.length + 1)) none
  have each : recAllValsV2 (fun vis v => walk vis byte v) [id]
      (bs.map byteVal) = .ok [id] := by
    induction bs with
    | nil => rfl
    | cons _ _ ih => exact ih
  have walked : walk [id] (.array byte bs.length) (arrayVal bs) =
      .ok [id] := by
    change (if !Nat.beq (bs.map byteVal).length bs.length then
      Except.error FaultKind.undefined
      else recAllValsV2 (fun vis v => walk vis byte v) [id]
        (bs.map byteVal)) = _
    rw [List.length_map, Nat.beq_refl]
    exact each
  change (match walk [id] (.array byte bs.length) (arrayVal bs) with
    | .ok _ => Except.ok ()
    | .error k => .error k) = _
  rw [walked]

-- Both shared pointer checks read back the entire new allocation.
private theorem check_base {ty : MirTy} {v : Val} {lay : LayoutData}
    {bytes : List AllocByte} (fault : Option Allocation → FaultKind)
    (missing : findAllocation m.nextAllocId m.allocations = none)
    (len : bytes.length = lay.size) (field : Plain ty v bytes)
    (fields : tbArcFieldsValid (memory m lay bytes) ty v bytes = true)
    (owned : recOwnedValidFromV2 (memory m lay bytes) false
      [m.nextAllocId] ty v = .ok ()) :
    let mem := memory m lay bytes
    let id := m.nextAllocId
    (match findAllocation id mem.allocations with
    | none => Except.error (fault none)
    | some a =>
      if !a.live || !isInBounds a 0 lay.size ||
          !isAligned a 0 lay.alignLog2 then .error (fault (some a))
      else tbDecodeOwnedValid mem false [id] ty
        ((a.bytes.drop 0).take lay.size)) = .ok () := by
  dsimp only
  rw [lookup missing]
  dsimp only
  have bound : isInBounds (allocation m.nextAllocId lay bytes)
      0 lay.size = true := by
    dsimp only [isInBounds, allocation]
    rw [Nat.zero_add, len, Nat.ble_self_eq_true]
  rw [bound, aligned]
  change tbDecodeOwnedValid (memory m lay bytes) false [m.nextAllocId]
    ty (bytes.take lay.size) = _
  rw [List.take_of_length_le (Nat.le_of_eq len), tbDecodeOwnedValid,
    field.decoded]
  dsimp only
  rw [fields]
  exact owned

theorem word_valid (missing : findAllocation m.nextAllocId m.allocations = none)
    (bound : n < 2 ^ 64) :
    refValidInMemTb (memory m ⟨8, 3⟩ (wordBytes n)) .shared usize
      (.ptr (pointer m.nextAllocId)) {} none [] = .ok () :=
  check_base (lay := ⟨8, 3⟩) (fun _ => .undefined) missing rfl
    (wordField bound) rfl rfl

theorem array_valid
    (missing : findAllocation m.nextAllocId m.allocations = none)
    (len : bs.length = k) :
    refValidInMemTb (memory m ⟨k, 0⟩ (storage bs)) .shared (.array byte k)
      (.ptr (pointer m.nextAllocId)) {} none [] = .ok () := by
  have size : (storage bs).length = k := (List.length_map _).trans len
  exact check_base (lay := ⟨k * 1, 0⟩)
    (fun a => spanFaultV2 a 0 (k * 1)) missing
    (size.trans (Nat.mul_one k).symm) (arrayField len) rfl (array_owned _ _ len)

variable {s : StateTb} {x : Heap} {tys : List MirTy} {i : Nat} {xs ys : Slots}
  {ts us : Tags}

/-- Borrow a pointer-sized comparison operand in the builder. -/
theorem refWord (dst : Nat) (valid : Valid s.mem x)
    (free : Fresh x s.mem.nextAllocId)
    (missing : findAllocation s.mem.nextAllocId s.mem.allocations = none)
    (clean : ∀ u, u ∈ s.memTags → u.allocId ≠ s.mem.nextAllocId)
    (typeAt : Trusted.MirSemantics.getElem? tys i = some usize)
    (valueAt : Trusted.MirSemantics.getElem? xs i = some (slot (word n)))
    (bound : n < 2 ^ 64)
    (saved : Trusted.MirSemantics.setElem? xs i
      (.indirect ⟨s.mem.nextAllocId, 0⟩) = some ys)
    (cleared : Trusted.MirSemantics.setElem? ts i .none = some us) :
    let id := s.mem.nextAllocId
    let st := state s x.next ⟨8, 3⟩ (wordBytes n)
    ∃ y, evalRvalueTb {} (some dst) tys xs ts (x.apply s) (.ref .shared usize)
        (.ref .shared ⟨i, []⟩) [] =
          .ok (.ptr (pointer id), tag (x.next + 1), ys, us, y.apply st) ∧
      Valid st.mem y ∧ Fork (spill x id 8) y id .shared none ∧
      (y.path id).reader (x.next + 1) :=
  refLocal (lay := ⟨8, 3⟩) dst valid free missing clean typeAt valueAt rfl
    (wordField bound).encoded rfl rfl saved cleared (word_valid missing bound)

/-- Borrow the initialized bytes that supply a slice copy. -/
theorem refArray (dst : Nat) (valid : Valid s.mem x)
    (free : Fresh x s.mem.nextAllocId)
    (missing : findAllocation s.mem.nextAllocId s.mem.allocations = none)
    (clean : ∀ u, u ∈ s.memTags → u.allocId ≠ s.mem.nextAllocId)
    (typeAt : Trusted.MirSemantics.getElem? tys i = some (.array byte k))
    (valueAt : Trusted.MirSemantics.getElem? xs i = some (slot (arrayVal bs)))
    (len : bs.length = k)
    (saved : Trusted.MirSemantics.setElem? xs i
      (.indirect ⟨s.mem.nextAllocId, 0⟩) = some ys)
    (cleared : Trusted.MirSemantics.setElem? ts i .none = some us) :
    let id := s.mem.nextAllocId
    let st := state s x.next ⟨k, 0⟩ (storage bs)
    ∃ y, evalRvalueTb {} (some dst) tys xs ts (x.apply s)
        (.ref .shared (.array byte k)) (.ref .shared ⟨i, []⟩) [] =
          .ok (.ptr (pointer id), tag (x.next + 1), ys, us, y.apply st) ∧
      Valid st.mem y ∧ Fork (spill x id k) y id .shared none ∧
      (y.path id).reader (x.next + 1) :=
  refLocal dst valid free missing clean typeAt valueAt (array_layout k)
    (arrayField len).encoded ((List.length_map _).trans len)
    (array_tags _ _ _ _ _) saved cleared (array_valid missing len)

end WriterSpill
