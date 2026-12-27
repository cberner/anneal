-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.LoopInvV2.Range
public import Anneal.LoopInvV2.Slice
public import Anneal.MirWp.Scalars
public import Anneal.MirWp.V2Memory.RefValidCore

public section

namespace Anneal.LoopInvV2.IntRange

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-!
# Termination of captured `lo..hi` and `lo..=hi` loops over any integer type

`Anneal.LoopInvV2.Range` covers `Range<usize>`, which has its own `MirTy`.
Capture lowers `Range<T>` for every other primitive integer `T`, and
`RangeInclusive<T>` for all of them, to structs. The rules here cover those
structs at every width and signedness.

An index is named by its rank, the number of values of `T` below it
(`rangeRank`), so the measure is a difference of `Nat`s also for signed `T`.
`num w s r` is the value with rank `r`; for unsigned `T` it is `r` itself.

As in `Anneal.LoopInvV2.Range`, the cutpoint is the state just before the
`rangeNext` call, the cursor is the only allocation, and
`Range.callAndBranchAny` checks the call and its `Option` switch against the
captured MIR.
-/

/-- The magnitude of `MIN`, which is the rank of zero in a signed type. -/
noncomputable abbrev half (w : IntWidth) : Nat := Nat.pow 2 (w.bitWidth - 1)

/-- The bits of the value with rank `r`. This and `num` are not reducible, so
that two values are compared by their ranks. Unfolding them first can leave a
sign bit to be compared in unary. -/
@[expose] noncomputable def code (w : IntWidth) (s : Bool) (r : Nat) : Nat :=
  if s then Nat.mod (r + half w) (intWidthModulus w) else r

@[expose] noncomputable def num (w : IntWidth) (s : Bool) (r : Nat) : Val :=
  .scalar ⟨w, s, BitVec.ofNat 128 (code w s r)⟩

/-- `r` is the rank of some value of the index type. -/
abbrev fits (w : IntWidth) (r : Nat) : Prop := r < intWidthModulus w

theorem modulus_pos (w : IntWidth) : 0 < intWidthModulus w := by
  cases w <;> decide

private theorem pow_bitWidth (w : IntWidth) :
    Nat.pow 2 w.bitWidth = intWidthModulus w := by
  cases w <;> rfl

theorem half_add_half (w : IntWidth) : half w + half w = intWidthModulus w := by
  cases w <;> decide

theorem code_lt {w : IntWidth} {s : Bool} {r : Nat} (h : fits w r) :
    code w s r < intWidthModulus w := by
  cases s with
  | false => exact h
  | true => exact Nat.mod_lt _ (modulus_pos w)

theorem bits {w : IntWidth} {s : Bool} {r : Nat} (h : fits w r) :
    (BitVec.ofNat 128 (code w s r)).toNat = code w s r :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (code_lt h)
    (LeBytesBridge.intWidthModulus_le_128 w))

theorem checked {w : IntWidth} {s : Bool} {r : Nat} (h : fits w r) :
    checkValV2 (num w s r) (.int w s) = true :=
  checkVal_scalar_of_toNat_lt (w := w) (s := s) (by rw [bits h]; exact code_lt h)

private theorem trunc {w : IntWidth} {s : Bool} {r : Nat} (h : fits w r) :
    truncateBits w (BitVec.ofNat 128 (code w s r)) = BitVec.ofNat 128 (code w s r) :=
  truncateBits_of_toNat_lt (by rw [bits h]; exact code_lt h)

/-- Flipping the sign bit twice gives back the rank. -/
theorem rank_num {w : IntWidth} {s : Bool} {r : Nat} (h : fits w r) :
    rangeRank ⟨w, s, BitVec.ofNat 128 (code w s r)⟩ = r := by
  unfold rangeRank
  dsimp only
  rw [trunc h, bits h]
  cases s with
  | false => rfl
  | true =>
    rw [pow_bitWidth]
    change Nat.mod (Nat.mod (r + half w) (intWidthModulus w) + half w)
      (intWidthModulus w) = r
    rw [Anneal.InitLemmas.nat_mod_add_mod, Nat.add_assoc, half_add_half,
      Anneal.InitLemmas.nat_add_mod_self_right]
    exact Nat.mod_eq_of_lt h

theorem indexAt {w : IntWidth} {s : Bool} {r : Nat} (h : fits w r) :
    rangeIndexAt w s r = num w s r := by
  cases s with
  | false => rfl
  | true =>
    refine congrArg (fun b => Val.scalar ⟨w, true, b⟩) (bitVec_eq_of_toNat_eq ?_)
    rw [toNat_truncateBits, bits (s := true) h]
    change Nat.mod (Nat.mod (r + half w) (Nat.pow 2 128)) (intWidthModulus w) =
      Nat.mod (r + half w) (intWidthModulus w)
    exact Anneal.InitLemmas.nat_mod_mod_of_dvd (intWidthModulus_dvd_pow_128 w)

/-- The rank of the constant `0`, the usual start of a loop. -/
noncomputable abbrev zeroRank (w : IntWidth) (s : Bool) : Nat :=
  if s then half w else 0

theorem fits_zero (w : IntWidth) (s : Bool) : fits w (zeroRank w s) := by
  cases s with
  | false => exact modulus_pos w
  | true =>
    change half w < intWidthModulus w
    rw [← half_add_half]
    exact Nat.lt_add_of_pos_left (Nat.pow_pos (by decide))

theorem num_zero (w : IntWidth) (s : Bool) :
    .scalar ⟨w, s, BitVec.ofNat 128 0⟩ = num w s (zeroRank w s) := by
  cases s with
  | false => rfl
  | true =>
    refine congrArg (fun r => Val.scalar ⟨w, true, BitVec.ofNat 128 r⟩) ?_
    change 0 = Nat.mod (half w + half w) (intWidthModulus w)
    rw [half_add_half]
    exact (Nat.mod_self _).symm

/-- Every well-formed argument of the index type has a rank, so a proof for
all ranks covers all arguments. -/
theorem exists_rank {w : IntWidth} {s : Bool} {v : Val}
    (h : checkValV2 v (.int w s) = true) : ∃ r, fits w r ∧ v = num w s r := by
  have wf : checkVal v (.int w s) = true := by
    cases v with
    | scalar _ => exact h
    | boxPtr _ len => cases len <;> cases h
    | optionVal o => cases o <;> cases h
    | _ => cases h
  let ⟨x, eq, tr⟩ := checkVal_int_iff.1 wf
  have lt : x.toNat < intWidthModulus w := by
    rw [← tr, toNat_truncateBits]
    exact Nat.mod_lt _ (modulus_pos w)
  have back : BitVec.ofNat 128 x.toNat = x :=
    bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt x.isLt)
  cases s with
  | false =>
    refine ⟨x.toNat, lt, ?_⟩
    change v = Val.scalar ⟨w, false, BitVec.ofNat 128 x.toNat⟩
    rw [back, eq]
  | true =>
    refine ⟨Nat.mod (x.toNat + half w) (intWidthModulus w),
      Nat.mod_lt _ (modulus_pos w), ?_⟩
    have c : code w true (Nat.mod (x.toNat + half w) (intWidthModulus w)) = x.toNat := by
      change Nat.mod (Nat.mod (x.toNat + half w) (intWidthModulus w) + half w)
        (intWidthModulus w) = _
      rw [Anneal.InitLemmas.nat_mod_add_mod, Nat.add_assoc, half_add_half,
        Anneal.InitLemmas.nat_add_mod_self_right]
      exact Nat.mod_eq_of_lt lt
    unfold num
    rw [eq, c, back]

/-! ## The cursor in memory -/

/-- The bytes of the index with rank `r`. -/
noncomputable abbrev enc (w : IntWidth) (s : Bool) (r : Nat) : List AllocByte :=
  (encodeUInt profileV2TargetEndian w.byteSize (code w s r)).map (fun b => .init b none)

private theorem encoded {w : IntWidth} {s : Bool} {r : Nat} (h : fits w r) :
    encodeValV2 profileV2TargetEndian (.int w s) (num w s r) = .ok (enc w s r) := by
  change (if !checkValV2 (num w s r) (.int w s) then Except.error FaultKind.unsupported
    else if !checkVal (num w s r) (.int w s) then Except.error FaultKind.unsupported
    else Except.ok ((encodeUInt profileV2TargetEndian w.byteSize
      (BitVec.ofNat 128 (code w s r)).toNat).map
        (fun b => AllocByte.init b none))) = _
  rw [checked h, show checkVal (num w s r) (.int w s) = true from checked h, bits h]
  rfl

private theorem decoded {w : IntWidth} {s : Bool} {r : Nat} (h : fits w r) :
    decodeValV2 profileV2TargetEndian (.int w s) (enc w s r) =
      .ok (some (num w s r)) := by
  have len : (enc w s r).length = w.byteSize :=
    (LeBytesBridge.list_length_map _ _).trans (LeBytesBridge.encodeUInt_length _ _ _)
  have d := (LeBytesBridge.decodeVal_int_of_initBytes? profileV2TargetEndian w s len
    (LeBytesBridge.initBytes?_map_init _)).1
  rw [LeBytesBridge.decodeUInt_encodeUInt, LeBytesBridge.two_pow_eight_mul_byteSize,
    show Nat.mod (code w s r) (intWidthModulus w) = code w s r from
      Nat.mod_eq_of_lt (code_lt h)] at d
  exact d

/-- One stack allocation holding the cursor. -/
noncomputable abbrev cell (al : Nat) (bytes : List AllocByte) : MemoryState :=
  { nextAllocId := 3, allocations := [
    { allocId := 2, alignLog2 := al, mutability := .mut, bytes := bytes }] }

private theorem fields_cons {bytes : List AllocByte} {off : Nat} {offs : List Nat}
    {ty : MirTy} {tys : List MirTy} {lay : LayoutData} {v : Val} {vs : List Val}
    (hl : layoutOfTyV2 ty = some lay)
    (hv : decodeValV2 profileV2TargetEndian ty ((bytes.drop off).take lay.size) =
      .ok (some v))
    (hvs : decodeStructFieldsV2 profileV2TargetEndian bytes offs tys = .ok (some vs)) :
    decodeStructFieldsV2 profileV2TargetEndian bytes (off :: offs) (ty :: tys) =
      .ok (some (v :: vs)) := by
  change (match layoutOfTyV2 ty with
    | none => .error .unsupported
    | some fl =>
      match decodeValV2 profileV2TargetEndian ty ((bytes.drop off).take fl.size),
          decodeStructFieldsV2 profileV2TargetEndian bytes offs tys with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok none, _ => .ok none
      | _, .ok none => .ok none
      | .ok (some v), .ok (some vs) => .ok (some (v :: vs)) :
      Except FaultKind (Option (List Val))) = _
  rw [hl]
  dsimp only
  rw [hv, hvs]

/-- The layout of a struct does not depend on its nominal id. -/
private theorem struct_layout {id size al : Nat} {offs : List Nat} {fs : List MirTy}
    {spans : List (Nat × Nat)}
    (hs : structFieldSpansV2 size al offs fs = some spans)
    (ok : (Nat.blt size structSizeBound && Nat.ble al 29 &&
      Nat.beq (Nat.mod size (Nat.pow 2 al)) 0 &&
      natSpansPairwiseDisjoint spans) = true) :
    layoutOfTyV2 (.struct_ ⟨id, size, al, offs⟩ fs) = some ⟨size, al⟩ := by
  change (match structFieldSpansV2 size al offs fs with
    | none => none
    | some spans =>
      if Nat.blt size structSizeBound && Nat.ble al 29 &&
          Nat.beq (Nat.mod size (Nat.pow 2 al)) 0 && natSpansPairwiseDisjoint spans then
        some ⟨size, al⟩
      else none : Option LayoutData) = _
  rw [hs]
  dsimp only
  rw [ok]
  rfl

private theorem struct_decoded {id size al : Nat} {offs : List Nat} {fs : List MirTy}
    {bytes : List AllocByte} {vs : List Val}
    (hl : layoutOfTyV2 (.struct_ ⟨id, size, al, offs⟩ fs) = some ⟨size, al⟩)
    (len : Nat.beq bytes.length size = true)
    (hvs : decodeStructFieldsV2 profileV2TargetEndian bytes offs fs = .ok (some vs)) :
    decodeValV2 profileV2TargetEndian (.struct_ ⟨id, size, al, offs⟩ fs) bytes =
      .ok (some (.tuple vs)) := by
  change (match layoutOfTyV2 (.struct_ ⟨id, size, al, offs⟩ fs) with
    | none => .error .unsupported
    | some lay =>
      if !Nat.beq bytes.length lay.size then .error .unsupported
      else
        match decodeStructFieldsV2 profileV2TargetEndian bytes offs fs with
        | .error k => .error k
        | .ok none => .ok none
        | .ok (some vs) => .ok (some (.tuple vs)) : Except FaultKind (Option Val)) = _
  rw [hl]
  dsimp only
  rw [len, hvs]
  rfl

-- An integer range has no borrowed fields or Take budget. Check these
-- conditions at both concrete layouts before using the shared cell rules.
private def Plain (m : MemoryState) (ty : MirTy) (v : Val) : Prop :=
  unsupportedSizedRefV2 ty = false ∧
  isByteViewV2 ty = false ∧ keyBufferLoansV2 m ty v = .ok [] ∧
  isBufferCursorV2 ty = false

private theorem notService (l : StructLayout) (fs : List MirTy)
    (h : (fs.drop (fs.take (fs.length - 2)).length).all isServiceFieldV2 = false) :
    isServiceBufferV2 (.struct_ l fs) = false := by
  rw [isServiceBufferV2]
  rw [h, Bool.and_false]
  rfl

/-- A plain cursor occupying the entire cell is a valid mutable receiver. -/
private theorem cell_valid {id size al : Nat} {offs : List Nat} {fs : List MirTy}
    {bytes : List AllocByte} {vs : List Val}
    (hl : layoutOfTyV2 (.struct_ ⟨id, size, al, offs⟩ fs) = some ⟨size, al⟩)
    (plain : Plain (cell al bytes) (.struct_ ⟨id, size, al, offs⟩ fs) (.tuple vs))
    (freeze : tyContainsUnsafeCellOrAtomic (.struct_ ⟨id, size, al, offs⟩ fs) = false)
    (len : Nat.beq bytes.length size = true)
    (sized : Nat.blt 0 size = true)
    (whole : (bytes.drop 0).take size = bytes)
    (place : (!isInBounds
        { allocId := 2, alignLog2 := al, mutability := .mut, bytes := bytes } 0 size ||
      !isAligned
        { allocId := 2, alignLog2 := al, mutability := .mut, bytes := bytes } 0 al) = false)
    (hvs : decodeStructFieldsV2 profileV2TargetEndian bytes offs fs = .ok (some vs))
    (owned : recOwnedValidFromV2 (cell al bytes) true [2]
      (.struct_ ⟨id, size, al, offs⟩ fs) (.tuple vs) = .ok ()) :
    refValidInMem (cell al bytes) .mut (.struct_ ⟨id, size, al, offs⟩ fs)
      (.ptr Range.ptr) = .ok () := by
  have dec := struct_decoded hl len hvs
  have found : findAllocation 2 (cell al bytes).allocations =
      some { allocId := 2, alignLog2 := al, mutability := .mut, bytes := bytes } := rfl
  rw [V2Memory.Internal.refValidInMem_ptr_eq _ _ _ _ rfl]
  unfold V2Memory.Internal.refPtrBody
  rw [show isKeyEnumReceiverV2 (.struct_ ⟨id, size, al, offs⟩ fs) = false from rfl,
    plain.1, hl]
  dsimp only
  rw [found]
  dsimp only
  rw [show (!true || !isInBounds _ (UInt64.toNat 0) size ||
    !isAligned _ (UInt64.toNat 0) al) = false from place, sized, freeze]
  rw [show (UInt64.toNat 0) = 0 from rfl, whole, dec]
  dsimp only
  rw [plain.2.1, plain.2.2.1]
  exact owned

/-- `Iterator::next` through `&mut` to such a cursor steps the decoded fields.
A step that yields nothing leaves the memory alone; any other step stores the
new fields. -/
private theorem next_cell {id size al : Nat} {offs : List Nat} {fs : List MirTy}
    {bytes : List AllocByte} {vs : List Val}
    {step : Val → Except FaultKind (Val × Val)}
    {store : MemPlace → Val → Except FaultKind MemoryState}
    (hl : layoutOfTyV2 (.struct_ ⟨id, size, al, offs⟩ fs) = some ⟨size, al⟩)
    (plain : Plain (cell al bytes) (.struct_ ⟨id, size, al, offs⟩ fs) (.tuple vs))
    (freeze : tyContainsUnsafeCellOrAtomic (.struct_ ⟨id, size, al, offs⟩ fs) = false)
    (len : Nat.beq bytes.length size = true)
    (sized : Nat.blt 0 size = true)
    (whole : (bytes.drop 0).take size = bytes)
    (place : (!isInBounds
        { allocId := 2, alignLog2 := al, mutability := .mut, bytes := bytes } 0 size ||
      !isAligned
        { allocId := 2, alignLog2 := al, mutability := .mut, bytes := bytes } 0 al) = false)
    (hvs : decodeStructFieldsV2 profileV2TargetEndian bytes offs fs = .ok (some vs))
    (owned : recOwnedValidFromV2 (cell al bytes) true [2]
      (.struct_ ⟨id, size, al, offs⟩ fs) (.tuple vs) = .ok ()) :
    (∀ v, step (.tuple vs) = .ok (.optionVal none, v) →
      execIteratorNext (cell al bytes) (.struct_ ⟨id, size, al, offs⟩ fs) Range.ptr step
        store = .ok (.optionVal none, cell al bytes)) ∧
    (∀ x v m, step (.tuple vs) = .ok (.optionVal (some x), v) →
      store Range.point v = .ok m →
      execIteratorNext (cell al bytes) (.struct_ ⟨id, size, al, offs⟩ fs) Range.ptr step
        store = .ok (.optionVal (some x), m)) := by
  have dec := struct_decoded hl len hvs
  have nonzero : Nat.beq size 0 = false := by
    cases size with
    | zero => cases sized
    | succ _ => rfl
  have found : findAllocation 2 (cell al bytes).allocations =
      some { allocId := 2, alignLog2 := al, mutability := .mut, bytes := bytes } := rfl
  have valid := cell_valid hl plain freeze len sized whole place hvs owned
  have loaded : loadMutSwapEndpointV2 (cell al bytes) (.struct_ ⟨id, size, al, offs⟩ fs)
      ⟨size, al⟩ Range.ptr = .ok (some Range.point, .tuple vs) := by
    unfold loadMutSwapEndpointV2 loadIndirectV2 readBytes
    dsimp only
    rw [found, hl]
    dsimp only
    rw [show (!true || !isInBounds _ (UInt64.toNat 0) size ||
      !isAligned _ (UInt64.toNat 0) al) = false from place, sized, nonzero]
    change (match decodeValV2 profileV2TargetEndian (.struct_ ⟨id, size, al, offs⟩ fs)
        ((bytes.drop 0).take size) with
      | .error k => .error k
      | .ok none => .error .undefined
      | .ok (some v) => .ok (some Range.point, v) : Except FaultKind (Option MemPlace × Val)) = _
    rw [whole, dec]
  constructor
  · intro v hstep
    unfold execIteratorNext
    rw [valid, hl]
    dsimp only
    rw [loaded]
    dsimp only
    rw [hstep]
    exact Slice.onEmpty_plain (.struct_ ⟨id, size, al, offs⟩ fs) (.tuple vs)
      (match store Range.point v with
       | .error k => .error k
       | .ok m1 => .ok (.optionVal none, m1))
      (.ok (.optionVal none, cell al bytes)) plain.2.2.2
  · intro x v m hstep hstore
    unfold execIteratorNext
    rw [valid, hl]
    dsimp only
    rw [loaded]
    dsimp only
    rw [hstep]
    dsimp only
    rw [hstore]

private theorem stored {al : Nat} {bytes : List AllocByte} {ty : MirTy} {v : Val}
    {enc' : List AllocByte} {lay : LayoutData} {off : Nat}
    (hl : layoutOfTyV2 ty = some lay)
    (he : encodeValV2 profileV2TargetEndian ty v = .ok enc')
    (hw : writeBytes (cell al bytes) ⟨2, off⟩ lay.alignLog2 enc' =
      .ok (cell al (bytes.take off ++ enc' ++ bytes.drop (off + enc'.length)))) :
    storeIndirectV2 (cell al bytes) ty ⟨2, off⟩ v =
      .ok (cell al (bytes.take off ++ enc' ++ bytes.drop (off + enc'.length))) := by
  unfold storeIndirectV2
  rw [hl]
  dsimp only
  rw [he]
  exact hw

/-! ## `lo..hi` -/

/-- `Range<T>` as captured for `T != usize`. -/
noncomputable abbrev halfOpen (id : Nat) (w : IntWidth) (s : Bool) : MirTy :=
  .struct_ ⟨id, 2 * w.byteSize, (intLayout w).alignLog2, [0, w.byteSize]⟩
    [.int w s, .int w s]

private theorem halfOpen_plain (id : Nat) (w : IntWidth) (s : Bool)
    (m : MemoryState) (v : Val) : Plain m (halfOpen id w s) v := by
  have ns : isServiceBufferV2 (halfOpen id w s) = false := notService _ _ rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases w <;> cases s <;> rfl
  · cases w <;> rfl
  · unfold keyBufferLoansV2 isBufferViewV2
    rw [ns]
    cases w <;> cases s <;> rfl
  · cases w <;> rfl

/-- The cursor `i..n` on the stack at the polling site. -/
noncomputable abbrev mem (w : IntWidth) (s : Bool) (i n : Nat) : MemoryState :=
  cell (intLayout w).alignLog2 (enc w s i ++ enc w s n)

theorem halfOpen_layout (id : Nat) (w : IntWidth) (s : Bool) :
    layoutOfTyV2 (halfOpen id w s) =
      some ⟨2 * w.byteSize, (intLayout w).alignLog2⟩ := by
  cases w <;> exact struct_layout rfl rfl

private theorem halfOpen_fields {i n : Nat} {w : IntWidth} {s : Bool}
    (hi : fits w i) (hn : fits w n) :
    decodeStructFieldsV2 profileV2TargetEndian (enc w s i ++ enc w s n)
      [0, w.byteSize] [.int w s, .int w s] = .ok (some [num w s i, num w s n]) := by
  have first : ((enc w s i ++ enc w s n).drop 0).take (intLayout w).size = enc w s i := by
    cases w <;> rfl
  have second : ((enc w s i ++ enc w s n).drop w.byteSize).take (intLayout w).size =
      enc w s n := by
    cases w <;> rfl
  refine fields_cons (lay := intLayout w) rfl (by rw [first]; exact decoded hi) ?_
  exact fields_cons (lay := intLayout w) rfl (by rw [second]; exact decoded hn) rfl

private theorem halfOpen_store {i j n id : Nat} {w : IntWidth} {s : Bool}
    (hj : fits w j) :
    storeRangeProgress (mem w s i n) (halfOpen id w s) Range.point
      (.tuple [num w s j, num w s n]) = .ok (mem w s j n) := by
  change storeIndirectV2 (mem w s i n) (.int w s) ⟨2, 0⟩ (num w s j) = _
  rw [stored (lay := intLayout w) rfl (encoded hj) (by cases w <;> rfl)]
  cases w <;> rfl

/-- `next` steps between the ranks of the bounds. -/
private theorem halfOpen_ranks {i n : Nat} {w : IntWidth} {s : Bool}
    (hi : fits w i) (hn : fits w n) :
    intRangeIteratorNextValue (.tuple [num w s i, num w s n]) =
      match rangeIteratorStep false false false i n with
      | none => .ok (.optionVal none, .tuple [num w s i, num w s n])
      | some (item, a, b, _) =>
        .ok (.optionVal (some (rangeIndexAt w s item)),
          .tuple [rangeIndexAt w s a, rangeIndexAt w s b]) := by
  unfold intRangeIteratorNextValue intRangeNextValue num
  dsimp only
  rw [rank_num hi, rank_num hn]
  rfl

private theorem halfOpen_step {i n : Nat} {w : IntWidth} {s : Bool}
    (hi : fits w i) (hn : fits w n) :
    intRangeIteratorNextValue (.tuple [num w s i, num w s n]) =
      if Nat.blt i n then
        .ok (.optionVal (some (num w s i)), .tuple [num w s (i + 1), num w s n])
      else .ok (.optionVal none, .tuple [num w s i, num w s n]) := by
  rw [halfOpen_ranks hi hn]
  unfold rangeIteratorStep
  cases h : Nat.blt i n with
  | false => simp
  | true =>
    have hj : fits w (i + 1) := Nat.lt_of_le_of_lt (lt_of_blt_true h) hn
    simp [indexAt hi, indexAt hj, indexAt hn, num]

/-- Stated for any memory, so that the kernel compares the two sides without
running the iterator. -/
private theorem halfOpen_call (m : MemoryState) (id : Nat) (w : IntWidth) (s : Bool) :
    execCoreCallWithMemOutcome m .rangeNext
        [(.ref .mut (halfOpen id w s), .ptr Range.ptr)] (.option (.int w s)) =
      CoreCallOutcome.ofExcept (execIteratorNext m (halfOpen id w s) Range.ptr
        intRangeIteratorNextValue (storeRangeProgress m (halfOpen id w s))) := by
  cases w <;> cases s <;> rfl

/-- One poll of `i..n`: `Some(i)` while `i < n`, and `None` after that. -/
theorem poll {id i n : Nat} {w : IntWidth} {s : Bool}
    (hi : fits w i) (hn : fits w n) :
    execCoreCallWithMemOutcome (mem w s i n) .rangeNext
        [(.ref .mut (halfOpen id w s), .ptr Range.ptr)] (.option (.int w s)) =
      if Nat.blt i n then .ok (.optionVal (some (num w s i))) (mem w s (i + 1) n)
      else .ok (.optionVal none) (mem w s i n) := by
  have next := next_cell (vs := [num w s i, num w s n])
    (step := intRangeIteratorNextValue)
    (store := storeRangeProgress (mem w s i n) (halfOpen id w s))
    (halfOpen_layout id w s) (halfOpen_plain id w s _ _)
    rfl (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (halfOpen_fields hi hn) (by cases w <;> rfl)
  have step := halfOpen_step (s := s) hi hn
  rw [halfOpen_call]
  cases h : Nat.blt i n with
  | false =>
    rw [h] at step
    rw [next.1 _ step]
    rfl
  | true =>
    have hj : fits w (i + 1) := Nat.lt_of_le_of_lt (lt_of_blt_true h) hn
    rw [h] at step
    rw [next.2 _ _ _ step (halfOpen_store hj)]
    rfl

/-- The loop rule for `lo..n`. `site` is `Range.callAndBranchAny` at the call.
The body starts with the cursor already advanced, and may compute any new
accumulator. -/
theorem runs {X : Type} {p : Program} {post : TerminalOut → Prop}
    {id n : Nat} {w : IntWidth} {s : Bool} (hn : fits w n)
    (head : Nat → X → State) (after : Nat → X → Option Val → State)
    (site : ∀ i j x v,
      execCoreCallWithMemOutcome (mem w s i n) .rangeNext
          [(.ref .mut (halfOpen id w s), .ptr Range.ptr)] (.option (.int w s)) =
        .ok (.optionVal v) (mem w s j n) →
      checkValV2 (.optionVal v) (.option (.int w s)) = true →
      RunsToV2 p (head i x) (after j x v))
    (exit : ∀ i, n ≤ i → ∀ x, RunsV2 p post (after i x none))
    (body : ∀ i, i < n → ∀ x, ∃ y,
      RunsToV2 p (after (i + 1) x (some (num w s i))) (head (i + 1) y)) :
    ∀ i, fits w i → ∀ x, RunsV2 p post (head i x) := by
  have go : ∀ k i, n ≤ i + k → fits w i → ∀ x, RunsV2 p post (head i x) := by
    intro k
    induction k with
    | zero =>
      intro i le hi x
      have done : Nat.blt i n = false :=
        (Anneal.InitLemmas.nat_blt_false_iff i n).2 le
      refine runsToV2_runsV2 (site i i x none ?_ rfl) (exit i le x)
      rw [poll hi hn, done]
      rfl
    | succ k ih =>
      intro i le hi x
      cases h : Nat.blt i n with
      | false =>
        refine runsToV2_runsV2 (site i i x none ?_ rfl)
          (exit i ((Anneal.InitLemmas.nat_blt_false_iff i n).1 h) x)
        rw [poll hi hn, h]
        rfl
      | true =>
        have lt : i < n := lt_of_blt_true h
        let ⟨y, path⟩ := body i lt x
        refine runsToV2_runsV2 (site i (i + 1) x (some (num w s i)) ?_ (checked hi))
          (runsToV2_runsV2 path (ih (i + 1) ?_ (Nat.lt_of_le_of_lt lt hn) y))
        · rw [poll hi hn, h]
          rfl
        · rw [Nat.succ_add]
          exact le
  intro i hi
  exact go n i (Nat.le_add_left n i) hi

/-! ## `lo..=hi` -/

/-- `rustc` puts the exhausted flag of a one-byte `RangeInclusive` first. -/
noncomputable abbrev closedOffsets (w : IntWidth) : List Nat :=
  match w with
  | .i8 => [1, 2, 0]
  | .i16 | .i32 | .i64 | .i128 | .isize => [0, w.byteSize, 2 * w.byteSize]

/-- `RangeInclusive<T>` as captured. -/
noncomputable abbrev closed (id : Nat) (w : IntWidth) (s : Bool) : MirTy :=
  .struct_ ⟨id, 3 * w.byteSize, (intLayout w).alignLog2, closedOffsets w⟩
    [.int w s, .int w s, .bool]

private theorem closed_plain (id : Nat) (w : IntWidth) (s : Bool)
    (m : MemoryState) (v : Val) : Plain m (closed id w s) v := by
  have ns : isServiceBufferV2 (closed id w s) = false := notService _ _ rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases w <;> cases s <;> rfl
  · cases w <;> rfl
  · unfold keyBufferLoansV2 isBufferViewV2
    rw [ns]
    cases w <;> cases s <;> rfl
  · cases w <;> rfl

noncomputable abbrev flag (done : Bool) : AllocByte :=
  .init (if done then 1 else 0) none

/-- The bytes of the cursor `i..=n`. The padding after the flag stays
uninitialized. -/
noncomputable abbrev closedBytes (w : IntWidth) (s : Bool) (i n : Nat) (done : Bool) :
    List AllocByte :=
  match w with
  | .i8 => flag done :: (enc .i8 s i ++ enc .i8 s n)
  | .i16 | .i32 | .i64 | .i128 | .isize => enc w s i ++ enc w s n ++
      (flag done :: List.replicate (w.byteSize - 1) .uninit)

/-- The cursor `i..=n` on the stack at the polling site. -/
noncomputable abbrev closedMem (w : IntWidth) (s : Bool) (i n : Nat) (done : Bool) :
    MemoryState :=
  cell (intLayout w).alignLog2 (closedBytes w s i n done)

private theorem flag_decoded (done : Bool) :
    decodeValV2 profileV2TargetEndian .bool [flag done] = .ok (some (.bool done)) := by
  cases done <;> rfl

theorem closed_layout (id : Nat) (w : IntWidth) (s : Bool) :
    layoutOfTyV2 (closed id w s) =
      some ⟨3 * w.byteSize, (intLayout w).alignLog2⟩ := by
  cases w <;> exact struct_layout rfl rfl

private theorem closed_fields {i n : Nat} {w : IntWidth} {s done : Bool}
    (hi : fits w i) (hn : fits w n) :
    decodeStructFieldsV2 profileV2TargetEndian (closedBytes w s i n done)
      (closedOffsets w) [.int w s, .int w s, .bool] =
        .ok (some [num w s i, num w s n, .bool done]) := by
  have di := decoded (s := s) hi
  have dn := decoded (s := s) hn
  have df := flag_decoded done
  cases w <;>
  · refine fields_cons (lay := intLayout _) rfl di ?_
    refine fields_cons (lay := intLayout _) rfl dn ?_
    exact fields_cons (lay := ⟨1, 0⟩) rfl df rfl

private theorem closed_store_start {i j n id : Nat} {w : IntWidth} {s : Bool}
    (hj : fits w j) :
    storeRangeProgress (closedMem w s i n false) (closed id w s) Range.point
      (.tuple [num w s j, num w s n, .bool false]) = .ok (closedMem w s j n false) := by
  have e := encoded (s := s) hj
  cases w <;>
  · refine (stored (lay := intLayout _) rfl e rfl).trans ?_
    rfl

private theorem closed_store_flag {i n id : Nat} {w : IntWidth} {s : Bool} :
    storeRangeProgress (closedMem w s i n false) (closed id w s) Range.point
      (.tuple [num w s i, num w s n, .bool true]) = .ok (closedMem w s i n true) := by
  cases w <;> rfl

/-- The step of `RangeInclusive<T>`. That of `usize` is a rule of its own, which
takes the bits of a bound for its rank. -/
private noncomputable def closedNext (w : IntWidth) (s : Bool) :
    Val → Except FaultKind (Val × Val) :=
  match IntWidth.beq w .isize && !s with
  | true => rangeIteratorNextValue
  | false => intRangeIteratorNextValue

/-- As `halfOpen_ranks`, for a range that is not exhausted. -/
private theorem closed_ranks {i n : Nat} {w : IntWidth} {s : Bool}
    (hi : fits w i) (hn : fits w n) :
    closedNext w s (.tuple [num w s i, num w s n, .bool false]) =
      match rangeIteratorStep true false false i n with
      | none => .ok (.optionVal none, .tuple [num w s i, num w s n, .bool false])
      | some (item, a, b, flag) =>
        .ok (.optionVal (some (rangeIndexAt w s item)),
          .tuple [rangeIndexAt w s a, rangeIndexAt w s b, .bool flag]) := by
  have ranks : intRangeIteratorNextValue (.tuple [num w s i, num w s n, .bool false]) =
      match rangeIteratorStep true false false i n with
      | none => .ok (.optionVal none, .tuple [num w s i, num w s n, .bool false])
      | some (item, a, b, flag) =>
        .ok (.optionVal (some (rangeIndexAt w s item)),
          .tuple [rangeIndexAt w s a, rangeIndexAt w s b, .bool flag]) := by
    unfold intRangeIteratorNextValue intRangeNextValue num
    dsimp only
    rw [rank_num hi, rank_num hn]
    rfl
  cases w with
  | isize =>
    cases s with
    | true => exact ranks
    | false =>
      rw [show closedNext .isize false = rangeIteratorNextValue from rfl]
      unfold rangeIteratorNextValue rangeNextValue num
      dsimp only
      rw [bits (s := false) hi, bits (s := false) hn]
      rfl
  | _ => exact ranks

private theorem closed_step {i n : Nat} {w : IntWidth} {s : Bool}
    (hi : fits w i) (hn : fits w n) :
    closedNext w s (.tuple [num w s i, num w s n, .bool false]) =
      if Nat.blt i n then
        .ok (.optionVal (some (num w s i)),
          .tuple [num w s (i + 1), num w s n, .bool false])
      else if Nat.beq i n then
        .ok (.optionVal (some (num w s i)), .tuple [num w s i, num w s n, .bool true])
      else .ok (.optionVal none, .tuple [num w s i, num w s n, .bool false]) := by
  rw [closed_ranks hi hn]
  unfold rangeIteratorStep
  cases h : Nat.blt i n with
  | true =>
    have hj : fits w (i + 1) := Nat.lt_of_le_of_lt (lt_of_blt_true h) hn
    simp [indexAt hi, indexAt hj, indexAt hn, num]
  | false =>
    cases e : Nat.beq i n with
    | false => simp
    | true => simp [indexAt hi, indexAt hn, num]

private theorem closed_call (m : MemoryState) (id : Nat) (w : IntWidth) (s : Bool) :
    execCoreCallWithMemOutcome m .rangeNext
        [(.ref .mut (closed id w s), .ptr Range.ptr)] (.option (.int w s)) =
      CoreCallOutcome.ofExcept (execIteratorNext m (closed id w s) Range.ptr
        (closedNext w s) (storeRangeProgress m (closed id w s))) := by
  cases w <;> cases s <;> rfl

private theorem closed_next {id i n : Nat} {w : IntWidth} {s done : Bool}
    (hi : fits w i) (hn : fits w n) :
    (∀ v, closedNext w s (.tuple [num w s i, num w s n, .bool done]) =
        .ok (.optionVal none, v) →
      execIteratorNext (closedMem w s i n done) (closed id w s) Range.ptr
        (closedNext w s)
        (storeRangeProgress (closedMem w s i n done) (closed id w s)) =
          .ok (.optionVal none, closedMem w s i n done)) ∧
    (∀ x v m, closedNext w s (.tuple [num w s i, num w s n, .bool done]) =
        .ok (.optionVal (some x), v) →
      storeRangeProgress (closedMem w s i n done) (closed id w s) Range.point v = .ok m →
      execIteratorNext (closedMem w s i n done) (closed id w s) Range.ptr
        (closedNext w s)
        (storeRangeProgress (closedMem w s i n done) (closed id w s)) =
          .ok (.optionVal (some x), m)) :=
  next_cell (vs := [num w s i, num w s n, .bool done])
    (closed_layout id w s) (closed_plain id w s _ _)
    rfl (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (closed_fields hi hn) (by cases w <;> rfl)

/-- One poll of `i..=n`: `Some(i)` while `i <= n`, setting the flag instead of
advancing at `i = n`, and `None` after that. -/
theorem closed_poll {id i n : Nat} {w : IntWidth} {s : Bool}
    (hi : fits w i) (hn : fits w n) :
    execCoreCallWithMemOutcome (closedMem w s i n false) .rangeNext
        [(.ref .mut (closed id w s), .ptr Range.ptr)] (.option (.int w s)) =
      if Nat.blt i n then
        .ok (.optionVal (some (num w s i))) (closedMem w s (i + 1) n false)
      else if Nat.beq i n then
        .ok (.optionVal (some (num w s i))) (closedMem w s i n true)
      else .ok (.optionVal none) (closedMem w s i n false) := by
  have next := closed_next (id := id) (s := s) (done := false) hi hn
  have step := closed_step (s := s) hi hn
  rw [closed_call]
  cases h : Nat.blt i n with
  | true =>
    have hj : fits w (i + 1) := Nat.lt_of_le_of_lt (lt_of_blt_true h) hn
    rw [h] at step
    rw [next.2 _ _ _ step (closed_store_start hj)]
    rfl
  | false =>
    rw [h] at step
    cases e : Nat.beq i n with
    | false =>
      rw [e] at step
      rw [next.1 _ step]
      rfl
    | true =>
      rw [e] at step
      rw [next.2 _ _ _ step closed_store_flag]
      rfl

/-- An exhausted inclusive range stays exhausted. -/
theorem closed_poll_exhausted {id i n : Nat} {w : IntWidth} {s : Bool}
    (hi : fits w i) (hn : fits w n) :
    execCoreCallWithMemOutcome (closedMem w s i n true) .rangeNext
        [(.ref .mut (closed id w s), .ptr Range.ptr)] (.option (.int w s)) =
      .ok (.optionVal none) (closedMem w s i n true) := by
  rw [closed_call, (closed_next hi hn).1 (.tuple [num w s i, num w s n, .bool true])
    (by cases w <;> cases s <;> rfl)]
  rfl

/-- The loop rule for `lo..=n`. The state also names the exhausted flag. The
body does not learn whether the item was the last one. -/
theorem runsClosed {X : Type} {p : Program} {post : TerminalOut → Prop}
    {id n : Nat} {w : IntWidth} {s : Bool} (hn : fits w n)
    (head : Nat → Bool → X → State) (after : Nat → Bool → X → Option Val → State)
    (site : ∀ i d j e x v,
      execCoreCallWithMemOutcome (closedMem w s i n d) .rangeNext
          [(.ref .mut (closed id w s), .ptr Range.ptr)] (.option (.int w s)) =
        .ok (.optionVal v) (closedMem w s j n e) →
      checkValV2 (.optionVal v) (.option (.int w s)) = true →
      RunsToV2 p (head i d x) (after j e x v))
    (exit : ∀ i d x, RunsV2 p post (after i d x none))
    (body : ∀ i, i ≤ n → ∀ j, fits w j → ∀ d x, ∃ y,
      RunsToV2 p (after j d x (some (num w s i))) (head j d y)) :
    ∀ i, fits w i → ∀ x, RunsV2 p post (head i false x) := by
  have last : ∀ i, fits w i → ∀ x, RunsV2 p post (head i true x) := fun i hi x =>
    runsToV2_runsV2 (site i true i true x none (closed_poll_exhausted hi hn) rfl)
      (exit i true x)
  have go : ∀ k i, n ≤ i + k → fits w i → ∀ x, RunsV2 p post (head i false x) := by
    intro k
    induction k with
    | zero =>
      intro i le hi x
      have lt : Nat.blt i n = false :=
        (Anneal.InitLemmas.nat_blt_false_iff i n).2 le
      cases e : Nat.beq i n with
      | false =>
        refine runsToV2_runsV2 (site i false i false x none ?_ rfl) (exit i false x)
        rw [closed_poll hi hn, lt, e]
        rfl
      | true =>
        let ⟨y, path⟩ := body i (Nat.le_of_eq (Nat.eq_of_beq_eq_true e)) i hi true x
        refine runsToV2_runsV2
          (site i false i true x (some (num w s i)) ?_ (checked hi))
          (runsToV2_runsV2 path (last i hi y))
        rw [closed_poll hi hn, lt, e]
        rfl
    | succ k ih =>
      intro i le hi x
      cases lt : Nat.blt i n with
      | false =>
        cases e : Nat.beq i n with
        | false =>
          refine runsToV2_runsV2 (site i false i false x none ?_ rfl) (exit i false x)
          rw [closed_poll hi hn, lt, e]
          rfl
        | true =>
          let ⟨y, path⟩ := body i (Nat.le_of_eq (Nat.eq_of_beq_eq_true e)) i hi true x
          refine runsToV2_runsV2
            (site i false i true x (some (num w s i)) ?_ (checked hi))
            (runsToV2_runsV2 path (last i hi y))
          rw [closed_poll hi hn, lt, e]
          rfl
      | true =>
        have hlt : i < n := lt_of_blt_true lt
        have hj : fits w (i + 1) := Nat.lt_of_le_of_lt hlt hn
        let ⟨y, path⟩ := body i (Nat.le_of_lt hlt) (i + 1) hj false x
        refine runsToV2_runsV2
          (site i false (i + 1) false x (some (num w s i)) ?_ (checked hi))
          (runsToV2_runsV2 path (ih (i + 1) ?_ hj y))
        · rw [closed_poll hi hn, lt]
          rfl
        · rw [Nat.succ_add]
          exact le
  intro i hi
  exact go n i (Nat.le_add_left n i) hi

/-! ## Setting up the cursor

These lemmas take the width and signedness explicitly. Inferring them from the
captured layout would ask Lean to solve `2 * w.byteSize = 8` for `w`. -/

/-- The first `&mut` of a struct cursor local moves it to the stack cell. -/
private theorem promoted {tys : List MirTy} {l l' : List LocalSlot} {lid : LocalId}
    {ty : MirTy} {v : Val} {size al : Nat} {bytes : List AllocByte}
    (hTy : Trusted.MirSemantics.getElem? tys lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.immediate (some v)))
    (hl : layoutOfTyV2 ty = some ⟨size, al⟩)
    (he : encodeValV2 profileV2TargetEndian ty v = .ok bytes)
    (hw : writeBytes (cell al (List.replicate size .uninit)) Range.point al bytes =
      .ok (cell al bytes))
    (hSet : Trusted.MirSemantics.setElem? l lid (.indirect Range.point) = some l') :
    promoteLocalToMemory tys l entryMemory lid = .ok (ty, Range.point, l', cell al bytes) := by
  unfold promoteLocalToMemory
  rw [hTy, hSlot]
  dsimp only
  rw [hl]
  have st : storeIndirectV2 (cell al (List.replicate size .uninit)) ty Range.point v =
      .ok (cell al bytes) := by
    unfold storeIndirectV2
    rw [hl]
    dsimp only
    rw [he]
    exact hw
  change (match storeIndirectV2 (cell al (List.replicate size .uninit)) ty Range.point v with
    | .error k => .error k
    | .ok mem2 =>
      match Trusted.MirSemantics.setElem? l lid (.indirect Range.point) with
      | some locals1 => .ok (ty, Range.point, locals1, mem2)
      | none => .error .unsupported :
        Except FaultKind (MirTy × MemPlace × List LocalSlot × MemoryState)) = _
  rw [st, hSet]

private theorem borrowed {tys : List MirTy} {l l' : List LocalSlot} {lid : LocalId}
    {m : MemoryState} {ty : MirTy} {vts : List VTableDesc}
    (hp : promoteLocalToMemory tys l entryMemory lid = .ok (ty, Range.point, l', m))
    (hv : refValidInMem m .mut ty (.ptr Range.ptr) = .ok ())
    (heq : MirTy.beq (.ref .mut ty) (.ref .mut ty) = true) :
    evalRvalueV2 tys l entryMemory (.ref .mut ty) (.ref .mut ⟨lid, []⟩) vts =
      .ok (.ptr Range.ptr, l', m) := by
  change evalRefRvalueV2 tys l entryMemory (.ref .mut ty) .mut ⟨lid, []⟩ vts = _
  unfold evalRefRvalueV2
  dsimp only
  rw [hp]
  dsimp only
  rw [heq, ite_bool_false (rfl : (!true) = false)]
  change (match refValidInMem m .mut ty (.ptr Range.ptr) with
    | .error k => .error k
    | .ok () => .ok (.ptr Range.ptr, l', m) :
      Except FaultKind (Val × List LocalSlot × MemoryState)) = _
  rw [hv]

private theorem reborrowed {tys : List MirTy} {l : List LocalSlot} {lid : LocalId}
    {m : MemoryState} {ty : MirTy} {vts : List VTableDesc}
    (hTy : Trusted.MirSemantics.getElem? tys lid = some (.ref .mut ty))
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.immediate (some (.ptr Range.ptr))))
    (hv : refValidInMemWithVTables vts m .mut ty (.ptr Range.ptr) = .ok ())
    (heq : MirTy.beq (.ref .mut ty) (.ref .mut ty) = true) :
    evalRvalueV2 tys l m (.ref .mut ty) (.ref .mut ⟨lid, [.deref]⟩) vts =
      .ok (.ptr Range.ptr, l, m) := by
  change evalRefRvalueV2 tys l m (.ref .mut ty) .mut ⟨lid, [.deref]⟩ vts = _
  unfold evalRefRvalueV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  rw [heq]
  change (match refValidInMemWithVTables vts m .mut ty (.ptr Range.ptr) with
    | .error k => .error k
    | .ok () => .ok (.ptr Range.ptr, l, m) :
      Except FaultKind (Val × List LocalSlot × MemoryState)) = _
  rw [hv]

theorem halfOpen_checked {id i n : Nat} {lo : Val}
    (w : IntWidth) (s : Bool) (hi : fits w i) (hn : fits w n) (hlo : lo = num w s i := by rfl) :
    checkValV2 (.tuple [lo, num w s n]) (halfOpen id w s) = true := by
  subst hlo
  change (checkValV2 (num w s i) (.int w s) &&
    (checkValV2 (num w s n) (.int w s) && true)) = true
  rw [checked hi, checked hn]
  rfl

theorem closed_checked {id i n : Nat} {done : Bool} {lo : Val}
    (w : IntWidth) (s : Bool) (hi : fits w i) (hn : fits w n) (hlo : lo = num w s i := by rfl) :
    checkValV2 (.tuple [lo, num w s n, .bool done]) (closed id w s) = true := by
  subst hlo
  change (checkValV2 (num w s i) (.int w s) &&
    (checkValV2 (num w s n) (.int w s) && true)) = true
  rw [checked hi, checked hn]
  rfl

private theorem overwrite {buf buf' bs : List AllocByte} {off : Nat} {offs : List Nat}
    {ty : MirTy} {tys : List MirTy} {v : Val} {vs : List Val}
    {r : Except FaultKind (List AllocByte)}
    (he : encodeValV2 profileV2TargetEndian ty v = .ok bs)
    (ho : overwriteBytesAt buf off bs = some buf')
    (hr : encodeStructFieldsV2 profileV2TargetEndian buf' offs tys vs = r) :
    encodeStructFieldsV2 profileV2TargetEndian buf (off :: offs) (ty :: tys) (v :: vs) =
      r := by
  change (match encodeValV2 profileV2TargetEndian ty v with
    | .error k => .error k
    | .ok bs =>
      match overwriteBytesAt buf off bs with
      | none => .error .unsupported
      | some buf' => encodeStructFieldsV2 profileV2TargetEndian buf' offs tys vs :
      Except FaultKind (List AllocByte)) = _
  rw [he]
  dsimp only
  rw [ho]
  exact hr

private theorem struct_encoded {l : StructLayout} {fs : List MirTy} {vs : List Val}
    {lay : LayoutData} {bytes : List AllocByte}
    (hc : checkValV2 (.tuple vs) (.struct_ l fs) = true)
    (hl : layoutOfTyV2 (.struct_ l fs) = some lay)
    (hf : encodeStructFieldsV2 profileV2TargetEndian (List.replicate l.size .uninit)
      l.fieldOffsets fs vs = .ok bytes) :
    encodeValV2 profileV2TargetEndian (.struct_ l fs) (.tuple vs) = .ok bytes := by
  change (if !checkValV2 (.tuple vs) (.struct_ l fs) then .error .unsupported
    else
      match layoutOfTyV2 (.struct_ l fs) with
      | none => .error .unsupported
      | some _ =>
        encodeStructFieldsV2 profileV2TargetEndian (List.replicate l.size .uninit)
          l.fieldOffsets fs vs : Except FaultKind (List AllocByte)) = _
  rw [hc, hl]
  exact hf

private theorem halfOpen_encoded {id i n : Nat} {w : IntWidth} {s : Bool}
    (hi : fits w i) (hn : fits w n) :
    encodeValV2 profileV2TargetEndian (halfOpen id w s)
      (.tuple [num w s i, num w s n]) = .ok (enc w s i ++ enc w s n) := by
  have ei := encoded (s := s) hi
  have en := encoded (s := s) hn
  refine struct_encoded (halfOpen_checked w s hi hn) (halfOpen_layout id w s) ?_
  cases w <;>
  · refine overwrite ei rfl ?_
    refine overwrite en rfl ?_
    rfl

private theorem closed_encoded {id i n : Nat} {w : IntWidth} {s : Bool}
    (hi : fits w i) (hn : fits w n) :
    encodeValV2 profileV2TargetEndian (closed id w s)
      (.tuple [num w s i, num w s n, .bool false]) = .ok (closedBytes w s i n false) := by
  have ei := encoded (s := s) hi
  have en := encoded (s := s) hn
  have ef : encodeValV2 profileV2TargetEndian .bool (.bool false) = .ok [flag false] := rfl
  refine struct_encoded (closed_checked w s hi hn) (closed_layout id w s) ?_
  cases w <;>
  · refine overwrite ei rfl ?_
    refine overwrite en rfl ?_
    refine overwrite ef rfl ?_
    rfl

theorem halfOpen_valid {id i n : Nat} {w : IntWidth} {s : Bool}
    (hi : fits w i) (hn : fits w n) :
    refValidInMem (mem w s i n) .mut (halfOpen id w s) (.ptr Range.ptr) = .ok () :=
  cell_valid (vs := [num w s i, num w s n])
    (halfOpen_layout id w s) (halfOpen_plain id w s _ _)
    rfl (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (halfOpen_fields hi hn) (by cases w <;> rfl)

theorem closed_valid {id i n : Nat} {w : IntWidth} {s done : Bool}
    (hi : fits w i) (hn : fits w n) :
    refValidInMem (closedMem w s i n done) .mut (closed id w s) (.ptr Range.ptr) = .ok () :=
  cell_valid (vs := [num w s i, num w s n, .bool done])
    (closed_layout id w s) (closed_plain id w s _ _)
    rfl (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (closed_fields hi hn) (by cases w <;> rfl)

/-- The aggregate `Range { start: i, end: n }`. `RangeInclusive` is built by the
`rangeInclusiveNew` call instead, which reduces. -/
theorem halfOpen_new {tys : List MirTy} {l l' : List LocalSlot} {m : MemoryState}
    {ops : List Operand} {id i n : Nat} {lo : Val}
    {vts : List VTableDesc} (w : IntWidth) (s : Bool) (hi : fits w i) (hn : fits w n)
    (hlo : lo = num w s i := by rfl)
    (hOps : evalArgOperandsV2 tys l m ops =
      .ok ([(.int w s, lo), (.int w s, num w s n)], l', m) := by rfl) :
    evalRvalueV2 tys l m (halfOpen id w s) (.aggregateStruct (halfOpen id w s) ops)
      vts = .ok (.tuple [lo, num w s n], l', m) := by
  subst hlo
  change (if !MirTy.beq (halfOpen id w s) (halfOpen id w s) then
      Except.error FaultKind.unsupported
    else match evalArgOperandsV2 tys l m ops with
      | .error k => .error k
      | .ok (typedVals, locals1, mem1) =>
        if !typedArgsMatchV2 typedVals [.int w s, .int w s] ||
            !checkValV2List (argValues typedVals) [.int w s, .int w s] then
          .error .unsupported
        else .ok (Val.tuple (argValues typedVals), locals1, mem1)) = _
  rw [Anneal.MirWp.mirTy_beq_refl, hOps]
  have same : typedArgsMatchV2 [(.int w s, num w s i), (.int w s, num w s n)]
      [.int w s, .int w s] = true := by
    cases w <;> cases s <;> rfl
  have ok : checkValV2List [num w s i, num w s n] [.int w s, .int w s] = true :=
    halfOpen_checked (id := id) w s hi hn
  dsimp only [argValues]
  rw [same]
  change (if !true || !checkValV2List [num w s i, num w s n] [.int w s, .int w s] then
    Except.error FaultKind.unsupported
      else .ok (Val.tuple [num w s i, num w s n], l', m)) = _
  rw [ok]
  rfl

/-- `&mut iter` for a cursor `i..n` that is still an immediate local. The side
conditions reduce on the captured body. -/
theorem halfOpen_borrow {tys : List MirTy} {l l' : List LocalSlot} {lid : LocalId}
    {id i n : Nat} {lo : Val} {vts : List VTableDesc}
    (w : IntWidth) (s : Bool) (hi : fits w i) (hn : fits w n) (hlo : lo = num w s i := by rfl)
    (hTy : Trusted.MirSemantics.getElem? tys lid = some (halfOpen id w s) := by rfl)
    (hSlot : Trusted.MirSemantics.getElem? l lid =
      some (.immediate (some (.tuple [lo, num w s n]))) := by rfl)
    (hSet : Trusted.MirSemantics.setElem? l lid (.indirect Range.point) = some l' := by rfl) :
    evalRvalueV2 tys l entryMemory (.ref .mut (halfOpen id w s)) (.ref .mut ⟨lid, []⟩)
      vts = .ok (.ptr Range.ptr, l', mem w s i n) := by
  subst hlo
  exact borrowed (promoted hTy hSlot (halfOpen_layout id w s) (halfOpen_encoded hi hn)
      (by cases w <;> rfl) hSet)
    (halfOpen_valid hi hn) (Anneal.MirWp.mirTy_beq_refl _)

/-- `&mut iter` for a cursor `i..=n` that is still an immediate local. -/
theorem closed_borrow {tys : List MirTy} {l l' : List LocalSlot} {lid : LocalId}
    {id i n : Nat} {lo : Val} {vts : List VTableDesc}
    (w : IntWidth) (s : Bool) (hi : fits w i) (hn : fits w n) (hlo : lo = num w s i := by rfl)
    (hTy : Trusted.MirSemantics.getElem? tys lid = some (closed id w s) := by rfl)
    (hSlot : Trusted.MirSemantics.getElem? l lid =
      some (.immediate (some (.tuple [lo, num w s n, .bool false]))) := by rfl)
    (hSet : Trusted.MirSemantics.setElem? l lid (.indirect Range.point) = some l' := by rfl) :
    evalRvalueV2 tys l entryMemory (.ref .mut (closed id w s)) (.ref .mut ⟨lid, []⟩)
      vts = .ok (.ptr Range.ptr, l', closedMem w s i n false) := by
  subst hlo
  exact borrowed (promoted hTy hSlot (closed_layout id w s) (closed_encoded hi hn)
      (by cases w <;> rfl) hSet)
    (closed_valid hi hn) (Anneal.MirWp.mirTy_beq_refl _)

/-- `&mut iter` for a struct cursor that already lives in the stack cell. -/
private theorem borrowed_again {tys : List MirTy} {l : List LocalSlot} {lid : LocalId}
    {m : MemoryState} {ty : MirTy} {vts : List VTableDesc}
    (hTy : Trusted.MirSemantics.getElem? tys lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.indirect Range.point))
    (sized : isUnsizedTy ty = false)
    (hv : refValidInMem m .mut ty (.ptr Range.ptr) = .ok ())
    (heq : MirTy.beq (.ref .mut ty) (.ref .mut ty) = true) :
    evalRvalueV2 tys l m (.ref .mut ty) (.ref .mut ⟨lid, []⟩) vts =
      .ok (.ptr Range.ptr, l, m) := by
  have hp : promoteLocalToMemory tys l m lid = .ok (ty, Range.point, l, m) := by
    unfold promoteLocalToMemory
    rw [hTy, hSlot]
    dsimp only
    rw [sized]
    rfl
  change evalRefRvalueV2 tys l m (.ref .mut ty) .mut ⟨lid, []⟩ vts = _
  unfold evalRefRvalueV2
  dsimp only
  rw [hp]
  dsimp only
  rw [heq, ite_bool_false (rfl : (!true) = false)]
  change (match refValidInMem m .mut ty (.ptr Range.ptr) with
    | .error k => .error k
    | .ok () => .ok (.ptr Range.ptr, l, m) :
      Except FaultKind (Val × List LocalSlot × MemoryState)) = _
  rw [hv]

/-- `&mut iter` on the back edge, where the cursor `i..n` is in memory. -/
theorem halfOpen_borrow_again {tys : List MirTy} {l : List LocalSlot} {lid : LocalId}
    {id i n : Nat} {vts : List VTableDesc}
    (w : IntWidth) (s : Bool) (hi : fits w i) (hn : fits w n)
    (hTy : Trusted.MirSemantics.getElem? tys lid = some (halfOpen id w s) := by rfl)
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.indirect Range.point) := by rfl) :
    evalRvalueV2 tys l (mem w s i n) (.ref .mut (halfOpen id w s))
      (.ref .mut ⟨lid, []⟩) vts = .ok (.ptr Range.ptr, l, mem w s i n) :=
  borrowed_again hTy hSlot rfl (halfOpen_valid hi hn) (Anneal.MirWp.mirTy_beq_refl _)

/-- `&mut iter` on the back edge, where the cursor `i..=n` is in memory. -/
theorem closed_borrow_again {tys : List MirTy} {l : List LocalSlot} {lid : LocalId}
    {id i n : Nat} {done : Bool} {vts : List VTableDesc}
    (w : IntWidth) (s : Bool) (hi : fits w i) (hn : fits w n)
    (hTy : Trusted.MirSemantics.getElem? tys lid = some (closed id w s) := by rfl)
    (hSlot : Trusted.MirSemantics.getElem? l lid = some (.indirect Range.point) := by rfl) :
    evalRvalueV2 tys l (closedMem w s i n done) (.ref .mut (closed id w s))
      (.ref .mut ⟨lid, []⟩) vts = .ok (.ptr Range.ptr, l, closedMem w s i n done) :=
  borrowed_again hTy hSlot rfl (closed_valid hi hn) (Anneal.MirWp.mirTy_beq_refl _)

/-- `&mut *r` for the reference `r` that `halfOpen_borrow` returned. -/
theorem halfOpen_reborrow {tys : List MirTy} {l : List LocalSlot} {lid : LocalId}
    {id i n : Nat} {vts : List VTableDesc}
    (w : IntWidth) (s : Bool) (hi : fits w i) (hn : fits w n)
    (hTy : Trusted.MirSemantics.getElem? tys lid =
      some (.ref .mut (halfOpen id w s)) := by rfl)
    (hSlot : Trusted.MirSemantics.getElem? l lid =
      some (.immediate (some (.ptr Range.ptr))) := by rfl) :
    evalRvalueV2 tys l (mem w s i n) (.ref .mut (halfOpen id w s))
      (.ref .mut ⟨lid, [.deref]⟩) vts = .ok (.ptr Range.ptr, l, mem w s i n) :=
  reborrowed hTy hSlot (halfOpen_valid hi hn) (Anneal.MirWp.mirTy_beq_refl _)

/-- `&mut *r` for the reference `r` that `closed_borrow` returned. -/
theorem closed_reborrow {tys : List MirTy} {l : List LocalSlot} {lid : LocalId}
    {id i n : Nat} {done : Bool} {vts : List VTableDesc}
    (w : IntWidth) (s : Bool) (hi : fits w i) (hn : fits w n)
    (hTy : Trusted.MirSemantics.getElem? tys lid =
      some (.ref .mut (closed id w s)) := by rfl)
    (hSlot : Trusted.MirSemantics.getElem? l lid =
      some (.immediate (some (.ptr Range.ptr))) := by rfl) :
    evalRvalueV2 tys l (closedMem w s i n done) (.ref .mut (closed id w s))
      (.ref .mut ⟨lid, [.deref]⟩) vts = .ok (.ptr Range.ptr, l, closedMem w s i n done) :=
  reborrowed hTy hSlot (closed_valid hi hn) (Anneal.MirWp.mirTy_beq_refl _)

/-- A run from the initial state gives normal termination and an actual
behavior. Use this at the entry point: with the program and the query as
variables, Lean cannot start to evaluate the initial state of a symbolic
argument when it compares the two sides. -/
theorem terminates {p : Program} {q : Query} {start : State}
    {post : TerminalOut → Prop} (init : initStateV2 p q = .ok start)
    (run : RunsV2 p post start) :
    SatisfiesPostV2 p q post ∧ ¬ DivergesV2 p q ∧
      ∃ out, BehaviorV2 p q out ∧ post out :=
  let ⟨fuel, h⟩ := execProgV2_of_runsV2 init run
  wellFormed_and_spec_of_execV2_base p q fuel post h

end Anneal.LoopInvV2.IntRange

end
