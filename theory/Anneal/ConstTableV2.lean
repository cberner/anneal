-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.VecOpsV2

public section

namespace Anneal.ConstTableV2

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.VecFrameV2
open Anneal.CallSummaryV2 Anneal.VecBufV2 Anneal.VecOpsV2
open Anneal.MirWp.V2Memory.Internal

/-!
# Lookups in Constant Tables (`Anneal.ConstTableV2`)

Capture names each large constant table once (`rodata_<k>`). What a proof needs
of a table is `tableLe k n T`: the table has `n` bytes, all initialized, and
none above `k`. `tableLe_of_scan` establishes this by evaluating the table once
in the kernel, and `ChunksV2.le` establishes the length alone, which is cheaper
for a long table. Every lookup cites that theorem, and none unfolds the table.

- `const_ref` evaluates a reference to a constant table. The new allocation
  holds the table (`tableMem_table`), also after other memory changes
  (`TableV2.framed`).
- `TableV2.get` and `TableV2.lookup` take an unchecked reference to an entry,
  given that the index is in bounds, and `TableV2.entry` reads the byte there,
  which is at most `k`. `ByteArrayV2` includes tables of arrays, such as
  `[[u8; 256]; 256]`, in which a lookup selects a row first.
- The other lemmas evaluate the arithmetic of such code: converting a byte to
  an index (`cast_byte`, `from_byte`), adding two indexes (`add_indexes`), and
  the XOR of two bytes (`xor_bytes`).
-/

/-! ## The bytes of a table -/

/-- `T` has `n` bytes, all of them initialized and none above `k`. For a
captured table, `tableLe_of_scan` proves this by evaluation, and every lookup in
the table can use the one proof. -/
@[expose] def tableLe (k : Nat) : Nat → List RodataByte → Bool
  | 0, [] => true
  | n + 1, .init b :: T => Nat.ble b.toNat k && tableLe k n T
  | _, _ => false

/-- Two parts of a table give the whole. -/
theorem tableLe_append {k b : Nat} {r : List RodataByte}
    (hR : tableLe k b r = true) :
    ∀ {a : Nat} {l : List RodataByte}, tableLe k a l = true →
      tableLe k (a + b) (List.append l r) = true
  | 0, [], _ => by rw [Nat.zero_add]; exact hR
  | a + 1, .init x :: l, h => by
    rw [Nat.add_right_comm]
    change (Nat.ble x.toNat k && tableLe k (a + b) (List.append l r)) = true
    rw [Anneal.InitLemmas.bool_and_left h,
      tableLe_append hR (Anneal.InitLemmas.bool_and_right h)]
    rfl
  | 0, _ :: _, h => by cases h
  | _ + 1, [], h => by cases h
  | _ + 1, .uninit :: _, h => by cases h

/-- Checks the first `n` bytes of `T`, for `n ≤ 2 ^ d`, and returns the rest.
Halving the range keeps the evaluation `d` levels deep, whereas evaluating
`tableLe` on a table of a few hundred bytes exceeds Lean's recursion limit. -/
@[expose] def scanLe (k : Nat) :
    Nat → Nat → List RodataByte → Option (List RodataByte)
  | 0, 0, T => some T
  | 0, 1, .init b :: T =>
    match Nat.ble b.toNat k with
    | true => some T
    | false => none
  | 0, _, _ => none
  | d + 1, n, T =>
    match scanLe k d (Nat.div n 2) T with
    | some T' => scanLe k d (Nat.sub n (Nat.div n 2)) T'
    | none => none

theorem scanLe_ok {k : Nat} : ∀ {d n : Nat} {T R : List RodataByte},
    scanLe k d n T = some R →
      ∃ l, T = List.append l R ∧ tableLe k n l = true
  | 0, 0, T, R, h => by
    cases h
    exact ⟨[], rfl, rfl⟩
  | 0, 1, .init b :: T, R, h => by
    change (match Nat.ble b.toNat k with
      | true => some T
      | false => none) = some R at h
    cases hB : Nat.ble b.toNat k with
    | false => rw [hB] at h; cases h
    | true =>
      rw [hB] at h
      cases h
      refine ⟨[.init b], rfl, ?_⟩
      change (Nat.ble b.toNat k && true) = true
      rw [hB]
      rfl
  | 0, 1, [], _, h => by cases h
  | 0, 1, .uninit :: _, _, h => by cases h
  | 0, _ + 2, _, _, h => by cases h
  | d + 1, n, T, R, h => by
    change (match scanLe k d (Nat.div n 2) T with
      | some T' => scanLe k d (Nat.sub n (Nat.div n 2)) T'
      | none => none) = some R at h
    cases hS : scanLe k d (Nat.div n 2) T with
    | none => rw [hS] at h; cases h
    | some T' =>
      rw [hS] at h
      let ⟨l1, hT, h1⟩ := scanLe_ok hS
      let ⟨l2, hT', h2⟩ := scanLe_ok h
      refine ⟨List.append l1 l2, ?_, ?_⟩
      · rw [hT, hT']
        exact (List.append_assoc l1 l2 R).symm
      · have hA := tableLe_append h2 h1
        rw [show Nat.div n 2 + Nat.sub n (Nat.div n 2) = n from
          Nat.add_sub_of_le (Nat.div_le_self n 2)] at hA
        exact hA

/-- Evaluating `scanLe` checks a whole table. -/
theorem tableLe_of_scan {k n : Nat} {T : List RodataByte} (d : Nat)
    (h : scanLe k d n T = some []) : tableLe k n T = true := by
  let ⟨l, hT, hL⟩ := scanLe_ok h
  rw [hT, show List.append l [] = l from List.append_nil l]
  exact hL

/-- The contents of the allocation that holds the table `T`. -/
@[expose] noncomputable def tableBytes (T : List RodataByte) : List AllocByte :=
  T.map rodataByteToAllocByte

theorem tableBytes_length : ∀ T : List RodataByte,
    (tableBytes T).length = T.length
  | [] => rfl
  | _ :: T => congrArg (· + 1) (tableBytes_length T)

theorem tableLe_length {k : Nat} : ∀ {n : Nat} {T : List RodataByte},
    tableLe k n T = true → T.length = n
  | 0, [], _ => rfl
  | n + 1, .init _ :: T, h =>
    congrArg (· + 1) (tableLe_length (Anneal.InitLemmas.bool_and_right h))
  | 0, _ :: _, h => by cases h
  | _ + 1, [], h => by cases h
  | _ + 1, .uninit :: _, h => by cases h

theorem tableLe_init {k : Nat} : ∀ {n : Nat} {T : List RodataByte},
    tableLe k n T = true → isSliceAllInit (tableBytes T) = true
  | 0, [], _ => rfl
  | n + 1, .init _ :: T, h =>
    tableLe_init (T := T) (Anneal.InitLemmas.bool_and_right h)
  | 0, _ :: _, h => by cases h
  | _ + 1, [], h => by cases h
  | _ + 1, .uninit :: _, h => by cases h

/-- The entry at `i`. -/
theorem tableLe_get {k : Nat} : ∀ {n i : Nat} {T : List RodataByte},
    tableLe k n T = true → i < n → ∃ b : UInt8, b.toNat ≤ k ∧
      ((tableBytes T).drop i).take 1 = [.init b none]
  | n + 1, 0, .init b :: T, h, _ =>
    ⟨b, Nat.le_of_ble_eq_true (Anneal.InitLemmas.bool_and_left h), rfl⟩
  | n + 1, i + 1, .init _ :: T, h, hI =>
    tableLe_get (T := T) (Anneal.InitLemmas.bool_and_right h)
      (Nat.lt_of_succ_lt_succ hI)
  | 0, _, _, _, hI => absurd hI (Nat.not_lt_zero _)
  | _ + 1, _, [], h, _ => by cases h
  | _ + 1, _, .uninit :: _, h, _ => by cases h

/-- `T` is written as `2 ^ d` lists of 16 initialized bytes, appended in pairs.
Capture writes every table whose length is `16 * 2 ^ d` in this form, so that
`repeat' constructor` proves this for a captured table, without evaluating it.
-/
inductive ChunksV2 : Nat → List RodataByte → Prop where
  | chunk (a b c d e f g h i j k l m n o p : UInt8) : ChunksV2 0
      [.init a, .init b, .init c, .init d, .init e, .init f, .init g, .init h,
        .init i, .init j, .init k, .init l, .init m, .init n, .init o, .init p]
  | halves {d : Nat} {l r : List RodataByte} (hL : ChunksV2 d l)
      (hR : ChunksV2 d r) : ChunksV2 (d + 1) (List.append l r)

/-- `n` doubled `d` times. -/
@[expose] def double : Nat → Nat → Nat
  | 0, n => n
  | d + 1, n => double d n + double d n

theorem tableLe_cons {n : Nat} {T : List RodataByte} (b : UInt8)
    (h : tableLe 255 n T = true) :
    tableLe 255 (n + 1) (.init b :: T) = true := by
  change (Nat.ble b.toNat 255 && tableLe 255 n T) = true
  rw [h, show Nat.ble b.toNat 255 = true from
    Nat.ble_eq_true_of_le (Nat.le_of_lt_succ b.toBitVec.isLt)]
  rfl

/-- The length of such a table, for lookups that need no bound on the entries.
-/
theorem ChunksV2.le {d : Nat} {T : List RodataByte} (h : ChunksV2 d T) :
    tableLe 255 (double d 16) T = true := by
  induction h with
  | chunk a b c d e f g h i j k l m n o p =>
    exact tableLe_cons a (tableLe_cons b (tableLe_cons c
      (tableLe_cons d (tableLe_cons e (tableLe_cons f (tableLe_cons g
      (tableLe_cons h (tableLe_cons i (tableLe_cons j (tableLe_cons k
      (tableLe_cons l (tableLe_cons m (tableLe_cons n (tableLe_cons o
      (tableLe_cons p rfl)))))))))))))))
  | halves _ _ hL hR => exact tableLe_append hR hL

/-! ## Arrays of bytes -/

/-- `t` is `u8` or an array of such a type, with `n` bytes in all. Any `n`
initialized bytes are a value of it. -/
inductive ByteArrayV2 : MirTy → Nat → Prop where
  | byte : ByteArrayV2 (.int .i8 false) 1
  | array {t : MirTy} {n : Nat} (len : Nat) (h : ByteArrayV2 t n) :
      ByteArrayV2 (.array t len) (len * n)

theorem ByteArrayV2.layout {t : MirTy} {n : Nat} (h : ByteArrayV2 t n) :
    layoutOfTyV2 t = some ⟨n, 0⟩ ∧ layoutOfArrayV2 t = some ⟨n, 0⟩ := by
  induction h with
  | byte => exact ⟨rfl, rfl⟩
  | array len h ih =>
    have hA : ∀ (t : MirTy) (n : Nat), layoutOfArrayV2 t = some ⟨n, 0⟩ →
        layoutOfArrayV2 (.array t len) = some ⟨len * n, 0⟩ := by
      intro t n hT
      change (match layoutOfArrayV2 t with
        | none => none
        | some l => some (LayoutData.mk (len * l.size) l.alignLog2)) = _
      rw [hT]
    refine ⟨?_, hA _ _ ih.2⟩
    cases h with
    | byte => rfl
    | array _ _ => exact hA _ _ ih.2

/-- The conditions that the memory model checks of a pointee type. -/
structure PlainPointeeV2 (t : MirTy) : Prop where
  sized : isUnsizedTy t = false
  noNested : isRefOrStrTy t = false
  wf : recTyWfV2 none t = true
  inhabited : isInhabitedV2Ty t = true
  owned : isOwnedDataTyV2 t = true
  data : isSupportedV2DataTy t = true
  noCell : tyContainsUnsafeCellOrAtomic t = false
  noHeap : tyHasHeapHandleV2 t = false
  notFmt : MirTy.beq t .fmtFormatter = false
  notKey : isKeyEnumReceiverV2 t = false
  noDyn : tyHasDynV2 (.ref .shared t) = false

theorem ByteArrayV2.plain {t : MirTy} {n : Nat} (h : ByteArrayV2 t n) :
    PlainPointeeV2 t := by
  induction h with
  | byte => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | array len h ih =>
    refine ⟨rfl, rfl, ih.wf, ?_, ih.owned, ih.data, ih.noCell, ih.noHeap,
      rfl, rfl, ih.noDyn⟩
    change (Nat.beq len 0 || isInhabitedV2Ty _) = true
    rw [ih.inhabited]
    exact Bool.or_true _

theorem chunks_ok {n : Nat} {P : Val → Prop}
    {f : List AllocByte → Except FaultKind (Option Val)}
    (hf : ∀ bs, bs.length = n → isSliceAllInit bs = true →
      ∃ v, f bs = .ok (some v) ∧ P v) :
    ∀ (len : Nat) (bs : List AllocByte), bs.length = len * n →
      isSliceAllInit bs = true →
      ∃ vs, decodeFixedChunks n f len bs = .ok (some vs) ∧ vs.length = len ∧
        ∀ v, v ∈ vs → P v
  | 0, [], _, _ => ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | 0, _ :: _, h, _ => by rw [Nat.zero_mul] at h; cases h
  | len + 1, bs, hL, hI => by
    rw [Nat.succ_mul, Nat.add_comm] at hL
    let ⟨v, hv, hP⟩ := hf (bs.take n)
      (list_len_take_of_le bs n (by rw [hL]; exact Nat.le_add_right _ _))
      (isSliceAllInit_take n bs hI)
    let ⟨vs, hvs, hLen, hPs⟩ := chunks_ok hf len (bs.drop n)
      (by rw [list_len_drop, hL, Nat.add_sub_cancel_left])
      (isSliceAllInit_drop n bs hI)
    refine ⟨v :: vs, ?_, congrArg (· + 1) hLen, ?_⟩
    · unfold decodeFixedChunks
      rw [hv, hvs]
    · intro x hx
      cases hx with
      | head => exact hP
      | tail _ h => exact hPs x h

theorem allVals_ok
    {check : List AllocId → Val → Except FaultKind (List AllocId)}
    {vis : List AllocId} : ∀ {vs : List Val},
      (∀ v, v ∈ vs → check vis v = .ok vis) →
      recAllValsV2 check vis vs = .ok vis
  | [], _ => rfl
  | v :: vs, h => by
    unfold recAllValsV2
    rw [h v (.head _)]
    exact allVals_ok (fun x hx => h x (.tail _ hx))

/-- Initialized bytes decode to an array that owns nothing. -/
theorem ByteArrayV2.decode {t : MirTy} {n : Nat} (h : ByteArrayV2 t n)
    (m : MemoryState) (isMut : Bool)
    (heapRec : List AllocId → MirTy → Val → Except FaultKind (List AllocId))
    (vis : List AllocId) :
    ∀ bs : List AllocByte, bs.length = n → isSliceAllInit bs = true →
      ∃ v, decodeValV2 profileV2TargetEndian t bs = .ok (some v) ∧
        recOwnedWalkV2 m isMut heapRec none vis t v = .ok vis := by
  induction h with
  | byte =>
    intro bs hL hI
    let ⟨bits, hD, _⟩ := decode_int (w := .i8) (s := false) hL hI
    exact ⟨_, hD, rfl⟩
  | @array t n len h ih =>
    intro bs hL hI
    let ⟨vs, hD, hLen, hW⟩ := chunks_ok ih len bs hL hI
    refine ⟨.array vs, ?_, ?_⟩
    · change (match layoutOfTyV2 t with
        | none => Except.error FaultKind.unsupported
        | some l =>
          if (!Nat.beq bs.length (len * l.size)) = true then
            Except.error FaultKind.unsupported
          else match decodeFixedChunks l.size
              (decodeValV2 profileV2TargetEndian t) len bs with
            | .error k => Except.error k
            | .ok none => Except.ok none
            | .ok (some vs) => Except.ok (some (Val.array vs))) = _
      rw [h.layout.1]
      dsimp only
      rw [hL, Anneal.InitLemmas.nat_beq_refl, iteF (!true) rfl, hD]
    · change (match recResolveV2 none t with
        | none => Except.error FaultKind.unsupported
        | some _ =>
          if (!Nat.beq vs.length len) = true then
            Except.error FaultKind.undefined
          else recAllValsV2
            (fun vis' v => recOwnedWalkV2 m isMut heapRec none vis' t v) vis
            vs) = _
      rw [show recResolveV2 none t = some t from by
        unfold recResolveV2
        dsimp only
        rw [h.plain.wf]
        rfl]
      dsimp only
      rw [hLen, Anneal.InitLemmas.nat_beq_refl, iteF (!true) rfl]
      exact allVals_ok hW

/-- A shared reference to initialized bytes is valid at every type that is an
array of bytes. -/
theorem ByteArrayV2.refValid {t : MirTy} {n : Nat} (h : ByteArrayV2 t n)
    {m : MemoryState} {p : PtrVal} {aid : AllocId} {a : Allocation}
    (hId : p.allocId = some aid)
    (hAcc : AccV2 m false aid p.offsetBytes.toNat n 0 a)
    (hI : isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take n) = true) :
    refValidInMem m .shared t (.ptr p) = .ok () := by
  have hP := h.plain
  let ⟨v, hD, hW⟩ := h.decode m false
    (recOwnedValidAtV2 m false (m.allocations.length + 1)) [aid] _
    (list_drop_take_len _ _ _ hAcc.bounds) hI
  rw [refValidInMem_ptr_eq m .shared t p hP.noNested hP.notFmt]
  unfold refPtrBody
  refine stepF (by cases h <;> rfl) ?_
  rw [h.layout.1, hId]
  dsimp only
  rw [hAcc.find]
  dsimp only
  refine stepF hP.notKey (stepF ?_ (stepF ?_ (stepF rfl (stepF hP.noCell ?_))))
  · unfold unsupportedSizedRefV2
    rw [hP.owned, Bool.or_true]
    exact Bool.and_false _
  · rw [hAcc.live, hAcc.aligned]
    unfold isInBounds
    rw [ble_of_le hAcc.bounds]
    rfl
  · have view : isByteViewV2 t = false := by cases h <;> rfl
    have loans : keyBufferLoansV2 m t v = .ok [] := by cases h <;> rfl
    rw [hD]
    dsimp only
    rw [view, loans]
    exact valid_of_walk hW

theorem validateElems_ok {t : MirTy} {n : Nat} (h : ByteArrayV2 t n)
    {bytes : List AllocByte} : ∀ len off : Nat,
      off + len * n ≤ bytes.length →
      isSliceAllInit ((bytes.drop off).take (len * n)) = true →
      validateSliceElemsV2 t bytes n off len = .ok ()
  | 0, _, _, _ => rfl
  | len + 1, off, hB, hI => by
    have hS : (len + 1) * n = n + len * n := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hS] at hB hI
    have hHead := isSliceAllInit_drop_take off (n + len * n) 0 n bytes
      (by rw [Nat.zero_add]; exact Nat.le_add_right _ _) hI
    have hTail := isSliceAllInit_drop_take off (n + len * n) n (len * n) bytes
      (Nat.le_refl _) hI
    rw [Nat.add_zero] at hHead
    let ⟨v, hD, _⟩ := h.decode ⟨0, [], []⟩ false (fun vis _ _ => .ok vis) []
      _ (list_drop_take_len _ _ _ (Nat.le_trans (Nat.add_le_add_left
        (Nat.le_add_right _ _) _) hB)) hHead
    change (match decodeValV2 profileV2TargetEndian t
        ((bytes.drop off).take n) with
      | .ok (some _) => validateSliceElemsV2 t bytes n (off + n) len
      | .ok none => Except.error FaultKind.undefined
      | .error k => Except.error k) = _
    rw [hD]
    exact validateElems_ok h len (off + n)
      (by rw [Nat.add_assoc]; exact hB) hTail

/-- A shared slice of initialized bytes is valid. -/
theorem ByteArrayV2.sliceValid {t : MirTy} {n : Nat} (h : ByteArrayV2 t n)
    {m : MemoryState} {p : PtrVal} {aid : AllocId} {a : Allocation} {len : Nat}
    (hLen : len < Nat.pow 2 64) (hSize : len * n < isizeMaxBytes)
    (hId : p.allocId = some aid)
    (hAcc : AccV2 m false aid p.offsetBytes.toNat (len * n) 0 a)
    (hI : isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take
      (len * n)) = true) :
    refValidInMem m .shared (.slice t) (.slicePtr p (UInt64.ofNat len)) =
      .ok () := by
  have hP := h.plain
  have hN : (UInt64.ofNat len).toNat = len :=
    ofNat_toNat hLen
  have hRaw : sliceRefRawCheck m false n 0 p (UInt64.ofNat len) =
      .ok (some a) := by
    unfold sliceRefRawCheck
    dsimp only
    rw [hN, hId]
    refine stepF ?_ ?_
    · rw [show Nat.blt (len * n) isizeMaxBytes = true from ble_of_le hSize]
      rfl
    · dsimp only
      rw [hAcc.find]
      dsimp only
      refine stepF ?_ (stepF rfl rfl)
      rw [hAcc.live, hAcc.aligned]
      unfold isInBounds
      rw [ble_of_le hAcc.bounds]
      rfl
  have hElems := validateElems_ok h len _ hAcc.bounds hI
  cases h with
  | byte =>
    rw [refValidInMem_slice_int_eq]
    unfold sliceFromRawPartsCheck
    rw [layout_int]
    dsimp only
    rw [show sliceRefRawCheck m (Mutability.beq .shared .mut)
      (intLayout .i8).size (intLayout .i8).alignLog2 p (UInt64.ofNat len) =
        .ok (some a) from hRaw]
    dsimp only
    rw [hN, show (intLayout .i8).size = 1 from rfl, hI]
    rfl
  | @array t k count h =>
    change (if (!isSizedNoRefV2Ty (.array t count) &&
        !isOwnedDataTyV2 (.array t count)) = true then
          Except.error FaultKind.unsupported
      else match layoutOfTyV2 (.array t count) with
        | none => Except.error FaultKind.unsupported
        | some lay =>
          if (Nat.blt 0 (UInt64.ofNat len).toNat &&
              !isInhabitedV2Ty (.array t count)) = true then
            Except.error FaultKind.undefined
          else match sliceRefRawCheck m false lay.size lay.alignLog2 p
              (UInt64.ofNat len) with
            | .error k => Except.error k
            | .ok optAlloc =>
              if (Nat.beq (UInt64.ofNat len).toNat 0 ||
                  Nat.beq lay.size 0) = true then Except.ok ()
              else match optAlloc with
                | none => Except.error FaultKind.undefined
                | some a =>
                  if tyContainsUnsafeCellOrAtomic (.array t count) = true then
                    refChunksValidWith (refPointeeBytesValidV2 m false
                        [a.allocId] (.array t count)) lay.size
                      (UInt64.ofNat len).toNat
                      ((a.bytes.drop p.offsetBytes.toNat).take
                        ((UInt64.ofNat len).toNat * lay.size))
                  else match validateSliceElemsV2 (.array t count) a.bytes
                      lay.size p.offsetBytes.toNat
                      (UInt64.ofNat len).toNat with
                    | .error k => Except.error k
                    | .ok () =>
                      if (!tyHasHeapHandleV2 (.array t count)) = true then
                        Except.ok ()
                      else match decodeElemsV2 (.array t count) a.bytes
                          lay.size p.offsetBytes.toNat
                          (UInt64.ofNat len).toNat with
                        | .error k => Except.error k
                        | .ok vs =>
                          match recAllValsV2 (fun vis v =>
                              recOwnedValidAtV2 m false
                                (m.allocations.length + 2) vis
                                (.array t count) v) [a.allocId] vs with
                          | .ok _ => Except.ok ()
                          | .error k => Except.error k) = _
    refine stepF ?_ ?_
    · rw [hP.owned]
      exact Bool.and_false _
    · rw [(ByteArrayV2.array count h).layout.1]
      dsimp only
      refine stepF ?_ ?_
      · rw [hP.inhabited]
        exact Bool.and_false _
      · rw [hRaw]
        dsimp only
        cases (Nat.beq (UInt64.ofNat len).toNat 0 ||
            Nat.beq (count * k) 0) with
        | true => rfl
        | false =>
          refine stepF rfl (stepF hP.noCell ?_)
          rw [hN, hElems]
          dsimp only
          rw [hP.noHeap]
          rfl

/-! ## A table in memory -/

/-- The allocation `aid` of `m` holds the constant table `T` of `n` bytes, none
of them above `k`. -/
structure TableV2 (m : MemoryState) (aid : AllocId) (k n : Nat)
    (T : List RodataByte) (a : Allocation) : Prop where
  entries : tableLe k n T = true
  small : n < isizeMaxBytes
  acc : AccV2 m false aid 0 n 0 a
  bytes : a.bytes = tableBytes T

theorem TableV2.framed {m m' : MemoryState} {aid : AllocId} {k n : Nat}
    {T : List RodataByte} {a : Allocation} (h : TableV2 m aid k n T a)
    {W : AllocId → Prop} (hFr : FramedV2 W m m') (hN : ¬ W aid) :
    TableV2 m' aid k n T a :=
  ⟨h.entries, h.small, h.acc.frame (sameAt_of_framed hFr h.acc.find hN),
    h.bytes⟩

theorem aligned_byte (a : Allocation) (off : Nat) :
    isAligned a off 0 = true := by
  unfold isAligned
  rw [show Nat.mod off (Nat.pow 2 0) = 0 from Nat.mod_one off]
  rfl

/-- The allocation that a constant table gets when a statement refers to it. -/
noncomputable abbrev tableAlloc (m : MemoryState) (T : List RodataByte) :
    Allocation :=
  ⟨m.nextAllocId, 0, .shared, tableBytes T, true⟩

noncomputable abbrev tableMem (m : MemoryState) (T : List RodataByte) :
    MemoryState :=
  ⟨m.nextAllocId + 1, tableAlloc m T :: m.allocations, m.exposedAllocs⟩

theorem tableMem_framed {m : MemoryState} {T : List RodataByte}
    (hF : FreshV2 m) : FramedV2 (fun _ => False) m (tableMem m T) :=
  fun id b hb _ => (CallSummaryV2.findAllocation_cons_ne
    (x := tableAlloc m T) (natBeq_false (Nat.ne_of_gt (hF id b hb)))).trans hb

theorem tableMem_fresh {m : MemoryState} {T : List RodataByte}
    (hF : FreshV2 m) : FreshV2 (tableMem m T) := by
  intro id b hb
  cases hY : Nat.beq m.nextAllocId id with
  | true =>
    rw [← Nat.eq_of_beq_eq_true hY]
    exact Nat.lt_succ_self _
  | false =>
    exact Nat.lt_trans (hF id b ((CallSummaryV2.findAllocation_cons_ne
      (x := tableAlloc m T) hY).symm.trans hb)) (Nat.lt_succ_self _)

/-- The new allocation holds the table. -/
theorem tableMem_table {m : MemoryState} {k n : Nat} {T : List RodataByte}
    (hT : tableLe k n T = true) (hN : Nat.blt n isizeMaxBytes = true) :
    TableV2 (tableMem m T) m.nextAllocId k n T (tableAlloc m T) := by
  refine ⟨hT, Nat.le_of_ble_eq_true hN,
    ⟨CallSummaryV2.findAllocation_cons_eq
      (Anneal.InitLemmas.nat_beq_refl _), rfl, fun h => (by cases h), ?_,
      aligned_byte _ _⟩, rfl⟩
  rw [Nat.zero_add]
  exact Nat.le_of_eq ((tableLe_length hT).symm.trans
    (tableBytes_length T).symm)

/-- A pointer into the table `aid`. -/
abbrev tablePtr (aid : AllocId) (off : Nat) : PtrVal :=
  ⟨some aid, UInt64.ofNat off, .isize⟩

/-- A constant that refers to a table allocates it, and the reference is
valid. -/
theorem const_ref {bl : List MirTy} {l : List LocalSlot} {m : MemoryState}
    {vt : List VTableDesc} {t : MirTy} {k n : Nat} {T : List RodataByte}
    (hB : ByteArrayV2 t n) (hT : tableLe k n T = true)
    (hN : Nat.blt n isizeMaxBytes = true) :
    evalRvalueV2 bl l m (.ref .shared t)
      (.useRetag (.constant ⟨.ref .shared t, .rodataRef T 0 0 none⟩)) vt =
        .ok (.ptr (tablePtr m.nextAllocId 0), l, tableMem m T) := by
  have hP := hB.plain
  have hNew := tableMem_table (m := m) hT hN
  have hR := hB.refValid (p := ⟨some m.nextAllocId, 0, .isize⟩) rfl hNew.acc
    (isSliceAllInit_take n _ (tableLe_init hT))
  have hE : evalRodataRefConstV2 (.ref .shared t) T 0 0 none l m =
      .ok (.ref .shared t, some (.ptr ⟨some m.nextAllocId, 0, .isize⟩), l,
        tableMem m T) := by
    have hGen : (if (isUnsizedTy t ||
          !rodataPointeeOkV2 t (tableBytes T) 0) = true then
        Except.error FaultKind.unsupported
      else if Mutability.beq .shared .mut = true then
        Except.error FaultKind.unsupported
      else match refValidInMem (tableMem m T) .shared t
          (.ptr ⟨some m.nextAllocId, 0, .isize⟩) with
        | .error k => Except.error k
        | .ok () => Except.ok (MirTy.ref .shared t,
            some (Val.ptr ⟨some m.nextAllocId, 0, .isize⟩), l,
            tableMem m T)) =
        .ok (.ref .shared t, some (.ptr ⟨some m.nextAllocId, 0, .isize⟩), l,
          tableMem m T) := by
      refine stepF ?_ (stepF rfl ?_)
      · unfold rodataPointeeOkV2
        rw [hP.sized, hP.data]
        rfl
      · rw [hR]
    unfold evalRodataRefConstV2
    refine stepF ?_ ?_
    · rw [tableLe_length hT, hN]
      rfl
    · cases hB <;> exact hGen
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [hE]
  dsimp only
  rw [tyBeq, iteF (!true) rfl, hP.noDyn]
  refine stepF ?_ rfl
  change (!refsValidInMem (tableMem m T) (.ref .shared t)
    (.ptr ⟨some m.nextAllocId, 0, .isize⟩)) = false
  have hV : refsValidInMem (tableMem m T) (.ref .shared t)
      (.ptr ⟨some m.nextAllocId, 0, .isize⟩) = true := by
    cases hB <;> exact refsValidInMem_of_refValid hR
  rw [hV]
  rfl

/-! ## Lookups -/

theorem isize_lt : isizeMaxBytes < Nat.pow 2 64 :=
  Nat.le_of_ble_eq_true rfl

theorem le_mul_pos (a : Nat) {b : Nat} (h : 0 < b) : a ≤ a * b := by
  have hM := Nat.mul_le_mul_left a h
  rw [show a * Nat.succ 0 = a from Nat.mul_one a] at hM
  exact hM

/-- Part of a table can be read, and all of it is initialized. -/
theorem TableV2.part {m : MemoryState} {aid : AllocId} {k n : Nat}
    {T : List RodataByte} {a : Allocation} (h : TableV2 m aid k n T a)
    {off size : Nat} (hLe : off + size ≤ n) :
    (UInt64.ofNat off).toNat = off ∧
      AccV2 m false aid (UInt64.ofNat off).toNat size 0 a ∧
      isSliceAllInit ((a.bytes.drop (UInt64.ofNat off).toNat).take size) =
        true := by
  have hOff : (UInt64.ofNat off).toNat = off := ofNat_toNat
    (Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right _ _) hLe) h.small)
      isize_lt)
  have hB := h.acc.bounds
  rw [Nat.zero_add] at hB
  refine ⟨hOff, ⟨h.acc.find, h.acc.live, h.acc.mutOk, ?_,
    aligned_byte _ _⟩, ?_⟩
  · rw [hOff]
    exact Nat.le_trans hLe hB
  · rw [h.bytes]
    exact isSliceAllInit_take _ _
      (isSliceAllInit_drop _ _ (tableLe_init h.entries))

/-- A reference to an array of bytes in a table is valid. -/
theorem TableV2.refValid {m : MemoryState} {aid : AllocId} {k n : Nat}
    {T : List RodataByte} {a : Allocation} (h : TableV2 m aid k n T a)
    {t : MirTy} {off size : Nat} (hB : ByteArrayV2 t size)
    (hLe : off + size ≤ n) :
    refValidInMem m .shared t (.ptr (tablePtr aid off)) = .ok () :=
  let ⟨_, hAcc, hI⟩ := h.part hLe
  hB.refValid rfl hAcc hI

/-- `&[t; len]` in a table is a valid `&[t]`. -/
theorem TableV2.sliceValid {m : MemoryState} {aid : AllocId} {k n : Nat}
    {T : List RodataByte} {a : Allocation} (h : TableV2 m aid k n T a)
    {t : MirTy} {off size len : Nat} (hB : ByteArrayV2 t size)
    (hPos : 0 < size) (hLe : off + len * size ≤ n) :
    refValidInMem m .shared (.slice t)
      (.slicePtr (tablePtr aid off) (UInt64.ofNat len)) = .ok () := by
  let ⟨_, hAcc, hI⟩ := h.part hLe
  have hS : len * size < isizeMaxBytes :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hLe) h.small
  refine hB.sliceValid (Nat.lt_trans (Nat.lt_of_le_of_lt ?_ hS)
    isize_lt) hS rfl hAcc hI
  exact le_mul_pos len hPos

/-- The cast of a reference to an array in a table to a slice. -/
theorem TableV2.unsize {bl : List MirTy} {l l' : List LocalSlot}
    {m : MemoryState} {vt : List VTableDesc} {aid : AllocId} {k n : Nat}
    {T : List RodataByte} {a : Allocation} (h : TableV2 m aid k n T a)
    {t : MirTy} {off size len : Nat} {i : LocalId}
    (hB : ByteArrayV2 t size) (hPos : 0 < size)
    (hLe : off + len * size ≤ n)
    (hTy : Trusted.MirSemantics.getElem? bl i =
      some (.ref .shared (.array t len)))
    (hSlot : Trusted.MirSemantics.getElem? l i =
      some (.immediate (some (.ptr (tablePtr aid off)))))
    (hSet : Trusted.MirSemantics.setElem? l i
      (liveUninitSlot (.ref .shared (.array t len))) = some l')
    (hSup : isSupportedV2LocalTy (.ref .shared (.array t len)) = true) :
    evalRvalueV2 bl l m (.ref .shared (.slice t))
      (.cast .unsize (.move ⟨i, []⟩) (.ref .shared (.slice t))) vt =
        .ok (.slicePtr (tablePtr aid off) (UInt64.ofNat len), l', m) := by
  have hRd := readPlaceV2_move_local (mem := m) hTy hSlot hSup hSet
  have hR1 := h.refValid (ByteArrayV2.array len hB) hLe
  have hR2 := h.sliceValid hB hPos hLe
  have hLen : Nat.blt len (Nat.pow 2 64) = true := ble_of_le
    (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans
      (le_mul_pos len hPos)
      (Nat.le_trans (Nat.le_add_left _ _) hLe)) h.small)
      isize_lt)
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [tyBeq, iteF (!true) rfl, hRd]
  dsimp only
  rw [tyBeq, hLen, iteF (!true || !true) rfl]
  refine stepF rfl ?_
  rw [hR1]
  dsimp only
  rw [hR2]

/-- The value `i` of an unsigned integer type. -/
abbrev uintV (w : IntWidth) (i : Nat) : Val :=
  .scalar ⟨w, false, BitVec.ofNat 128 i⟩

/-- A `u8` is one of the 256 indexes of a table of that length. -/
theorem byte_inv {x : Val} (h : checkValV2 x (.int .i8 false) = true) :
    ∃ b, b < 256 ∧ x = uintV .i8 b := by
  let ⟨bits, hX, hT⟩ := checkValV2_int_iff.mp h
  subst hX
  refine ⟨bits.toNat, ?_, ?_⟩
  · rw [← hT, toNat_truncateBits]
    exact Nat.mod_lt _ (Nat.le_of_ble_eq_true rfl)
  · exact congrArg (fun b => Val.scalar ⟨.i8, false, b⟩)
      (bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt bits.isLt).symm)

theorem check_byte {b : Nat} (h : b < 256) :
    checkValV2 (uintV .i8 b) (.int .i8 false) = true :=
  checkValV2_int_iff.mpr ⟨_, rfl, truncateBits_ofNat_of_lt .i8 h⟩

theorem check_index {i : Nat} (h : i < Nat.pow 2 64) :
    checkValV2 (uintV .isize i) (.int .isize false) = true :=
  checkValV2_int_iff.mpr ⟨_, rfl, truncateBits_ofNat_of_lt .isize h⟩

/-- `x as usize` of a `u8`. -/
theorem byte_to_usize {b : Nat} (h : b < 256) :
    evalIntToIntCast (uintV .i8 b) (.int .isize false) =
      .ok (uintV .isize b) := by
  have hB : (BitVec.ofNat 128 b).toNat = b := Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true rfl))
  rw [evalIntToIntCast_unsigned, hB]
  rw [show Nat.mod b (intWidthModulus .i8) = b from Nat.mod_eq_of_lt h,
    show Nat.mod b (intWidthModulus .isize) = b from Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true rfl))]

/-- The sum of two indexes that is itself an index. -/
theorem index_add {i j : Nat} (h : i + j < Nat.pow 2 64) :
    evalBinOp .add (uintV .isize i) (uintV .isize j) =
      .ok (uintV .isize (i + j)) := by
  have hSmall : ∀ {n : Nat}, n < Nat.pow 2 64 →
      (BitVec.ofNat 128 n).toNat = n := fun hN => Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le hN (Nat.le_of_ble_eq_true rfl))
  have hI := hSmall (Nat.lt_of_le_of_lt (Nat.le_add_right i j) h)
  have hJ := hSmall (Nat.lt_of_le_of_lt (Nat.le_add_left j i) h)
  rw [evalBinOp_add_unsigned_eq .isize
    (by rw [hI]; exact Nat.lt_of_le_of_lt (Nat.le_add_right i j) h)
    (by rw [hJ]; exact Nat.lt_of_le_of_lt (Nat.le_add_left j i) h), hI, hJ,
    show Nat.mod (i + j) (intWidthModulus .isize) = i + j from
      Nat.mod_eq_of_lt h]

/-- Row `i` of `len` rows of `size` bytes each lies in the table. -/
theorem row_le {off i len size n : Nat} (hI : i < len)
    (hLe : off + len * size ≤ n) : off + i * size + size ≤ n := by
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right size hI) off)
    hLe

/-- `get_unchecked(i)` on a slice of a table, for an index in bounds. -/
theorem TableV2.get {m : MemoryState} {aid : AllocId} {k n : Nat}
    {T : List RodataByte} {a : Allocation} (h : TableV2 m aid k n T a)
    {t : MirTy} {off size len i : Nat} (hB : ByteArrayV2 t size)
    (hPos : 0 < size) (hLe : off + len * size ≤ n) (hI : i < len) :
    execCoreCallOpWithMemOutcome m .sliceGetUncheckedIndex
      [(.ref .shared (.slice t),
          .slicePtr (tablePtr aid off) (UInt64.ofNat len)),
        (.int .isize false, uintV .isize i)] (.ref .shared t) =
          .ok (.ptr (tablePtr aid (off + i * size))) m := by
  have hP := hB.plain
  have hLen : len < Nat.pow 2 64 := Nat.lt_trans (Nat.lt_of_le_of_lt
    (Nat.le_trans (le_mul_pos len hPos)
      (Nat.le_trans (Nat.le_add_left _ _) hLe)) h.small) isize_lt
  have hIdx : (truncateBits .isize (BitVec.ofNat 128 i)).toNat = i := by
    rw [truncateBits_ofNat_of_lt .isize (Nat.lt_trans hI hLen)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_trans hI hLen)
      (Nat.le_of_ble_eq_true rfl))
  have hMul : i * size + size ≤ len * size := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right size hI
  have hEnd : off + i * size ≤ n := Nat.le_trans (Nat.add_le_add_left
    (Nat.le_trans (Nat.le_add_right _ _) hMul) off) hLe
  let ⟨hOff, _, _⟩ := h.part (size := 0) (Nat.le_trans
    (Nat.le_add_right off (len * size)) hLe)
  have hAdd : ptrAddInMem m size (tablePtr aid off) i =
      .ok (tablePtr aid (off + i * size)) := by
    unfold ptrAddInMem
    dsimp only
    refine stepF ?_ ?_
    · rw [show Nat.blt (i * size) isizeMaxBytes = true from ble_of_le
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hEnd)
          h.small)]
      rfl
    · rw [h.acc.find, hOff]
      dsimp only
      refine stepF ?_ rfl
      have hB := h.acc.bounds
      rw [Nat.zero_add] at hB
      rw [h.acc.live, ble_of_le (Nat.le_trans hEnd hB)]
      rfl
  have hCore : execCoreCallOp m .sliceGetUncheckedIndex
      [(.ref .shared (.slice t),
          .slicePtr (tablePtr aid off) (UInt64.ofNat len)),
        (.int .isize false, uintV .isize i)] (.ref .shared t) =
          .ok (.ptr (tablePtr aid (off + i * size))) := by
    unfold execCoreCallOp
    dsimp only
    refine stepF ?_ (stepF rfl ?_)
    · rw [hP.owned, tyBeq, Bool.or_true]
      rfl
    · rw [h.sliceValid hB hPos hLe]
      dsimp only
      rw [hIdx, ofNat_toNat hLen]
      refine stepF ?_ ?_
      · rw [show Nat.blt i len = true from ble_of_le hI]
        rfl
      · rw [hB.layout.1]
        dsimp only
        rw [hAdd]
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    execCoreCallWithMemOutcome execAllocCoreCallInfallible
  dsimp only
  rw [hCore]

/-- `TABLE.get_unchecked(i)`. -/
theorem TableV2.lookup {m : MemoryState} {aid : AllocId} {k n : Nat}
    {T : List RodataByte} {a : Allocation} (h : TableV2 m aid k n T a) {i : Nat}
    (hI : i < n) :
    execCoreCallOpWithMemOutcome m .sliceGetUncheckedIndex
      [(.ref .shared (.slice (.int .i8 false)),
          .slicePtr (tablePtr aid 0) (UInt64.ofNat n)),
        (.int .isize false, uintV .isize i)] (.ref .shared (.int .i8 false)) =
          .ok (.ptr (tablePtr aid i)) m := by
  have hG := h.get (off := 0) .byte (Nat.le_refl _)
    (Nat.le_of_eq (by rw [Nat.zero_add, Nat.mul_one])) hI
  rw [Nat.mul_one, Nat.zero_add] at hG
  exact hG

theorem check_tablePtr {t : MirTy} {n : Nat} (hB : ByteArrayV2 t n)
    (aid : AllocId) (off : Nat) :
    checkValV2 (.ptr (tablePtr aid off)) (.ref .shared t) = true :=
  (checkValV2_ref_sized_iff hB.plain.sized (by
    rw [hB.plain.notFmt]; rfl)).mpr ⟨_, rfl, rfl⟩

theorem byte_lt {b : Nat} (h : b < 256) : b < Nat.pow 2 64 :=
  Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true rfl)

theorem decode_byte (b : UInt8) :
    decodeValV2 profileV2TargetEndian (.int .i8 false) [.init b none] =
      .ok (some (uintV .i8 b.toNat)) :=
  (Anneal.MirWp.LeBytesBridge.decodeVal_int_of_initBytes?
    profileV2TargetEndian .i8 false (bs := [.init b none]) (raw := [b]) rfl
      rfl).1

/-- A pointer to the byte `b` at `off` in a table reads `b`. -/
@[expose] def EntryV2 (m : MemoryState) (aid : AllocId) (off b : Nat) : Prop :=
  ∀ {bl : List MirTy} {l : List LocalSlot} {vt : List VTableDesc}
    {i : LocalId},
    Trusted.MirSemantics.getElem? bl i = some (.ref .shared (.int .i8 false)) →
    Trusted.MirSemantics.getElem? l i =
      some (.immediate (some (.ptr (tablePtr aid off)))) →
    evalRvalueV2 bl l m (.int .i8 false) (.use (.copy ⟨i, [.deref]⟩)) vt =
      .ok (uintV .i8 b, l, m)

/-- An entry of a table is at most the bound that was established for the
table. -/
theorem TableV2.entry {m : MemoryState} {aid : AllocId} {k n : Nat}
    {T : List RodataByte} {a : Allocation} (h : TableV2 m aid k n T a)
    {off : Nat} (hOff : off < n) :
    ∃ b, b ≤ k ∧ b < 256 ∧ EntryV2 m aid off b := by
  let ⟨b, hB, hBytes⟩ := tableLe_get h.entries hOff
  let ⟨hO, hAcc, _⟩ := h.part (off := off) (size := 1) hOff
  have hLoad : loadIndirectV2 m (.int .i8 false)
      ⟨aid, (UInt64.ofNat off).toNat⟩ =
        .ok (some (uintV .i8 b.toNat)) := by
    unfold loadIndirectV2
    rw [layout_int]
    dsimp only
    rw [show readBytes m ⟨aid, (UInt64.ofNat off).toNat⟩ (intLayout .i8).size
      (intLayout .i8).alignLog2 = _ from hAcc.read, hO, h.bytes, hBytes]
    dsimp only
    rw [decode_byte]
  refine ⟨b.toNat, hB, b.toBitVec.isLt, fun {bl l vt i} hTy hSlot => ?_⟩
  have hRd : readPlaceV2 bl l m false ⟨i, [.deref]⟩ =
      .ok (.int .i8 false, some (uintV .i8 b.toNat), l, m) := by
    unfold readPlaceV2
    dsimp only
    rw [hTy, hSlot]
    dsimp only
    rw [iteF false rfl, iteF (!List.isEmpty ([] : List ProjectionElem)) rfl,
      iteF (isUnsizedTy (.int .i8 false)) rfl, layout_int]
    dsimp only
    rw [hLoad]
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [hRd]
  rfl

/-- `move _i as usize` of a `u8`. -/
theorem cast_byte {bl : List MirTy} {l l' : List LocalSlot} {m : MemoryState}
    {vt : List VTableDesc} {i : LocalId} {b : Nat} (hB : b < 256)
    (hTy : Trusted.MirSemantics.getElem? bl i = some (.int .i8 false))
    (hSlot : Trusted.MirSemantics.getElem? l i =
      some (.immediate (some (uintV .i8 b))))
    (hSet : Trusted.MirSemantics.setElem? l i
      (liveUninitSlot (.int .i8 false)) = some l') :
    evalRvalueV2 bl l m (.int .isize false)
      (.cast .intToInt (.move ⟨i, []⟩) (.int .isize false)) vt =
        .ok (uintV .isize b, l', m) := by
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [readPlaceV2_move_local (mem := m) hTy hSlot rfl hSet]
  dsimp only
  rw [byte_to_usize hB]
  rfl

/-- `usize::from(x)` of a `u8`. -/
theorem from_byte {m : MemoryState} {b : Nat} (hB : b < 256) :
    execCoreCallOpWithMemOutcome m (.intFrom .i8 false .isize false)
      [(.int .i8 false, uintV .i8 b)] (.int .isize false) =
        .ok (uintV .isize b) m := by
  have hE : execIntFrom .i8 false .isize false
      [(.int .i8 false, uintV .i8 b)] (.int .isize false) =
        .ok (uintV .isize b) := byte_to_usize hB
  change CoreCallOutcome.ofExcept (match execIntFrom .i8 false .isize false
      [(.int .i8 false, uintV .i8 b)] (.int .isize false) with
    | .ok v => Except.ok (v, m)
    | .error k => Except.error k) = _
  rw [hE]
  rfl

/-- `move _i + move _j` of two indexes. -/
theorem add_indexes {bl : List MirTy} {l l1 l2 : List LocalSlot}
    {m : MemoryState} {vt : List VTableDesc} {i j : LocalId} {x y : Nat}
    (hSum : x + y < Nat.pow 2 64)
    (hTi : Trusted.MirSemantics.getElem? bl i = some (.int .isize false))
    (hSi : Trusted.MirSemantics.getElem? l i =
      some (.immediate (some (uintV .isize x))))
    (hL1 : Trusted.MirSemantics.setElem? l i
      (liveUninitSlot (.int .isize false)) = some l1)
    (hTj : Trusted.MirSemantics.getElem? bl j = some (.int .isize false))
    (hSj : Trusted.MirSemantics.getElem? l1 j =
      some (.immediate (some (uintV .isize y))))
    (hL2 : Trusted.MirSemantics.setElem? l1 j
      (liveUninitSlot (.int .isize false)) = some l2) :
    evalRvalueV2 bl l m (.int .isize false)
      (.binaryOp .add (.move ⟨i, []⟩) (.move ⟨j, []⟩)) vt =
        .ok (uintV .isize (x + y), l2, m) := by
  unfold evalRvalueV2
  dsimp only
  unfold evalPrimitiveOperandV2 evalOperandToSlotV2
  dsimp only
  rw [readPlaceV2_move_local (mem := m) hTi hSi rfl hL1]
  dsimp only
  rw [iteF (!isPrimitiveReadableTy (.int .isize false)) rfl]
  dsimp only
  rw [readPlaceV2_move_local (mem := m) hTj hSj rfl hL2]
  dsimp only
  rw [iteF (!isPrimitiveReadableTy (.int .isize false)) rfl]
  dsimp only
  rw [index_add hSum]

/-! ## Steps that use an entry -/

/-- `copy place ^ move _j` of the bytes `x` and `y`. -/
theorem xor_bytes {x y : Nat} (hX : x < 256) (hY : y < 256) :
    ∃ z, z < 256 ∧ ∀ {bl : List MirTy} {l l' : List LocalSlot}
      {m : MemoryState} {vt : List VTableDesc} {pl : Place} {j : LocalId},
      readPlaceV2 bl l m false pl =
        .ok (.int .i8 false, some (uintV .i8 x), l, m) →
      Trusted.MirSemantics.getElem? bl j = some (.int .i8 false) →
      Trusted.MirSemantics.getElem? l j =
        some (.immediate (some (uintV .i8 y))) →
      Trusted.MirSemantics.setElem? l j (liveUninitSlot (.int .i8 false)) =
        some l' →
      evalRvalueV2 bl l m (.int .i8 false)
        (.binaryOp .bitXor (.copy pl) (.move ⟨j, []⟩)) vt =
          .ok (uintV .i8 z, l', m) := by
  have hSmall : ∀ {n : Nat}, n < 256 → (BitVec.ofNat 128 n).toNat = n :=
    fun hN => Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le hN (Nat.le_of_ble_eq_true rfl))
  have hOp := evalBinOp_bitXor_eq .i8 false (BitVec.ofNat 128 x)
    (BitVec.ofNat 128 y) (by rw [hSmall hX]; exact hX)
    (by rw [hSmall hY]; exact hY)
  let ⟨z, hZ, hV⟩ := byte_inv (checkValV2_int_iff.mpr ⟨_, rfl,
    truncateBits_idem .i8 (BitVec.ofNat 128 (Nat.xor
      (BitVec.ofNat 128 x).toNat (BitVec.ofNat 128 y).toNat))⟩)
  refine ⟨z, hZ, fun {bl l l' m vt pl j} hRd hTy hSlot hSet => ?_⟩
  unfold evalRvalueV2
  dsimp only
  unfold evalPrimitiveOperandV2 evalOperandToSlotV2
  dsimp only
  rw [hRd]
  dsimp only
  rw [iteF (!isPrimitiveReadableTy (.int .i8 false)) rfl]
  dsimp only
  rw [readPlaceV2_move_local (mem := m) hTy hSlot rfl hSet]
  dsimp only
  rw [iteF (!isPrimitiveReadableTy (.int .i8 false)) rfl]
  dsimp only
  rw [hOp, hV]

/-- One `assign` step to a place behind a reference. -/
theorem step_store {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l l1 l2 : List LocalSlot}
    {cm : CallerMemory} {m m1 m2 : MemoryState} {dst : Place}
    {dest : PlaceDestV2} {rv : Rvalue} {ty : MirTy} {v : Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i =
      some (.assign dst rv))
    (hTy : placeStaticTyV2 body.locals dst = some ty)
    (hDest : resolvePlaceDestV2 body.locals l m dst ty = .ok dest)
    (hRv : evalRvalueV2 body.locals l m ty rv body.vtables = .ok (v, l1, m1))
    (hW : writePlaceDestV2 l1 m1 dest ty v = .ok (l2, m2))
    (hHaz : checkAssignCopyHazardV2 body.locals l m dest ty rv = .ok () := by
      rfl) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId b (i + 1) l2) cm m2) := by
  rw [evalStepV2_stmt hBody hBB hStmt]
  unfold evalStatementV2
  dsimp only
  rw [hTy]
  dsimp only
  rw [hDest]
  dsimp only
  rw [hRv]
  dsimp only
  rw [hW]
  dsimp only
  rw [hHaz]

end Anneal.ConstTableV2

end
