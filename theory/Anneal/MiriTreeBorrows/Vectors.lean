-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MiriTreeBorrows.Fields
public import Anneal.MiriTreeBorrows.Usize

public section

/-! Calls of the methods of `Vec`, and slices made from its pointer. -/

namespace Anneal.MiriTreeBorrows.Vectors

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Generic
open Anneal.MiriTreeBorrows Anneal.MiriTreeBorrows.Script
open Anneal.MiriTreeBorrows.Steps Anneal.MiriTreeBorrows.Fields

/-! ## Vectors -/

/-- A vector in memory -/
theorem vec_of_stored {m : MemoryState} {aid : AllocId} {a : Allocation}
    {off : Nat} {lay : LayoutData} {elem : MirTy} {v : Val}
    (h : Stored m aid a off lay (.vec elem) v) :
    ∃ block start cap len, v = .vec ⟨block, start, .isize⟩ cap len := by
  have h : (if !Nat.beq ((a.bytes.drop off).take lay.size).length 24
      then (.error .unsupported : Except FaultKind (Option Val))
      else .ok (decodeVecHandleV2 profileV2TargetEndian
        ((a.bytes.drop off).take lay.size))) = .ok (some v) := h.decodes
  have ⟨_, h⟩ := V2Memory.Internal.ite_err_eq_ok h
  have h := Except.ok.inj h
  unfold decodeVecHandleV2 at h
  dsimp only at h
  cases hp : initBytes? (vecWordV2 ((a.bytes.drop off).take lay.size)
      vecPtrOffsetV2) with
  | none => rw [hp] at h; cases h
  | some p =>
    cases hprov : readPtrProv? (vecWordV2 ((a.bytes.drop off).take lay.size)
        vecPtrOffsetV2) with
    | none => rw [hp, hprov] at h; cases h
    | some prov =>
      cases hcap : initBytes? (vecWordV2 ((a.bytes.drop off).take lay.size)
          vecCapOffsetV2) with
      | none => rw [hp, hprov, hcap] at h; cases h
      | some c =>
        cases hlen : initBytes? (vecWordV2 ((a.bytes.drop off).take lay.size)
            vecLenOffsetV2) with
        | none => rw [hp, hprov, hcap, hlen] at h; cases h
        | some l =>
          rw [hp, hprov, hcap, hlen] at h
          dsimp only at h
          cases hc : Nat.blt (decodeUInt profileV2TargetEndian c)
              isizeMaxBytes with
          | false => rw [hc] at h; cases h
          | true => rw [hc] at h; cases h; exact ⟨_, _, _, _, rfl⟩

/-- `m` has at `off` of allocation `aid` a valid `Vec<elem>` with the buffer
pointer `buf`, which `elem` does not make own other buffers. -/
structure IsVec (m : MemoryState) (aid : AllocId) (a : Allocation)
    (off : UInt64) (elem : MirTy) (buf : PtrVal) (cap len : UInt64) :
    Prop where
  data : isOwnedDataTyV2 elem = true ∧ isOwnedDataTyV2 (.vec elem) = true
  closed : recResolveV2 none elem = some elem
  noHandle : tyHasHeapHandleV2 elem = false
  noCell : tyContainsUnsafeCellOrAtomic (.vec elem) = false
  stored : Stored m aid a off.toNat ⟨24, 3⟩ (.vec elem) (.vec buf cap len)
  apart : ∀ b, buf.allocId = some b → Nat.beq aid b = false
  capacity : Nat.blt cap.toNat isizeMaxBytes = true
  buffer : ownedHeapBufValidInMem m true elem buf cap len = .ok ()
  plain : tbValBytesProvOk ((a.bytes.drop off.toNat).take 24)
    (.vec buf cap len) (.vec elem) = true

/-- The check of a buffer reads only the allocation of the buffer. -/
private theorem buffer_congr {m m' : MemoryState} {isMut : Bool} {elem : MirTy}
    {p : PtrVal} {cap len : UInt64}
    (h : ∀ b, p.allocId = some b → findAllocation b m'.allocations =
      findAllocation b m.allocations) :
    ownedHeapBufValidInMem m' isMut elem p cap len =
      ownedHeapBufValidInMem m isMut elem p cap len := by
  unfold ownedHeapBufValidInMem heapBufValidInMem zeroCapPtrValidInMem
  cases hp : p.allocId with
  | none => rfl
  | some b => dsimp only; rw [h b hp]

/-- A vector stays in a memory that keeps its handle and its buffer. -/
theorem IsVec.keep {m m' : MemoryState} {keep : AllocId → Bool} {aid : AllocId}
    {a : Allocation} {off : UInt64} {elem : MirTy} {buf : PtrVal}
    {cap len : UInt64} (h : IsVec m aid a off elem buf cap len)
    (hm : MemFrameExt keep m m') (haid : keep aid = true)
    (hbuf : ∀ b, buf.allocId = some b →
      keep b = true ∧ ∃ c, findAllocation b m.allocations = some c) :
    IsVec m' aid a off elem buf cap len :=
  { h with
    stored := h.stored.keep hm haid
    buffer := (buffer_congr fun b hb => by
      let ⟨hk, c, hc⟩ := hbuf b hb
      exact (hm.frameEq b c hk hc).trans hc.symm).trans h.buffer }

/-- Bytes beside the pointer of a vector do not carry provenance, if the
arguments reach no other pointer. -/
theorem plain_beside {tys : List MirTy} {args : List Val} {cm : CallerMemory}
    {aid : AllocId} {a : Allocation} {p : Nat} (off size : Nat)
    (h : callerBytesPlainTb tys args cm = true)
    (hwords : argPtrWordsTb tys args = [⟨aid, p⟩])
    (hfind : findAllocation aid cm.allocations = some a)
    (hbeside : off + size ≤ p ∨ p + 8 ≤ off) :
    tbBytesHaveNoProv ((a.bytes.drop off).take size) = true := by
  refine Entry.no_provenance off size h hwords hfind fun w hw _ x hl hu => ?_
  cases hw with
  | tail _ hw => cases hw
  | head =>
    refine bool_eq_false_of_ne_true fun hb => ?_
    have h1 : p ≤ x := Nat.le_of_ble_eq_true (bool_and_left hb)
    have h2 : x < p + 8 := lt_of_blt_true (bool_and_right hb)
    cases hbeside with
    | inl h => exact absurd (Nat.lt_of_lt_of_le hu h) (Nat.not_lt_of_le h1)
    | inr h => exact absurd (Nat.lt_of_lt_of_le h2 h) (Nat.not_lt_of_le hl)

/-- The vector at the start of a struct behind a mutable reference -/
theorem vec_field {m : MemoryState} {aid : AllocId} {a : Allocation}
    {off : UInt64} {size : Nat} {l : StructLayout} {offs : List Nat}
    {elem : MirTy} {fs : List MirTy} {vs : List Val}
    (h : Stored m aid a off.toNat ⟨size, 3⟩ (.struct_ l (.vec elem :: fs))
      (.tuple vs))
    (howned : recOwnedValidFromV2 m true [aid] (.struct_ l (.vec elem :: fs))
      (.tuple vs) = .ok ())
    (hoffs : l.fieldOffsets = 0 :: offs) (hsize : 24 ≤ size)
    (hdata : isOwnedDataTyV2 elem = true ∧ isOwnedDataTyV2 (.vec elem) = true)
    (hclosed : recResolveV2 none elem = some elem)
    (hheap : tyHasHeapHandleV2 elem = false)
    (hcell : tyContainsUnsafeCellOrAtomic (.vec elem) = false)
    (hplain1 : tbBytesHaveNoProv ((a.bytes.drop off.toNat).take 8) = true)
    (hplain2 : tbBytesHaveNoProv ((a.bytes.drop (off.toNat + 16)).take 8) =
      true) :
    ∃ block start cap len others,
      vs = .vec ⟨block, start, .isize⟩ cap len :: others ∧
      IsVec m aid a off elem ⟨block, start, .isize⟩ cap len := by
  let ⟨v, hv, hstored⟩ := h.field (i := 0) (sub := 0) (fty := .vec elem)
    (flay := ⟨24, 3⟩) (by rw [hoffs]; rfl) rfl rfl
    (by rw [Nat.zero_add]; exact hsize) rfl rfl
  let ⟨block, start, cap, len, he⟩ := vec_of_stored hstored
  subst he
  cases vs with
  | nil => cases hv
  | cons w vs =>
    cases hv
    let ⟨h1, h2, h3⟩ := owned_buffer hclosed hheap howned
    refine ⟨block, start, cap, len, vs, rfl, hdata, hclosed, hheap, hcell,
      hstored, h1, h2, h3, ?_⟩
    change (tbBytesHaveNoProv (((a.bytes.drop off.toNat).take 24).take 8) &&
      tbBytesHaveNoProv ((((a.bytes.drop off.toNat).take 24).drop 16).take 8)) =
        true
    rw [V2Memory.Internal.list_take_drop, V2Memory.Internal.list_drop_drop,
      V2Memory.Internal.list_take_take_le _ _ _ (by decide),
      V2Memory.Internal.list_take_take_le _ _ _ (by decide), hplain1]
    exact hplain2

section

variable {roots : List (AllocId × Nat)} {m : MemoryState}

private theorem seed_int {nested : AllocId → Nat → MirTy → List MemPtrTag →
      List MemPtrTag} {aid : AllocId} {off : Nat} {v : Val} {w : IntWidth}
    {s : Bool} {acc : List MemPtrTag} :
    tbSeedPointeePtrTags roots nested aid off v (.int w s) acc = acc := by
  cases v with
  | optionVal o => cases o <;> rfl
  | _ => rfl

private theorem seed_int_fields {nested : AllocId → Nat → MirTy →
      List MemPtrTag → List MemPtrTag} {aid : AllocId} {off : Nat}
    {acc : List MemPtrTag} :
    ∀ {vs : List Val} {fs : List MirTy} {offs : List Nat},
      (∀ t, t ∈ fs → ∃ w s, t = .int w s) →
      tbSeedPointeeFieldTags roots nested aid off vs fs offs acc = acc
  | [], fs, offs, _ => by cases fs <;> cases offs <;> rfl
  | _ :: _, [], offs, _ => by cases offs <;> rfl
  | _ :: _, _ :: _, [], _ => rfl
  | v :: vs, f :: fs, off' :: offs, h => by
    let ⟨w, s, hf⟩ := h f (.head _)
    subst hf
    change tbSeedPointeeFieldTags roots nested aid off vs fs offs
      (tbSeedPointeePtrTags roots nested aid (off + off') v (.int w s) acc) =
        acc
    rw [seed_int]
    exact seed_int_fields fun t ht => h t (.tail _ ht)

private theorem seed_int_args {fuel : Nat} {acc : List MemPtrTag} :
    ∀ {vs : List Val} {tys : List MirTy},
      (∀ t, t ∈ tys → ∃ w s, t = .int w s) →
      tbSeedEntryMemTagsList [] roots m fuel vs tys acc = acc
  | [], tys, _ => by cases tys <;> rfl
  | _ :: _, [], _ => rfl
  | v :: vs, ty :: tys, h => by
    let ⟨w, s, hty⟩ := h ty (.head _)
    subst hty
    have hv : tbSeedEntryValMemTags [] roots m fuel v (.int w s) acc = acc := by
      cases v with
      | optionVal o => cases o <;> rfl
      | _ => rfl
    change tbSeedEntryMemTagsList [] roots m fuel vs tys
      (tbSeedEntryValMemTags [] roots m fuel v (.int w s) acc) = acc
    rw [hv]
    exact seed_int_args fun t ht => h t (.tail _ ht)

private theorem seed_place {fuel aid off : Nat} {pt : MirTy} {lay : LayoutData}
    {a : Allocation} {v : Val} {acc : List MemPtrTag}
    (hlay : layoutOfTyV2 pt = some lay)
    (hfind : findAllocation aid m.allocations = some a)
    (hv : decodeValV2 profileV2TargetEndian pt
      ((a.bytes.drop off).take lay.size) = .ok (some v)) :
    tbSeedDecodedPointeeAt roots m (fuel + 1) [] aid off pt acc =
      tbSeedPointeePtrTags roots
        (tbSeedDecodedPointeeAt roots m fuel [(aid, off)]) aid off v pt
        acc := by
  -- Not `unfold`: Lean proves its equation for this function with `Quot.sound`.
  change (match layoutOfTyV2 pt, findAllocation aid m.allocations with
    | some lay, some a => _
    | _, _ => _) = _
  rw [hlay, hfind]
  dsimp only
  rw [hv]

private theorem fuel_succ (n : Nat) : ∀ d, ∃ k, Nat.max (n + 1) d = k + 1
  | 0 => ⟨n, rfl⟩
  | d + 1 =>
    match Nat.decLe (n + 1) (d + 1) with
    | isTrue h => ⟨d, ite_eq_left h⟩
    | isFalse h => ⟨n, ite_eq_right h⟩

/-- At entry, the only pointer behind a mutable reference to that struct is the
one to the buffer, which has the root tag of the buffer. -/
theorem vec_field_seeds {aid : AllocId} {a : Allocation} {off : UInt64}
    {lay : LayoutData} {l : StructLayout} {offs : List Nat} {elem : MirTy}
    {fs tys : List MirTy} {buf : PtrVal} {cap len : UInt64}
    {others vs : List Val}
    (h : Stored m aid a off.toNat lay (.struct_ l (.vec elem :: fs))
      (.tuple (.vec buf cap len :: others)))
    (hoffs : l.fieldOffsets = 0 :: offs)
    (helem : (tyHasRawPtrTb elem || tyHasHeapHandleV2 elem ||
      isBytePairTb elem) = false)
    (hfs : ∀ t, t ∈ fs → ∃ w s, t = .int w s)
    (htys : ∀ t, t ∈ tys → ∃ w s, t = .int w s) :
    tbSeedEntryMemTags roots m (.ref .mut (.struct_ l (.vec elem :: fs)) :: tys)
        (.ptr ⟨some aid, off, .isize⟩ :: vs) [] =
      match buf.allocId with
      | none => []
      | some b =>
        match tbLookupRootTag b roots with
        | none => []
        | some r => [⟨aid, off.toNat + vecPtrOffsetV2, r⟩] := by
  let ⟨k, hk⟩ := fuel_succ (m.allocations.length + 1)
    (tyListRefNestDepthTb (.ref .mut (.struct_ l (.vec elem :: fs)) :: tys))
  unfold tbSeedEntryMemTags
  dsimp only
  rw [hk]
  change tbSeedEntryMemTagsList [] roots m (k + 1) vs tys
    (tbSeedDecodedPointeeAt roots m (k + 1) [] aid off.toNat
      (.struct_ l (.vec elem :: fs)) []) = _
  rw [seed_int_args htys, seed_place h.layout h.find h.decodes]
  change tbSeedPointeeFieldTags roots _ aid off.toNat
    (.vec buf cap len :: others) (.vec elem :: fs) l.fieldOffsets [] = _
  rw [hoffs]
  change tbSeedPointeeFieldTags roots _ aid off.toNat others fs offs
    (tbSeedPointeePtrTags roots _ aid off.toNat (.vec buf cap len) (.vec elem)
      []) = _
  rw [seed_int_fields hfs]
  cases buf with
  | mk id start width =>
    cases id with
    | none => rfl
    | some b =>
      change (if tyHasRawPtrTb elem || tyHasHeapHandleV2 elem ||
        isBytePairTb elem then _ else _) = _
      rw [helem, ite_false_of (fun h => nomatch h)]
      dsimp only
      cases tbLookupRootTag b roots with
      | none => rfl
      | some r => rfl

theorem seed_tag {aid off r : Nat} :
    tbLookupMemTag aid off [⟨aid, off, r⟩] = some r := by
  unfold tbLookupMemTag
  dsimp only
  rw [nat_beq_refl, nat_beq_refl]
  rfl

/-- The walk enters no buffer for integers. -/
private theorem walk_ints {rec : List AllocId → MirTy → Val →
      Except FaultKind (List AllocId)} {vis vis' : List AllocId} :
    ∀ {fs : List MirTy} {vs : List Val},
      (∀ t, t ∈ fs → ∃ w s, t = .int w s) →
      recOwnedWalkListV2 m true rec none vis fs vs = .ok vis' → vis' = vis
  | [], [], _, h => by cases h; rfl
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | t :: _, _ :: _, hfs, h => by
    let ⟨w, s, ht⟩ := hfs t (.head _)
    subst ht
    exact walk_ints (fun t ht => hfs t (.tail _ ht)) h

/-- A struct that begins with a vector is none of the types of the library for
which `ownedRootsV2` and `bufferRootsV2` have rules of their own. -/
private theorem not_service {l : StructLayout} {elem : MirTy}
    {fs : List MirTy} :
    arcServiceLayout (.struct_ l (.vec elem :: fs)) = none :=
  arcServiceLayout.eq_2 _ fun _ _ h => nomatch h

private theorem not_view {l : StructLayout} {elem : MirTy} {fs : List MirTy} :
    isEntryViewV2 (.struct_ l (.vec elem :: fs)) = false :=
  isEntryViewV2.eq_2 _ fun _ _ h => nomatch h

private theorem not_pair {l : StructLayout} {elem : MirTy} {fs : List MirTy} :
    isBytePairV2 (.struct_ l (.vec elem :: fs)) = false :=
  isBytePairV2.eq_2 _ fun _ _ h => nomatch h

/-- A vector without handles in its elements borrows nothing. -/
private theorem not_borrowing {elem : MirTy}
    (hheap : tyHasHeapHandleV2 elem = false) :
    isBorrowingVectorV2 (.vec elem) = false := by
  change (tyHasHeapHandleV2 elem &&
    (isByteCow elem || isBytePairV2 elem)) = false
  rw [hheap]
  rfl

private theorem no_vector : ∀ {fs : List MirTy} {vs : List Val},
    (∀ t, t ∈ fs → ∃ w s, t = .int w s) →
    (fs.zip vs).find? (fun x => isBorrowingVectorV2 x.1) = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | t :: ts, _ :: vs, hfs => by
    have hrest := no_vector (fs := ts) (vs := vs)
      fun t ht => hfs t (.tail _ ht)
    let ⟨w, s, ht⟩ := hfs t (.head _)
    subst ht
    exact hrest

private theorem buffer_roots {l : StructLayout} {elem : MirTy}
    {fs : List MirTy} {buf : PtrVal} {cap len : UInt64} {others : List Val}
    {root : OwnedRootV2} (hheap : tyHasHeapHandleV2 elem = false)
    (hfs : ∀ t, t ∈ fs → ∃ w s, t = .int w s) :
    bufferRootsV2 m (.struct_ l (.vec elem :: fs))
      (.tuple (.vec buf cap len :: others)) root = some [root] := by
  have hslot : borrowingVectorSlotV2 (.struct_ l (.vec elem :: fs))
      (.tuple (.vec buf cap len :: others)) = none := by
    change (match (match isBorrowingVectorV2 (.vec elem) with
        | true => some (MirTy.vec elem, Val.vec buf cap len)
        | false => (fs.zip others).find? fun x => isBorrowingVectorV2 x.1) with
      | some (.vec e, .vec p _ n) => some (e, p, n)
      | _ => none) = none
    rw [not_borrowing hheap]
    dsimp only
    rw [no_vector hfs]
  unfold bufferRootsV2
  rw [not_pair, hslot]
  rfl

/-- The only heap buffer that is reached through that reference is that of the
vector. -/
theorem vec_field_roots {aid : AllocId} {a : Allocation} {off : UInt64}
    {lay : LayoutData} {l : StructLayout} {elem : MirTy} {fs : List MirTy}
    {buf : PtrVal} {cap len : UInt64} {others : List Val}
    {rs : List OwnedRootV2}
    (h : Stored m aid a off.toNat lay (.struct_ l (.vec elem :: fs))
      (.tuple (.vec buf cap len :: others)))
    (hclosed : recResolveV2 none elem = some elem)
    (hheap : tyHasHeapHandleV2 elem = false)
    (hfs : ∀ t, t ∈ fs → ∃ w s, t = .int w s)
    (hrs : ownedRootsListV2 m [.ref .mut (.struct_ l (.vec elem :: fs))]
      [.ptr ⟨some aid, off, .isize⟩] = some rs) :
    rs = [(true, some aid, match buf.allocId with
      | none => []
      | some b => [b])] := by
  have hwalk : ∀ {fp : List AllocId}, ownedFootprintV2 m true []
      (.struct_ l (.vec elem :: fs)) (.tuple (.vec buf cap len :: others)) =
        some fp →
      fp = match buf.allocId with
        | none => []
        | some b => [b] := by
    intro fp hfp
    unfold ownedFootprintV2 recOwnedValidAtV2 at hfp
    dsimp only [recOwnedWalkV2, recOwnedWalkListV2] at hfp
    rw [hclosed] at hfp
    dsimp only at hfp
    cases hstr : stringFieldsValidV2 m l (.vec elem :: fs)
        (.vec buf cap len :: others) with
    | false => rw [hstr] at hfp; cases hfp
    | true =>
    rw [hstr] at hfp
    dsimp only [Bool.not] at hfp
    rw [ite_false_of (fun h => nomatch h)] at hfp
    cases hcap : Nat.blt cap.toNat isizeMaxBytes with
    | false => rw [hcap] at hfp; cases hfp
    | true =>
      rw [hcap] at hfp
      dsimp only [Bool.not, recEnterBufV2] at hfp
      rw [ite_false_of (fun h => nomatch h), hheap] at hfp
      cases hbuf : ownedHeapBufValidInMem m true elem buf cap len with
      | error k =>
        rw [hbuf] at hfp
        cases hb : buf.allocId with
        | none => rw [hb] at hfp; cases hfp
        | some b => rw [hb] at hfp; cases hfp
      | ok =>
        rw [hbuf] at hfp
        cases hb : buf.allocId with
        | none =>
          rw [hb] at hfp
          dsimp only [Bool.not] at hfp
          rw [ite_true_of rfl] at hfp
          dsimp only at hfp
          cases hw : recOwnedWalkListV2 m true
              (recOwnedValidAtV2 m true (m.allocations.length + 1)) none []
              fs others with
          | error k => rw [hw] at hfp; cases hfp
          | ok vis => rw [hw] at hfp; cases hfp; exact walk_ints hfs hw
        | some b =>
          rw [hb] at hfp
          dsimp only [Bool.not] at hfp
          rw [show allocIdListContains b [] = false from rfl,
            ite_false_of (fun h => nomatch h)] at hfp
          dsimp only at hfp
          rw [ite_true_of rfl] at hfp
          dsimp only at hfp
          cases hw : recOwnedWalkListV2 m true
              (recOwnedValidAtV2 m true (m.allocations.length + 1)) none [b]
              fs others with
          | error k => rw [hw] at hfp; cases hfp
          | ok vis => rw [hw] at hfp; cases hfp; exact walk_ints hfs hw
  have hroots : ownedRootsV2 m (.ref .mut (.struct_ l (.vec elem :: fs)))
      (.ptr ⟨some aid, off, .isize⟩) =
        match ownedFootprintV2 m true [] (.struct_ l (.vec elem :: fs))
          (.tuple (.vec buf cap len :: others)) with
        | some fp => some [(true, some aid, fp)]
        | none => none := by
    change (match layoutOfTyV2 (.struct_ l (.vec elem :: fs)), some aid with
      | some lay, some aid => _
      | _, _ => _) = _
    rw [h.layout]
    dsimp only
    rw [h.find]
    dsimp only
    rw [h.decodes, not_service, not_view]
    refine (ite_false_of (fun h => nomatch h)).trans ?_
    refine (ite_false_of (fun h => nomatch h)).trans ?_
    refine (ite_false_of (fun h => nomatch h)).trans ?_
    refine (ite_false_of (fun h => nomatch h)).trans ?_
    have handle : tyHasHeapHandleV2 (.struct_ l (.vec elem :: fs)) = true := by
      change (isBytePairV2 (.struct_ l (.vec elem :: fs)) || true) = true
      exact Bool.or_true _
    rw [handle]
    refine (ite_false_of (fun h => nomatch h)).trans ?_
    dsimp only
    rw [show Mutability.beq .mut .mut = true from rfl]
    cases ownedFootprintV2 m true [] (.struct_ l (.vec elem :: fs))
        (.tuple (.vec buf cap len :: others)) with
    | none => rfl
    | some fp => exact buffer_roots hheap hfs
  rw [Entry.owned_roots_cons, hroots] at hrs
  cases hfp : ownedFootprintV2 m true [] (.struct_ l (.vec elem :: fs))
      (.tuple (.vec buf cap len :: others)) with
  | none => rw [hfp] at hrs; cases hrs
  | some fp =>
    rw [hfp] at hrs
    cases hrs
    exact congrArg (fun fp => [(true, some aid, fp)]) (hwalk hfp)

/-- The struct is not in the buffer of its vector. -/
theorem vec_field_apart {aid : AllocId} {a : Allocation} {off : UInt64}
    {lay : LayoutData} {l : StructLayout} {elem : MirTy} {fs tys : List MirTy}
    {buf : PtrVal} {cap len : UInt64} {others vs : List Val} {b : AllocId}
    (h : Stored m aid a off.toNat lay (.struct_ l (.vec elem :: fs))
      (.tuple (.vec buf cap len :: others)))
    (hclosed : recResolveV2 none elem = some elem)
    (hheap : tyHasHeapHandleV2 elem = false)
    (hfs : ∀ t, t ∈ fs → ∃ w s, t = .int w s)
    (howned : ownedTreeOkV2 m (.ref .mut (.struct_ l (.vec elem :: fs)) :: tys)
      (.ptr ⟨some aid, off, .isize⟩ :: vs) = true)
    (hb : buf.allocId = some b) : aid ≠ b := by
  intro hab
  unfold ownedTreeOkV2 at howned
  rw [Entry.owned_roots_cons] at howned
  cases h1 : ownedRootsV2 m (.ref .mut (.struct_ l (.vec elem :: fs)))
      (.ptr ⟨some aid, off, .isize⟩) with
  | none => rw [h1] at howned; cases howned
  | some rs =>
    have hrs := vec_field_roots h hclosed hheap hfs (rs := rs ++ []) (by
      rw [Entry.owned_roots_cons, h1]
      rfl)
    rw [List.append_nil, hb, hab] at hrs
    rw [h1, hrs] at howned
    cases h2 : ownedRootsListV2 m tys vs with
    | none => rw [h2] at howned; cases howned
    | some others =>
      rw [h2] at howned
      have hself : (!(Nat.beq b b || false)) = true :=
        bool_and_left (bool_and_left howned)
      rw [nat_beq_refl] at hself
      cases hself

end

namespace IsVec

variable {m : MemoryState} {aid : AllocId} {a : Allocation} {off : UInt64}
  {elem : MirTy} {buf : PtrVal} {cap len : UInt64}

theorem valid (h : IsVec m aid a off elem buf cap len) (req : Mutability) :
    refValidInMem m req (.vec elem) (.ptr ⟨some aid, off, .isize⟩) =
      .ok () := by
  have hmut : refValidInMem m .mut (.vec elem) (.ptr ⟨some aid, off, .isize⟩) =
      .ok () := by
    rw [V2Memory.Internal.refValidInMem_ptr_eq m .mut (.vec elem) _ rfl]
    unfold V2Memory.Internal.refPtrBody
    have h1 : ¬ (unsupportedSizedRefV2 (.vec elem) = true) := by
      unfold unsupportedSizedRefV2
      rw [h.data.2, Bool.or_true, Bool.not_true, Bool.and_false]
      exact fun h => nomatch h
    have hloans : keyBufferLoansV2 m (.vec elem) (.vec buf cap len) =
        .ok [] := by
      have hview : isBufferViewV2 (.vec elem) = false := by
        have hb : isBorrowingBufferV2 (.vec elem) = false :=
          not_borrowing h.noHandle
        unfold isBufferViewV2
        rw [hb]
        rfl
      unfold keyBufferLoansV2
      rw [hview]
      rfl
    have h2 : ¬ ((!a.live || !isInBounds a off.toNat 24 ||
        !isAligned a off.toNat 3) = true) := by
      rw [h.stored.live, h.stored.bounds, h.stored.aligned]
      exact fun h => nomatch h
    have h3 : ¬ ((Mutability.beq .mut .mut && Nat.blt 0 24 &&
        !Mutability.beq a.mutability .mut) = true) := by
      rw [h.stored.writable]
      exact fun h => nomatch h
    rw [ite_false_of h1, h.stored.layout]
    dsimp only
    rw [h.stored.find]
    dsimp only
    rw [ite_false_of h2, ite_false_of h3, h.noCell,
      ite_false_of (fun h => nomatch h), h.stored.decodes]
    dsimp only
    rw [hloans]
    dsimp only
    unfold recOwnedValidFromV2 recOwnedValidAtV2
    dsimp only [recOwnedWalkV2]
    rw [h.closed]
    dsimp only
    rw [h.capacity, ite_false_of (fun h => nomatch h)]
    unfold recEnterBufV2
    rw [show Mutability.beq .mut .mut = true from rfl, h.buffer, h.noHandle]
    cases hp : buf.allocId with
    | none => rfl
    | some b =>
      have hin : allocIdListContains b [aid] = false := by
        change (Nat.beq aid b || false) = false
        rw [h.apart b hp]
        rfl
      dsimp only
      rw [hin]
      rfl
  cases req with
  | «mut» => exact hmut
  | shared => exact refValid_shared_of_mut hmut

theorem read (h : IsVec m aid a off elem buf cap len) (req : Bool) :
    readVecFromRef m req elem ⟨some aid, off, .isize⟩ =
      .ok ⟨elem, buf, cap, len⟩ := by
  have helem : isVectorElementV2 elem = true := by
    unfold isVectorElementV2
    rw [h.data.1]
    rfl
  unfold readVecFromRef
  rw [helem, ite_false_of (fun h => nomatch h)]
  dsimp only
  rw [h.valid]
  dsimp only
  rw [h.stored.load]
  dsimp only [vecRefValidInMem, vecBufferValidInMem]
  rw [helem, ite_false_of (fun h => nomatch h), h.capacity,
    ite_false_of (fun h => nomatch h)]
  cases req with
  | true => rw [h.buffer]
  | false => rw [ownedHeapBufValidInMem_shared_of_mut h.buffer]

/-- The handle as a value. -/
theorem owned (h : IsVec m aid a off elem buf cap len) :
    ownedValidInMem m false (.vec elem) (.vec buf cap len) = .ok () := by
  refine ownedValidInMem_shared_of_mut (.vec elem) _ ?_
  unfold ownedValidInMem recOwnedValidV2 recOwnedValidAtV2
  dsimp only [recOwnedWalkV2]
  rw [h.closed]
  dsimp only
  rw [h.capacity, ite_false_of (fun h => nomatch h)]
  unfold recEnterBufV2
  rw [h.buffer, h.noHandle]
  cases buf.allocId <;> rfl

end IsVec

section

variable {spans : List Span} {root : AllocId → Nat} {tags : Nat → Nat}
  {F : List MiriFrameProtectors} {ops : List Op} {st : StateTb}

/-- A method that reads the words `j` of the `Vec` `i` through its reborrowed
`self`. -/
@[expose] def methodOps (req : Mutability) (implicit : Bool)
    (fid i j parent new : Nat) (ops : List Op) : List Op :=
  .enter fid ::
    .reborrow i parent new (kindOf req) (some fid) implicit ::
      .access j new .read :: .exit fid :: ops

private theorem method {i j parent new first : Nat} {req : Mutability}
    {aid : AllocId} {a : Allocation} {off : UInt64} {elem : MirTy}
    {buf : PtrVal} {cap len : UInt64} {tmeta : TbTypeMeta}
    {vtables : List VTableDesc}
    (h : Runs spans root tags st.tbState F
      (methodOps req tmeta.implicitWrites st.nextFrameId i j parent new ops))
    (hi : Nat.blt i spans.length = true) (hF : Nests F st.nextFrameId i new)
    (hspan : spanAt spans i = ⟨aid, off.toNat, 24⟩)
    (hj : Nat.blt j spans.length = true)
    (hwords : spanAt spans j = ⟨aid, off.toNat + first, 24 - first⟩)
    (hfirst : Nat.beq first 0 = false)
    (hv : IsVec st.mem aid a off elem buf cap len)
    (hall : ∀ s, s ∈ spans → Live st.mem .shared s)
    (hnew : tagsFrom (root aid) tags new = st.nextTag) :
    ∃ tb1 tb2 tb3,
      tbBeginTransientSliceCall tmeta { isFreeze := true } st
          (.ref req (.vec elem)) (.ptr ⟨some aid, off, .isize⟩)
          (.ptrTag (some (tagsFrom (root aid) tags parent))) vtables =
        .ok (st.nextFrameId, { st with
          nextFrameId := st.nextFrameId + 1
          nextTag := st.nextTag + 1
          tbState := tb1 }, .ptrTag (some st.nextTag)) ∧
      tbReadVector { st with
          nextFrameId := st.nextFrameId + 1
          nextTag := st.nextTag + 1
          tbState := tb1 } elem ⟨some aid, off, .isize⟩
          (.ptrTag (some st.nextTag)) first =
        .ok ({ st with
            nextFrameId := st.nextFrameId + 1
            nextTag := st.nextTag + 1
            tbState := tb2 }, ⟨elem, buf, cap, len⟩, .ptrTag (tbLookupMemTag aid
              (off.toNat + vecPtrOffsetV2) st.memTags)) ∧
      miriExitCallFrame st.mem tb2 st.nextFrameId = .ok tb3 ∧
      Runs spans root tags tb3 F ops := by
  let ⟨hF1, hF2, hF3, hF4⟩ := hF
  let ⟨tb0, h0, hr0⟩ := h.enter hF1
  have hsplit : (spanAt spans i).aid = aid := by rw [hspan]
  let ⟨tb1, h1, hr1⟩ := reborrow (req := req) (pt := .vec elem)
    (v := .ptr ⟨some aid, off, .isize⟩)
    (st := { st with nextFrameId := st.nextFrameId + 1, tbState := tb0 })
    (vtables := vtables) (sff := []) hr0 hi hF2
    ⟨⟨some aid, off, .isize⟩, by rw [hspan], by rw [hspan],
      .inl ⟨rfl, by rw [hspan]; exact rfl⟩⟩
    (by
      rw [hspan]
      exact ⟨a, hv.stored.find, hv.stored.live, fun _ _ => hv.stored.writable⟩)
    (by rw [hsplit]; exact hnew)
  let ⟨tb2, h2, hr2⟩ := hr1.access hj
  have hin : ([(i, new)] : List (Nat × Nat)).all
      (fun p => Nat.blt p.1 spans.length) = true := by
    dsimp only [List.all]
    rw [hi]
    rfl
  let ⟨tb3, h3, hr3⟩ := exit (m := st.mem) hr2 hF3 hin hall
  rw [hsplit] at h1
  rw [hwords] at h2
  dsimp only at h2
  rw [hnew] at h2
  refine ⟨tb1, tb2, tb3, begin_call h0 h1, ?_, h3, ?_⟩
  · unfold tbReadVector
    dsimp only [tbExtractPtrTag?, tbAccessMem]
    rw [h2]
    dsimp only
    rw [hv.stored.load]
    dsimp only
    have hprov : tbCheckMemProvOk st.mem aid off.toNat 24 (.vec elem)
        (VecModel.mk elem buf cap len).toVal = true := by
      unfold tbCheckMemProvOk
      rw [hv.stored.find]
      exact hv.plain
    rw [hprov, ite_false_of (fun h => nomatch h), hfirst]
    rw [show ownedValidInMem st.mem false (.vec elem)
      (VecModel.mk elem buf cap len).toVal = .ok () from hv.owned]
  · have hr3 : Runs spans root tags tb3 (miriEndCall
      ⟨(miriRegisterProtectorOpt ⟨⟨st.nextFrameId, []⟩ :: F, []⟩
        (some st.nextFrameId) i new).frames, []⟩ st.nextFrameId).frames ops :=
          hr3
    rw [hF4] at hr3
    exact hr3

/-- `Vec::len`, which reads the last word. -/
theorem len {i j parent new : Nat} {aid : AllocId} {a : Allocation}
    {off : UInt64} {elem : MirTy} {buf : PtrVal} {cap len : UInt64}
    {tmeta : TbTypeMeta} {d : LocalId} {vtables : List VTableDesc}
    (howner : isBufferOwnerTb (.vec elem) = true)
    (h : Runs spans root tags st.tbState F (methodOps .shared
      tmeta.implicitWrites st.nextFrameId i j parent new ops))
    (hi : Nat.blt i spans.length = true) (hF : Nests F st.nextFrameId i new)
    (hspan : spanAt spans i = ⟨aid, off.toNat, 24⟩)
    (hj : Nat.blt j spans.length = true)
    (hword : spanAt spans j = ⟨aid, off.toNat + 16, 8⟩)
    (hv : IsVec st.mem aid a off elem buf cap len)
    (hall : ∀ s, s ∈ spans → Live st.mem .shared s)
    (hnew : tagsFrom (root aid) tags new = st.nextTag) :
    ∃ tb, execCoreCallTb tmeta d { isFreeze := true } st .vecLen
        [(.ref .shared (.vec elem), .ptr ⟨some aid, off, .isize⟩)]
        [.ptrTag (some (tagsFrom (root aid) tags parent))] (.int .isize false)
        vtables = (.ok (usize len.toNat) st.mem, .none, { st with
          nextFrameId := st.nextFrameId + 1
          nextTag := st.nextTag + 1
          tbState := tb }) ∧
      Runs spans root tags tb F ops := by
  let ⟨tb1, tb2, tb3, h1, h2, h3, hr⟩ := method (first := vecLenOffsetV2)
    (vtables := vtables) h hi hF hspan hj hword rfl hv hall hnew
  refine ⟨tb3, ?_, hr⟩
  have hlen : usizeScalarVal len.toNat = usize len.toNat := by
    dsimp only [usizeScalarVal]
    rw [truncateBits_ofNat_of_lt (n := len.toNat) .isize len.toBitVec.isLt]
    rfl
  dsimp only [execCoreCallTb]
  rw [howner, Bool.or_true, ite_false_of (fun h => nomatch h), h1]
  dsimp only
  rw [ite_false_of (fun h => nomatch h), h2]
  dsimp only
  rw [hlen]
  exact end_call h3

/-- `Vec::as_mut_ptr`. The model reads the pointer and the length. -/
theorem as_mut_ptr {i j parent new : Nat} {aid : AllocId} {a : Allocation}
    {off : UInt64} {elem : MirTy} {buf : PtrVal} {cap len : UInt64}
    {tmeta : TbTypeMeta} {d : LocalId} {vtables : List VTableDesc}
    (h : Runs spans root tags st.tbState F
      (methodOps .mut tmeta.implicitWrites st.nextFrameId i j parent new ops))
    (hi : Nat.blt i spans.length = true) (hF : Nests F st.nextFrameId i new)
    (hspan : spanAt spans i = ⟨aid, off.toNat, 24⟩)
    (hj : Nat.blt j spans.length = true)
    (hwords : spanAt spans j = ⟨aid, off.toNat + 8, 16⟩)
    (hv : IsVec st.mem aid a off elem buf cap len)
    (hall : ∀ s, s ∈ spans → Live st.mem .shared s)
    (hnew : tagsFrom (root aid) tags new = st.nextTag) :
    ∃ tb, execCoreCallTb tmeta d { isFreeze := true } st (.vecAsPtr .mut elem)
        [(.ref .mut (.vec elem), .ptr ⟨some aid, off, .isize⟩)]
        [.ptrTag (some (tagsFrom (root aid) tags parent))] (.rawPtr .mut elem)
        vtables = (.ok (.ptr buf) st.mem, .ptrTag (tbLookupMemTag aid
          (off.toNat + vecPtrOffsetV2) st.memTags), { st with
            nextFrameId := st.nextFrameId + 1
            nextTag := st.nextTag + 1
            tbState := tb }) ∧
      Runs spans root tags tb F ops := by
  let ⟨tb1, tb2, tb3, h1, h2, h3, hr⟩ := method (first := vecPtrOffsetV2)
    (vtables := vtables) h hi hF hspan hj hwords rfl hv hall hnew
  refine ⟨tb3, ?_, hr⟩
  dsimp only [execCoreCallTb]
  rw [mirTy_beq_refl, mirTy_beq_refl, ite_false_of (fun h => nomatch h), h1]
  dsimp only
  rw [ite_false_of (fun h => nomatch h), h2]
  exact end_call h3

end

/-! ## Pointers and slices -/

section

variable {tmeta : TbTypeMeta} {d : LocalId} {recv : MiriTypeFacts}
  {st st' st'' : StateTb} {vtables : List VTableDesc} {tag tag' : TbTagVal}

/-- An operator on two operands that are integers, `bool`s or `char`s. -/
theorem binary {tys : List MirTy} {ls ls1 ls2 : List LocalSlot}
    {ts ts1 ts2 : List TbTagVal} {d : Option LocalId} {ty : MirTy} {op : BinOp}
    {lhs rhs : Operand} {l r v : Val} (hop : op ≠ .offset)
    (hl : evalPrimitiveOperandTb tys ls ts st lhs = .ok (l, ls1, ts1, st'))
    (hr : evalPrimitiveOperandTb tys ls1 ts1 st' rhs = .ok (r, ls2, ts2, st''))
    (hv : evalBinOp op l r = .ok v) :
    evalRvalueTb tmeta d tys ls ts st ty (.binaryOp op lhs rhs) vtables =
      .ok (v, .none, ls2, ts2, st'') := by
  cases op <;> first
    | exact absurd rfl hop
    | (dsimp only [evalRvalueTb]
       rw [hl]
       dsimp only
       rw [hr]
       dsimp only
       rw [hv])

/-- The value of an operand. -/
theorem use {tys : List MirTy} {ls ls' : List LocalSlot}
    {ts ts' : List TbTagVal} {ty : MirTy} {opnd : Operand} {v : Val}
    (h : evalOperandToSlotTb tys ls ts st opnd =
      .ok (ty, some v, tag, ls', ts', st'))
    (hvalid : refsValidInMemTb st'.mem ty v
      (lookupLocalFacts d tmeta.localFacts)
      (lookupPointeeSize d tmeta.pointeeSizes) vtables
      tmeta.structFieldFacts = .ok ()) :
    evalRvalueTb tmeta (some d) tys ls ts st ty (.use opnd) vtables =
      .ok (v, tag, ls', ts', st') := by
  dsimp only [evalRvalueTb]
  rw [h]
  dsimp only
  rw [mirTy_beq_refl]
  dsimp only [Bool.not]
  rw [ite_false_of (fun h => nomatch h), hvalid]
  rfl

/-- `p.add(n)` for a pointer to bytes. -/
theorem ptr_add {req : Mutability} {p p' : PtrVal} {n : Nat}
    (hn : n < Nat.pow 2 64) (h : ptrAddInMem st.mem 1 p n = .ok p') :
    execCoreCallTb tmeta d recv st (.ptrAdd req (.int .i8 false))
        [(.rawPtr req (.int .i8 false), .ptr p), (.int .isize false, usize n)]
        [tag, .none] (.rawPtr req (.int .i8 false)) vtables =
      (.ok (.ptr p') st.mem, tag, st) := by
  have hcall : execCoreCallOp st.mem (.ptrAdd req (.int .i8 false))
      [(.rawPtr req (.int .i8 false), .ptr p), (.int .isize false, usize n)]
      (.rawPtr req (.int .i8 false)) = .ok (.ptr p') := by
    dsimp only [usize, execCoreCallOp]
    rw [usize_bits hn]
    cases req <;>
      (change (match ptrAddInMem st.mem 1 p n with
        | .error k => (Except.error k : Except FaultKind Val)
        | .ok p' => .ok (Val.ptr p')) = _
       rw [h])
  have hwhole : execCoreCallOpWithVTablesOutcome vtables st.mem
      (.ptrAdd req (.int .i8 false))
      [(.rawPtr req (.int .i8 false), .ptr p), (.int .isize false, usize n)]
      (.rawPtr req (.int .i8 false)) = .ok (.ptr p') st.mem := by
    change (match execCoreCallOp st.mem (.ptrAdd req (.int .i8 false))
        [(.rawPtr req (.int .i8 false), .ptr p), (.int .isize false, usize n)]
        (.rawPtr req (.int .i8 false)) with
      | .ok v => (CoreCallOutcome.ok v st.mem : CoreCallOutcome)
      | .error k => .fault k) = _
    rw [hcall]
  change (match execCoreCallOpWithVTablesOutcome vtables st.mem
      (.ptrAdd req (.int .i8 false))
      [(.rawPtr req (.int .i8 false), .ptr p), (.int .isize false, usize n)]
      (.rawPtr req (.int .i8 false)) with
    | .fault k => (CoreCallOutcome.fault k, TbTagVal.none, st)
    | .panicked => (.panicked, .none, st)
    | .ok v m => (.ok v m, tag, { st with mem := m })) = _
  rw [hwhole]

/-- `slice::from_raw_parts` or `slice::from_raw_parts_mut`. -/
@[expose] def fromRawPartsOp (req : Mutability) (elem : MirTy) : CoreCallOp :=
  match req with
  | .shared => .sliceFromRawParts elem
  | .mut => .sliceFromRawPartsMut elem

theorem from_raw_parts {req : Mutability} {elem : MirTy} {p : PtrVal} {n : Nat}
    (hn : n < Nat.pow 2 64) (helem : isUnsizedTy elem = false)
    (hpt : isSupportedV2PointeeTy elem = true) (hwidth : p.width = .isize)
    (hvalid : refValidInMem st.mem req (.slice elem)
      (.slicePtr p (UInt64.ofNat n)) = .ok ())
    (hre : tbReborrowVal st none .default_ false (.ref req (.slice elem))
      (.slicePtr p (UInt64.ofNat n)) tag (lookupLocalFacts d tmeta.localFacts)
      none vtables = .ok (st', tag')) :
    execCoreCallTb tmeta d recv st (fromRawPartsOp req elem)
        [(.rawPtr req elem, .ptr p), (.int .isize false, usize n)]
        [tag, .none] (.ref req (.slice elem)) vtables =
      (.ok (.slicePtr p (UInt64.ofNat n)) st'.mem, tag', st') := by
  have hbits : (truncateBits .isize (BitVec.ofNat 128 n)).toNat = n := by
    rw [truncateBits_ofNat_of_lt .isize hn, usize_bits hn]
  have hwf : ScalarVal.wf ⟨.isize, false, BitVec.ofNat 128 n⟩ = true :=
    (checkValV2_isize_fields (usize_valid hn)).2.2
  have hw : IntWidth.beq p.width .isize = true := by rw [hwidth]; rfl
  have hcall : execCoreCallOp st.mem (fromRawPartsOp req elem)
      [(.rawPtr req elem, .ptr p), (.int .isize false, usize n)]
      (.ref req (.slice elem)) = .ok (.slicePtr p (UInt64.ofNat n)) := by
    cases req <;> dsimp only [fromRawPartsOp, usize, execCoreCallOp] <;>
      rw [mirTy_beq_refl, mirTy_beq_refl, helem, hpt, hw, hwf, hbits,
        hvalid] <;>
      rfl
  cases req with
  | shared =>
    dsimp only [fromRawPartsOp, usize] at hcall
    dsimp only [fromRawPartsOp, usize, execCoreCallTb]
    rw [mirTy_beq_refl, hcall]
    dsimp only [Bool.not]
    rw [ite_false_of (fun h => nomatch h), hre]
  | «mut» =>
    dsimp only [fromRawPartsOp, usize] at hcall
    dsimp only [fromRawPartsOp, usize, execCoreCallTb]
    rw [mirTy_beq_refl, hcall]
    dsimp only [Bool.not]
    rw [ite_false_of (fun h => nomatch h), hre]

private theorem reborrow_cons {prot : Option Nat} {mode : MiriRetagMode}
    {implicit : Bool} {v : Val} {vs : List Val} {ty : MirTy} {tys : List MirTy}
    {tags tags' : List TbTagVal} {facts : MiriTypeFacts}
    {sff : List ((Nat × Nat) × MiriTypeFacts)}
    (h : tbReborrowValCore vtables sff prot mode implicit v st ty tag facts
      none = .ok (st', tag'))
    (hs : tbReborrowValList vtables sff prot mode implicit vs st' tys tags
      facts = .ok (st'', tags')) :
    tbReborrowValList vtables sff prot mode implicit (v :: vs) st (ty :: tys)
      (tag :: tags) facts = .ok (st'', tag' :: tags') := by
  change (match tbReborrowValCore vtables sff prot mode implicit v st ty tag
      facts none with
    | .error k => (.error k : Except FaultKind (StateTb × List TbTagVal))
    | .ok (st1, tag) =>
      match tbReborrowValList vtables sff prot mode implicit vs st1 tys tags
        facts with
      | .error k => .error k
      | .ok (st2, tags) => .ok (st2, tag :: tags)) = _
  rw [h]
  dsimp only
  rw [hs]

/-- The reborrow of a pair is that of the first reference, and then that of the
second one. -/
theorem reborrow_pair {prot : Option Nat} {mode : MiriRetagMode}
    {implicit : Bool} {r1 r2 : Mutability} {p1 p2 : MirTy} {v1 v2 : Val}
    {t1 t1' t2 t2' : TbTagVal} {sff : List ((Nat × Nat) × MiriTypeFacts)}
    (h1 : tbReborrowVal st prot mode implicit (.ref r1 p1) v1 t1
      { isFreeze := true } none vtables sff = .ok (st', t1'))
    (h2 : tbReborrowVal st' prot mode implicit (.ref r2 p2) v2 t2
      { isFreeze := true } none vtables sff = .ok (st'', t2')) :
    tbReborrowVal st prot mode implicit (.tuple [.ref r1 p1, .ref r2 p2])
        (.tuple [v1, v2]) (.seq [t1, t2]) { isFreeze := true } none vtables
        sff = .ok (st'', .seq [t1', t2']) := by
  have h1 : tbReborrowValCore vtables sff prot mode implicit v1 st
      (.ref r1 p1) t1 { isFreeze := true } none = .ok (st', t1') := h1
  have h2 : tbReborrowValCore vtables sff prot mode implicit v2 st'
      (.ref r2 p2) t2 { isFreeze := true } none = .ok (st'', t2') := h2
  change (match tbReborrowValList vtables sff prot mode implicit [v1, v2] st
      [.ref r1 p1, .ref r2 p2] [t1, t2] { isFreeze := true } with
    | .error k => (Except.error k : Except FaultKind (StateTb × TbTagVal))
    | .ok (st1, tvs) => .ok (st1, TbTagVal.seq tvs)) = _
  rw [reborrow_cons h1 (reborrow_cons h2 rfl)]

private theorem ref_valid_core {m : MemoryState} {r : Mutability} {pt : MirTy}
    {v : Val} {facts : MiriTypeFacts}
    {sff : List ((Nat × Nat) × MiriTypeFacts)} :
    refsValidInMemTbCore vtables sff m v (.ref r pt) facts =
      refValidInMemTb m r pt v facts none vtables := by
  cases v <;> rfl

/-- A tuple of two valid references is valid. -/
theorem pair_valid {m : MemoryState} {r1 r2 : Mutability} {p1 p2 : MirTy}
    {v1 v2 : Val} {sff : List ((Nat × Nat) × MiriTypeFacts)}
    (h1 : refValidInMemTb m r1 p1 v1 { isFreeze := true } none vtables = .ok ())
    (h2 : refValidInMemTb m r2 p2 v2 { isFreeze := true } none vtables =
      .ok ()) :
    refsValidInMemTb m (.tuple [.ref r1 p1, .ref r2 p2]) (.tuple [v1, v2])
      { isFreeze := true } none vtables sff = .ok () := by
  unfold refsValidInMemTb
  refine (ite_bool_false rfl).trans ?_
  rw [show tyHasRefV2 (.tuple [.ref r1 p1, .ref r2 p2]) = true from rfl]
  dsimp only [Bool.not, Bool.and]
  rw [ite_false_of (fun h => nomatch h),
    show tbFactsIsDefault { isFreeze := true } = true from rfl]
  dsimp only [Option.isSome, Bool.not, Bool.or]
  rw [ite_false_of (fun h => nomatch h)]
  dsimp only [refsValidInMemTbCore, refsValidInMemTbList]
  rw [ref_valid_core, h1]
  dsimp only
  rw [ref_valid_core, h2]

/-- A tuple of two references, which are reborrowed. -/
theorem pair_of_refs {tys : List MirTy} {ls ls' : List LocalSlot}
    {ts ts' : List TbTagVal} {r1 r2 : Mutability} {p1 p2 : MirTy} {v1 v2 : Val}
    {a b : Operand} {t1 t2 : TbTagVal}
    (hargs : evalArgOperandsTb tys ls ts st [a, b] =
      .ok ([(.ref r1 p1, v1), (.ref r2 p2, v2)], [t1, t2], ls', ts', st'))
    (htys : checkValV2List [v1, v2] [.ref r1 p1, .ref r2 p2] = true)
    (h1 : refValidInMemTb st'.mem r1 p1 v1 { isFreeze := true } none vtables =
      .ok ())
    (h2 : refValidInMemTb st'.mem r2 p2 v2 { isFreeze := true } none vtables =
      .ok ())
    (hfacts : lookupLocalFacts d tmeta.localFacts = { isFreeze := true })
    (hsize : lookupPointeeSize d tmeta.pointeeSizes = none)
    (hre : tbReborrowVal st' none .default_ false
      (.tuple [.ref r1 p1, .ref r2 p2]) (.tuple [v1, v2]) (.seq [t1, t2])
      { isFreeze := true } none vtables tmeta.structFieldFacts =
        .ok (st'', tag)) :
    evalRvalueTb tmeta (some d) tys ls ts st
        (.tuple [.ref r1 p1, .ref r2 p2]) (.aggregateTuple [a, b]) vtables =
      .ok (.tuple [v1, v2], tag, ls', ts', st'') := by
  have htys : ¬ ((!checkValV2List [v1, v2] [.ref r1 p1, .ref r2 p2]) =
      true) := by
    rw [htys]
    exact fun h => nomatch h
  dsimp only [evalRvalueTb]
  rw [hargs, hfacts, hsize]
  refine (ite_prop_false htys).trans ?_
  unfold tbValidateAndRetagAggregate
  dsimp only [argValues]
  rw [show tyHasRefV2 (.tuple [.ref r1 p1, .ref r2 p2]) = true from rfl]
  dsimp only [Bool.not, Bool.and]
  rw [ite_false_of (fun h => nomatch h), pair_valid h1 h2]
  dsimp only
  rw [hre]

end

end Anneal.MiriTreeBorrows.Vectors

end
