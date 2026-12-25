-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Bytes
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Buffer
public import Anneal.AutoV2.Owned

public section

/-!
# Flat view of a pointee (`Anneal.AutoV2.Leaves`)

A pointee type has a flat list of leaves, each at a byte displacement: its
integers, integer arrays, and `Vec`s of integers, also those inside structs. A
field of any other type is a single leaf. A byte window decodes at the type
exactly when every leaf is well formed (`decode_leaves` and `leaves_decode`),
and the ownership walk of `recOwnedWalkV2` visits the leaves in order.

The flat view makes the rest simple: borrowing a field selects a sublist, and
overwriting an integer leaf cannot disturb the leaves elsewhere.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- A leaf of a pointee. -/
inductive Leaf where
  /-- `size` initialized bytes aligned to `2 ^ al`: one integer or an array. -/
  | ints (size al : Nat)
  /-- The handle of a `Vec` of integers. -/
  | vec (w : IntWidth) (s : Bool)
  /-- A valid value of any other type `ty`, with `size` bytes aligned to
  `2 ^ al`. The checker rejects code that would change it. -/
  | other (ty : MirTy) (size al : Nat)

/-- Bytes that a leaf occupies. -/
@[expose] def Leaf.size : Leaf → Nat
  | .ints n _ => n
  | .vec _ _ => 24
  | .other _ n _ => n

/-- Alignment that a leaf needs. -/
@[expose] def Leaf.al : Leaf → Nat
  | .ints _ a => a
  | .vec _ _ => 3
  | .other _ _ a => a

/-- How deep structs, tuples, and options may be nested in a type that the
checker supports. Its functions on types take this limit as fuel, because the
kernel evaluates recursion on `Nat` much faster than recursion on `MirTy`. -/
@[expose] def tyDepth : Nat := 32

/-- Leaves of struct fields `tys` at offsets `offs` inside a struct of `sz`
bytes placed at displacement `d`, where `leaves` finds the leaves of one
field. -/
@[expose] noncomputable def fieldLeaves
    (leaves : Nat → MirTy → Option (List (Nat × Leaf))) :
    Nat → Nat → List Nat → List MirTy → Option (List (Nat × Leaf))
  | _, _, [], [] => some []
  | d, sz, off :: offs, ty :: tys =>
    match layoutOfTyV2 ty with
    | none => none
    | some fl =>
      if Nat.ble (off + fl.size) sz then
        match leaves (d + off) ty with
        | none => none
        | some xs =>
          match fieldLeaves leaves d sz offs tys with
          | none => none
          | some ys => some (xs ++ ys)
      else none
  | _, _, [], _ :: _ | _, _, _ :: _, [] => none

/-- The leaf of a type that the checker does not take apart. -/
@[expose] noncomputable def otherLeaf (d : Nat) (ty : MirTy) :
    Option (List (Nat × Leaf)) :=
  match layoutOfTyV2 ty with
  | some lay => some [(d, .other ty lay.size lay.alignLog2)]
  | none => none

/-- Leaves of `ty` placed at displacement `d`, or `none` when structs are nested
deeper than `n`. A `String` is one leaf, because its bytes must be UTF-8. -/
@[expose] noncomputable def leavesAt :
    Nat → Nat → MirTy → Option (List (Nat × Leaf))
  | 0, _, _ => none
  | n + 1, d, ty =>
    match ty with
    | .int w _ => some [(d, .ints (intLayout w).size (intLayout w).alignLog2)]
    | .array (.int w _) k =>
      some [(d, .ints (k * (intLayout w).size) (intLayout w).alignLog2)]
    | .vec (.int w s) => some [(d, .vec w s)]
    | .struct_ l fs =>
      if isString l then otherLeaf d (.struct_ l fs)
      else
        match layoutOfTyV2 (.struct_ l fs) with
        | none => none
        | some lay => fieldLeaves (leavesAt n) d lay.size l.fieldOffsets fs
    | ty => otherLeaf d ty

/-- `leavesAt` for the depth that the checker supports. -/
@[expose] noncomputable def leavesOf (d : Nat) (ty : MirTy) :
    Option (List (Nat × Leaf)) :=
  leavesAt tyDepth d ty

/-- The leaf at displacement `p.1` of `bs` is well formed. -/
@[expose] def LeafBytes (bs : List AllocByte) (p : Nat × Leaf) : Prop :=
  match p with
  | (d, .ints n _) => d + n ≤ bs.length ∧ ∀ i, i < n → InitAt bs (d + i)
  | (d, .vec _ _) => d + 24 ≤ bs.length ∧
    ∃ bp cap len, decodeVecHandleV2 .little ((bs.drop d).take 24) =
      some (.vec bp cap len)
  | (d, .other ty n _) => d + n ≤ bs.length ∧
    ∃ v, decodeValV2 profileV2TargetEndian ty ((bs.drop d).take n) =
      .ok (some v)

/-- The ownership walk over the leaves of `bs`, as `recOwnedWalkV2` performs
it. -/
@[expose] noncomputable def bufWalk (m : MemoryState) (mu : Bool)
    (bs : List AllocByte) :
    List AllocId → List (Nat × Leaf) → Except FaultKind (List AllocId)
  | vis, [] => .ok vis
  | vis, (_, .ints _ _) :: ls => bufWalk m mu bs vis ls
  | vis, (d, .vec w s) :: ls =>
    match decodeVecHandleV2 .little ((bs.drop d).take 24) with
    | some (.vec bp cap len) =>
      match recEnterBufV2 m mu (fun _ _ _ => .error .unsupported) vis
          (.int w s) bp cap len with
      | .ok vis' => bufWalk m mu bs vis' ls
      | .error k => .error k
    | _ => .error .undefined
  | vis, (d, .other ty n _) :: ls =>
    match decodeValV2 profileV2TargetEndian ty ((bs.drop d).take n) with
    | .ok (some v) =>
      match ownWalk m mu ty v vis with
      | .ok vis' => bufWalk m mu bs vis' ls
      | .error k => .error k
    | _ => .error .undefined

theorem bufWalk_vec (m : MemoryState) (mu : Bool) (bs : List AllocByte)
    (vis : List AllocId) (d : Nat) (w : IntWidth) (s : Bool)
    (ls : List (Nat × Leaf)) :
    bufWalk m mu bs vis ((d, .vec w s) :: ls) =
      match decodeVecHandleV2 .little ((bs.drop d).take 24) with
      | some (.vec bp cap len) =>
        match recEnterBufV2 m mu (fun _ _ _ => .error .unsupported) vis
            (.int w s) bp cap len with
        | .ok vis' => bufWalk m mu bs vis' ls
        | .error k => .error k
      | _ => .error .undefined := rfl

theorem bufWalk_other (m : MemoryState) (mu : Bool) (bs : List AllocByte)
    (vis : List AllocId) (d : Nat) (ty : MirTy) (n al : Nat)
    (ls : List (Nat × Leaf)) :
    bufWalk m mu bs vis ((d, .other ty n al) :: ls) =
      match decodeValV2 profileV2TargetEndian ty ((bs.drop d).take n) with
      | .ok (some v) =>
        match ownWalk m mu ty v vis with
        | .ok vis' => bufWalk m mu bs vis' ls
        | .error k => .error k
      | _ => .error .undefined := rfl

theorem bufWalk_append (m : MemoryState) (mu : Bool) (bs : List AllocByte) :
    ∀ (xs ys : List (Nat × Leaf)) (vis : List AllocId),
      bufWalk m mu bs vis (xs ++ ys) =
        match bufWalk m mu bs vis xs with
        | .ok vis' => bufWalk m mu bs vis' ys
        | .error k => .error k
  | [], _, _ => rfl
  | (_, .ints _ _) :: xs, ys, vis => bufWalk_append m mu bs xs ys vis
  | (d, .vec w s) :: xs, ys, vis => by
    change bufWalk m mu bs vis ((d, .vec w s) :: (xs ++ ys)) = _
    rw [bufWalk_vec, bufWalk_vec]
    induction decodeVecHandleV2 .little ((bs.drop d).take 24) with
    | none => rfl
    | some v =>
      cases v with
      | vec bp cap len =>
        dsimp only
        induction recEnterBufV2 m mu (fun _ _ _ => .error .unsupported) vis
          (.int w s) bp cap len with
        | error k => rfl
        | ok vis' => exact bufWalk_append m mu bs xs ys vis'
      | _ => rfl
  | (d, .other ty n al) :: xs, ys, vis => by
    change bufWalk m mu bs vis ((d, .other ty n al) :: (xs ++ ys)) = _
    rw [bufWalk_other, bufWalk_other]
    induction decodeValV2 profileV2TargetEndian ty ((bs.drop d).take n) with
    | error k => rfl
    | ok o =>
      induction o with
      | none => rfl
      | some v =>
        dsimp only
        induction ownWalk m mu ty v vis with
        | error k => rfl
        | ok vis' => exact bufWalk_append m mu bs xs ys vis'

/-! ## Windows of windows -/

theorem drop_drop {α : Type} :
    ∀ (xs : List α) (a b : Nat), (xs.drop a).drop b = xs.drop (a + b)
  | _, 0, b => by rw [Nat.zero_add]; rfl
  | [], a + 1, b => by
    rw [Nat.succ_add]
    induction b <;> rfl
  | _ :: xs, a + 1, b => by
    rw [Nat.succ_add]
    exact drop_drop xs a b

theorem drop_take {α : Type} :
    ∀ (xs : List α) (n k : Nat), (xs.take n).drop k = (xs.drop k).take (n - k)
  | _, n, 0 => rfl
  | [], 0, k + 1 => by rw [Nat.zero_sub]; rfl
  | [], n + 1, k + 1 => by
    induction (n + 1 - (k + 1)) <;> rfl
  | _ :: _, 0, k + 1 => by rw [Nat.zero_sub]; rfl
  | _ :: xs, n + 1, k + 1 => by
    rw [Nat.succ_sub_succ]
    exact drop_take xs n k

theorem take_take {α : Type} :
    ∀ (xs : List α) (a b : Nat), a ≤ b → (xs.take b).take a = xs.take a
  | _, 0, _, _ => rfl
  | [], _ + 1, 0, _ => rfl
  | [], _ + 1, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x :: xs, a + 1, b + 1, h =>
    congrArg (x :: ·) (take_take xs a b (Nat.le_of_succ_le_succ h))

/-- A window inside a window. -/
theorem window_window {α : Type} (xs : List α) {d sz off n : Nat}
    (h : off + n ≤ sz) :
    (((xs.drop d).take sz).drop off).take n = (xs.drop (d + off)).take n := by
  rw [drop_take, drop_drop, take_take _ _ _ (le_sub_of_add_le h)]

/-! ## Integer chunks -/

theorem isSliceAllInit_of_initBytes? :
    ∀ {bs : List AllocByte} {raw : List UInt8},
      initBytes? bs = some raw → isSliceAllInit bs = true
  | [], _, _ => rfl
  | .uninit :: _, _, h => by injection h
  | .init b p :: bs, raw, h => by
    unfold initBytes? at h
    induction hr : initBytes? bs with
    | none => rw [hr] at h; injection h
    | some r => exact isSliceAllInit_of_initBytes? (bs := bs) hr

/-- An integer decodes only from initialized bytes of its size. -/
theorem decode_int_init {w : IntWidth} {s : Bool} {bs : List AllocByte}
    {v : Val}
    (h : decodeValV2 profileV2TargetEndian (.int w s) bs = .ok (some v)) :
    bs.length = (intLayout w).size ∧ isSliceAllInit bs = true := by
  change decodeVal .little (.int w s) bs = .ok (some v) at h
  unfold decodeVal layoutOfTy at h
  dsimp only at h
  induction hLen : Nat.beq bs.length (intLayout w).size with
  | false => rw [hLen] at h; injection h
  | true =>
    refine ⟨nat_eq_of_beq hLen, ?_⟩
    rw [hLen] at h
    have hz : Nat.beq (intLayout w).size 0 = false := by induction w <;> rfl
    rw [hz] at h
    induction hr : initBytes? bs with
    | none => rw [hr] at h; injection h with h; injection h
    | some raw => exact isSliceAllInit_of_initBytes? hr

theorem take_append_drop {α : Type} :
    ∀ (n : Nat) (xs : List α), xs.take n ++ xs.drop n = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (x :: ·) (take_append_drop n xs)

theorem isSliceAllInit_append :
    ∀ {xs ys : List AllocByte}, isSliceAllInit xs = true →
      isSliceAllInit ys = true → isSliceAllInit (xs ++ ys) = true
  | [], _, _, h => h
  | .uninit :: _, _, h, _ => by injection h
  | .init _ _ :: xs, _, h1, h2 => isSliceAllInit_append (xs := xs) h1 h2

/-- Integer chunks decode only from initialized bytes. -/
theorem decode_chunks_init (w : IntWidth) (s : Bool) :
    ∀ (n : Nat) (bs : List AllocByte) (vs : List Val),
      decodeFixedChunks (intLayout w).size
          (decodeValV2 profileV2TargetEndian (.int w s)) n bs =
        .ok (some vs) →
      isSliceAllInit bs = true
  | 0, bs, vs, h => by
    unfold decodeFixedChunks at h
    cases bs with
    | nil => rfl
    | cons b bs => injection h
  | n + 1, bs, vs, h => by
    unfold decodeFixedChunks at h
    induction h1 : decodeValV2 profileV2TargetEndian (.int w s)
        (bs.take (intLayout w).size) with
    | error k => rw [h1] at h; injection h
    | ok o =>
      rw [h1] at h
      induction h2 : decodeFixedChunks (intLayout w).size
          (decodeValV2 profileV2TargetEndian (.int w s)) n
          (bs.drop (intLayout w).size) with
      | error k => rw [h2] at h; induction o <;> injection h
      | ok o2 =>
        rw [h2] at h
        induction o with
        | none => injection h with h; injection h
        | some v =>
          induction o2 with
          | none => injection h with h; injection h
          | some vs' =>
            have ih := decode_chunks_init w s n _ _ h2
            rw [← take_append_drop (intLayout w).size bs]
            exact isSliceAllInit_append (decode_int_init h1).2 ih

theorem isSliceAllInit_take :
    ∀ (n : Nat) {bs : List AllocByte}, isSliceAllInit bs = true →
      isSliceAllInit (bs.take n) = true
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, .uninit :: _, h => by injection h
  | n + 1, .init _ _ :: bs, h => isSliceAllInit_take n (bs := bs) h

theorem isSliceAllInit_drop :
    ∀ (n : Nat) {bs : List AllocByte}, isSliceAllInit bs = true →
      isSliceAllInit (bs.drop n) = true
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | _ + 1, .uninit :: _, h => by injection h
  | n + 1, .init _ _ :: bs, h => isSliceAllInit_drop n (bs := bs) h

/-- Initialized bytes decode to `n` integers. -/
theorem init_chunks_decode (w : IntWidth) (s : Bool) :
    ∀ (n : Nat) (bs : List AllocByte), isSliceAllInit bs = true →
      bs.length = n * (intLayout w).size →
      ∃ vs, decodeFixedChunks (intLayout w).size
          (decodeValV2 profileV2TargetEndian (.int w s)) n bs =
        .ok (some vs) ∧ vs.length = n ∧
        checkValUniformV2 (fun v => checkValV2 v (.int w s)) vs = true
  | 0, bs, _, hLen => by
    rw [Nat.zero_mul] at hLen
    cases bs with
    | nil => exact ⟨[], rfl, rfl, rfl⟩
    | cons b bs => injection hLen
  | n + 1, bs, h, hLen => by
    rw [Nat.succ_mul] at hLen
    have hTake : (bs.take (intLayout w).size).length = (intLayout w).size :=
      length_take_of_le _ _ (hLen ▸ Nat.le_add_left _ _)
    have hDrop : (bs.drop (intLayout w).size).length =
        n * (intLayout w).size := by
      rw [length_drop, hLen, Nat.add_sub_cancel]
    exact match decode_int_ok w s hTake (isSliceAllInit_take _ h) with
    | ⟨sv, hv, hc⟩ => by
      exact match init_chunks_decode w s n _ (isSliceAllInit_drop _ h)
            hDrop with
      | ⟨vs, hvs, hl, hu⟩ => by
        refine ⟨.scalar sv :: vs, ?_, congrArg Nat.succ hl, ?_⟩
        · unfold decodeFixedChunks
          rw [hv, hvs]
        · change (checkValV2 (.scalar sv) (.int w s) &&
            checkValUniformV2 _ vs) = true
          rw [hc, hu]
          rfl

/-! ## `Vec` handles -/

/-- What a decoded `Vec` handle guarantees. -/
theorem decodeVecHandle_inv {bs : List AllocByte} {v : Val}
    (h : decodeVecHandleV2 .little bs = some v) :
    ∃ bp cap len, v = .vec bp cap len ∧ bp.width = .isize ∧
      Nat.blt cap.toNat isizeMaxBytes = true := by
  unfold decodeVecHandleV2 at h
  dsimp only at h
  induction h1 : initBytes? (vecWordV2 bs vecPtrOffsetV2) with
  | none => rw [h1] at h; injection h
  | some pRaw =>
    rw [h1] at h
    induction h2 : readPtrProv? (vecWordV2 bs vecPtrOffsetV2) with
    | none => rw [h2] at h; injection h
    | some prov =>
      rw [h2] at h
      induction h3 : initBytes? (vecWordV2 bs vecCapOffsetV2) with
      | none => rw [h3] at h; injection h
      | some cRaw =>
        rw [h3] at h
        induction h4 : initBytes? (vecWordV2 bs vecLenOffsetV2) with
        | none => rw [h4] at h; injection h
        | some lRaw =>
          rw [h4] at h
          dsimp only at h
          induction h5 : Nat.blt (decodeUInt .little cRaw) isizeMaxBytes with
          | false => rw [h5] at h; injection h
          | true =>
            rw [h5] at h
            injection h with h
            refine ⟨_, _, _, h.symm, rfl, ?_⟩
            have hlt : decodeUInt .little cRaw < Nat.pow 2 64 :=
              Nat.lt_trans ((nat_blt_iff _ _).mp h5) (by decide)
            rw [toNat_uint64_ofNat_lt hlt]
            exact h5

theorem walk_int (m : MemoryState) (mu : Bool)
    (hr : List AllocId → MirTy → Val → Except FaultKind (List AllocId))
    (vis : List AllocId) (w : IntWidth) (s : Bool) (v : Val) :
    recOwnedWalkV2 m mu hr none vis (.int w s) v = .ok vis := by
  cases v <;> rfl

theorem walk_ints (m : MemoryState) (mu : Bool)
    (hr : List AllocId → MirTy → Val → Except FaultKind (List AllocId))
    (w : IntWidth) (s : Bool) :
    ∀ (vs : List Val) (vis : List AllocId),
      recAllValsV2 (fun vis' v => recOwnedWalkV2 m mu hr none vis'
        (.int w s) v) vis vs = .ok vis
  | [], _ => rfl
  | v :: vs, vis => by
    unfold recAllValsV2
    rw [walk_int m mu hr vis w s v]
    exact walk_ints m mu hr w s vs vis

/-- Entering a buffer of integers never recurses into its elements. -/
theorem recEnterBuf_int (m : MemoryState) (mu : Bool)
    (hr hr' : List AllocId → MirTy → Val → Except FaultKind (List AllocId))
    (vis : List AllocId) (w : IntWidth) (s : Bool) (p : PtrVal)
    (cap len : UInt64) :
    recEnterBufV2 m mu hr vis (.int w s) p cap len =
      recEnterBufV2 m mu hr' vis (.int w s) p cap len := rfl

/-! ## Decoding and leaves -/

theorem mem_append_cases {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], _, h => .inr h
  | y :: xs, ys, h => by
    cases h with
    | head => exact .inl (.head _)
    | tail _ h =>
      induction mem_append_cases (xs := xs) h with
      | inl h => exact .inl (.tail _ h)
      | inr h => exact .inr h

theorem mem_append_left {α : Type} {x : α} :
    ∀ {xs : List α} (ys : List α), x ∈ xs → x ∈ xs ++ ys
  | _ :: _, _, .head _ => .head _
  | _ :: _, ys, .tail _ h => .tail _ (mem_append_left ys h)

theorem mem_append_right {α : Type} {x : α} :
    ∀ (xs : List α) {ys : List α}, x ∈ ys → x ∈ xs ++ ys
  | [], _, h => h
  | _ :: xs, _, h => .tail _ (mem_append_right xs h)

theorem leafBytes_ints_of_window {bs : List AllocByte} {d n al : Nat}
    (hIn : d + n ≤ bs.length)
    (h : isSliceAllInit ((bs.drop d).take n) = true) :
    LeafBytes bs (d, .ints n al) :=
  ⟨hIn, (isSliceAllInit_window_iff bs hIn).mp h⟩

section
variable (m : MemoryState) (mu : Bool) (bs : List AllocByte)

/-- `decode_leavesAt` for struct fields. -/
theorem decode_fieldLeaves
    {leaves : Nat → MirTy → Option (List (Nat × Leaf))}
    (hL : ∀ (ty : MirTy) (d : Nat) (ls : List (Nat × Leaf)) (lay : LayoutData)
      (v : Val), leaves d ty = some ls → layoutOfTyV2 ty = some lay →
      d + lay.size ≤ bs.length →
      decodeValV2 profileV2TargetEndian ty ((bs.drop d).take lay.size) =
        .ok (some v) →
      (∀ p, p ∈ ls → LeafBytes bs p) ∧
        ∀ vis, ownWalk m mu ty v vis = bufWalk m mu bs vis ls) :
    ∀ (tys : List MirTy) (d sz : Nat)
    (offs : List Nat) (ls : List (Nat × Leaf)) (vs : List Val),
    fieldLeaves leaves d sz offs tys = some ls → d + sz ≤ bs.length →
    decodeStructFieldsV2 profileV2TargetEndian ((bs.drop d).take sz) offs
      tys = .ok (some vs) →
    (∀ p, p ∈ ls → LeafBytes bs p) ∧
      ∀ vis, recOwnedWalkListV2 m mu (elemWalk m mu) none vis tys vs =
        bufWalk m mu bs vis ls
  | [], d, sz, offs, ls, vs, hls, _, hdec => by
    cases offs with
    | cons o offs => injection hls
    | nil =>
      injection hls with hls
      injection hdec with hdec
      injection hdec with hdec
      subst hls
      subst hdec
      exact ⟨fun p hp => (by cases hp), fun vis => rfl⟩
  | ty :: tys, d, sz, offs, ls, vs, hls, hIn, hdec => by
    cases offs with
    | nil => injection hls
    | cons off offs =>
      unfold fieldLeaves at hls
      rw [decode_fields_eq] at hdec
      induction hlay : layoutOfTyV2 ty with
      | none => rw [hlay] at hls; injection hls
      | some fl =>
        rw [hlay] at hls hdec
        dsimp only at hls hdec
        induction hfit : Nat.ble (off + fl.size) sz with
        | false => rw [hfit] at hls; injection hls
        | true =>
          rw [hfit] at hls
          have hle : off + fl.size ≤ sz := (nat_ble_iff _ _).mp hfit
          induction h1 : leaves (d + off) ty with
          | none => rw [h1] at hls; injection hls
          | some xs =>
            rw [h1] at hls
            induction h2 : fieldLeaves leaves d sz offs tys with
            | none => rw [h2] at hls; injection hls
            | some ys =>
              rw [h2] at hls
              injection hls with hls
              subst hls
              rw [window_window bs hle] at hdec
              induction h3 : decodeValV2 profileV2TargetEndian ty
                  ((bs.drop (d + off)).take fl.size) with
              | error k => rw [h3] at hdec; injection hdec
              | ok o =>
                rw [h3] at hdec
                induction h4 : decodeStructFieldsV2 profileV2TargetEndian
                    ((bs.drop d).take sz) offs tys with
                | error k => rw [h4] at hdec; induction o <;> injection hdec
                | ok o2 =>
                  rw [h4] at hdec
                  induction o with
                  | none => injection hdec with hdec; injection hdec
                  | some v =>
                    induction o2 with
                    | none => injection hdec with hdec; injection hdec
                    | some vs' =>
                      injection hdec with hdec
                      injection hdec with hdec
                      subst hdec
                      have hIn' : d + off + fl.size ≤ bs.length := by
                        rw [Nat.add_assoc]
                        exact Nat.le_trans (Nat.add_le_add_left hle d) hIn
                      have ih1 := hL ty (d + off) xs fl v h1 hlay
                        hIn' h3
                      have ih2 := decode_fieldLeaves hL tys d sz offs ys vs'
                        h2 hIn h4
                      refine ⟨fun p hp => ?_, fun vis => ?_⟩
                      · induction mem_append_cases hp with
                        | inl h => exact ih1.1 p h
                        | inr h => exact ih2.1 p h
                      · change (match ownWalk m mu ty v vis with
                          | .error k => Except.error k
                          | .ok vis' => recOwnedWalkListV2 m mu (elemWalk m mu)
                            none vis' tys vs') = _
                        rw [ih1.2 vis, bufWalk_append]
                        induction bufWalk m mu bs vis xs with
                        | error k => rfl
                        | ok vis' => exact ih2.2 vis'

/-- `decode_leavesAt` for a type that the checker does not take apart. -/
theorem decode_other {ty : MirTy} {d : Nat} {ls : List (Nat × Leaf)}
    {lay : LayoutData} {v : Val} (hls : otherLeaf d ty = some ls)
    (hlay : layoutOfTyV2 ty = some lay) (hIn : d + lay.size ≤ bs.length)
    (hdec : decodeValV2 profileV2TargetEndian ty ((bs.drop d).take lay.size) =
      .ok (some v)) :
    (∀ p, p ∈ ls → LeafBytes bs p) ∧
      ∀ vis, ownWalk m mu ty v vis = bufWalk m mu bs vis ls := by
  unfold otherLeaf at hls
  rw [hlay] at hls
  injection hls with hls
  subst hls
  refine ⟨fun p hp => ?_, fun vis => ?_⟩
  · cases hp with
    | head => exact ⟨hIn, v, hdec⟩
    | tail _ h => cases h
  · rw [bufWalk_other, hdec]
    dsimp only
    induction ownWalk m mu ty v vis <;> rfl

/-- A window that decodes at a pointee type has well-formed leaves, and the
ownership walk visits them. -/
theorem decode_leavesAt : ∀ (n : Nat) (ty : MirTy) (d : Nat)
    (ls : List (Nat × Leaf)) (lay : LayoutData) (v : Val),
    leavesAt n d ty = some ls → layoutOfTyV2 ty = some lay →
    d + lay.size ≤ bs.length →
    decodeValV2 profileV2TargetEndian ty ((bs.drop d).take lay.size) =
      .ok (some v) →
    (∀ p, p ∈ ls → LeafBytes bs p) ∧
      ∀ vis, ownWalk m mu ty v vis = bufWalk m mu bs vis ls := by
  intro n
  induction n with
  | zero =>
    intro ty d ls lay v hls _ _ _
    injection hls
  | succ n ih =>
    intro ty d ls lay v hls hlay hIn hdec
    cases ty with
    | int w s =>
      injection hls with hls
      injection hlay with hlay
      subst hls
      subst hlay
      refine ⟨fun p hp => ?_, fun vis => walk_int m mu _ vis w s v⟩
      cases hp with
      | head => exact leafBytes_ints_of_window hIn (decode_int_init hdec).2
      | tail _ h => cases h
    | array elem k =>
      cases elem with
      | int w s =>
        injection hls with hls
        injection hlay with hlay
        subst hls
        subst hlay
        rw [decode_array_eq, length_window bs hIn, nat_beq_refl] at hdec
        induction hc : decodeFixedChunks (intLayout w).size
              (decodeValV2 profileV2TargetEndian (.int w s)) k
              ((bs.drop d).take (k * (intLayout w).size)) with
        | error k => rw [hc] at hdec; injection hdec
        | ok o =>
          rw [hc] at hdec
          induction o with
          | none => injection hdec with hdec; injection hdec
          | some vs =>
            injection hdec with hdec
            injection hdec with hdec
            subst hdec
            have hInit := decode_chunks_init w s k _ vs hc
            refine ⟨fun p hp => ?_, fun vis => ?_⟩
            · cases hp with
              | head => exact leafBytes_ints_of_window hIn hInit
              | tail _ h => cases h
            · exact match init_chunks_decode w s k _ hInit
                    (length_window bs hIn) with
              | ⟨vs', hvs', hl, _⟩ => by
                rw [hc] at hvs'
                injection hvs' with hvs'
                injection hvs' with hvs'
                subst hvs'
                change (if !Nat.beq vs.length k then Except.error _
                  else recAllValsV2 (fun vis' v => ownWalk m mu (.int w s) v
                    vis') vis vs) = _
                rw [hl, nat_beq_refl]
                exact walk_ints m mu _ w s vs vis
      | _ => exact decode_other m mu bs hls hlay hIn hdec
    | vec elem =>
      cases elem with
      | int w s =>
        injection hls with hls
        injection hlay with hlay
        subst hls
        subst hlay
        rw [decode_vec_eq, length_window bs hIn] at hdec
        injection hdec with hdec
        exact match decodeVecHandle_inv hdec with
        | ⟨bp, cap, len, hv, hw, hcap⟩ => by
          subst hv
          refine ⟨fun p hp => ?_, fun vis => ?_⟩
          · cases hp with
            | head => exact ⟨hIn, bp, cap, len, hdec⟩
            | tail _ h => cases h
          · rw [bufWalk_vec, hdec]
            change (if !Nat.blt cap.toNat isizeMaxBytes then Except.error _
              else recEnterBufV2 m mu (elemWalk m mu) vis (.int w s) bp cap
                len) = _
            rw [hcap]
            change recEnterBufV2 m mu (elemWalk m mu) vis (.int w s) bp cap
              len = _
            rw [recEnterBuf_int m mu _ (fun _ _ _ => .error .unsupported)]
            dsimp only
            induction recEnterBufV2 m mu (fun _ _ _ => .error .unsupported) vis
              (.int w s) bp cap len <;> rfl
      | _ => exact decode_other m mu bs hls hlay hIn hdec
    | struct_ l fs =>
      unfold leavesAt at hls
      dsimp only at hls
      induction hS : isString l with
      | true =>
        rw [hS] at hls
        exact decode_other m mu bs hls hlay hIn hdec
      | false =>
      rw [hS, hlay] at hls
      rw [decode_struct_eq, hlay] at hdec
      dsimp only at hdec hls
      rw [length_window bs hIn, nat_beq_refl] at hdec
      induction hf : decodeStructFieldsV2 profileV2TargetEndian
          ((bs.drop d).take lay.size) l.fieldOffsets fs with
      | error k => rw [hf] at hdec; injection hdec
      | ok o =>
        rw [hf] at hdec
        induction o with
        | none => injection hdec with hdec; injection hdec
        | some vs =>
          injection hdec with hdec
          injection hdec with hdec
          subst hdec
          have ih := decode_fieldLeaves m mu bs ih fs d lay.size
            l.fieldOffsets ls vs hls hIn hf
          refine ⟨ih.1, fun vis => ?_⟩
          change (if !stringFieldsValidV2 m l fs vs then Except.error _
            else recOwnedWalkListV2 m mu (elemWalk m mu) none vis fs vs) = _
          rw [stringFields_other hS]
          exact ih.2 vis
    | _ => exact decode_other m mu bs hls hlay hIn hdec

/-- `decode_leavesAt` for the depth that the checker supports. -/
theorem decode_leaves (ty : MirTy) (d : Nat) (ls : List (Nat × Leaf))
    (lay : LayoutData) (v : Val) (hls : leavesOf d ty = some ls)
    (hlay : layoutOfTyV2 ty = some lay) (hIn : d + lay.size ≤ bs.length)
    (hdec : decodeValV2 profileV2TargetEndian ty ((bs.drop d).take lay.size) =
      .ok (some v)) :
    (∀ p, p ∈ ls → LeafBytes bs p) ∧
      ∀ vis, ownWalk m mu ty v vis = bufWalk m mu bs vis ls :=
  decode_leavesAt m mu bs tyDepth ty d ls lay v hls hlay hIn hdec

end

theorem window_init_of_leafBytes {bs : List AllocByte} {d n al : Nat}
    (h : LeafBytes bs (d, .ints n al)) :
    isSliceAllInit ((bs.drop d).take n) = true :=
  (isSliceAllInit_window_iff bs h.1).mpr h.2

/-- Scalars whose every decoded value is well typed. -/
@[expose] def isFlagTy : MirTy → Bool
  | .bool | .char => true
  | _ => false

theorem evalFlag {ty : MirTy} {l : ConstLit} {v : Val} (ht : isFlagTy ty = true)
    (h : evalConstLit ty l = .ok v) : checkValV2 v ty = true := by
  unfold evalConstLit at h
  cases ty with
  | bool =>
    induction l with
    | scalar bits =>
      dsimp only at h
      induction h1 : (truncateBits .i8 bits != bits) with
      | true => rw [h1] at h; injection h
      | false =>
        rw [h1] at h
        induction h2 : (UInt8.ofNat (truncateBits .i8 bits).toNat == 0) with
        | true => rw [h2] at h; injection h with h; subst h; rfl
        | false =>
          rw [h2] at h
          induction h3 : (UInt8.ofNat (truncateBits .i8 bits).toNat == 1) with
          | true => rw [h3] at h; injection h with h; subst h; rfl
          | false => rw [h3] at h; injection h
    | _ => injection h
  | char =>
    induction l with
    | scalar bits =>
      dsimp only at h
      induction h1 : (truncateBits .i32 bits != bits) with
      | true => rw [h1] at h; injection h
      | false =>
        rw [h1] at h
        induction h2 : isUnicodeScalar bits.toNat with
        | false => rw [h2] at h; injection h
        | true => rw [h2] at h; injection h with h; subst h; rfl
    | _ => injection h
  | _ => injection ht

theorem decode_flag {ty : MirTy} {bs : List AllocByte} {v : Val}
    (ht : isFlagTy ty = true)
    (h : decodeValV2 profileV2TargetEndian ty bs = .ok (some v)) :
    checkValV2 v ty = true := by
  have hE : ∀ n, layoutOfTy ty = some n →
      decodeValV2 profileV2TargetEndian ty bs =
        (if !Nat.beq bs.length n.size then .error .unsupported
        else if Nat.beq n.size 0 then
          match evalConstLit ty .zeroSized with
          | .ok v => .ok (some v)
          | .error k => .error k
        else match initBytes? bs with
          | none => .ok none
          | some raw =>
            match evalConstLit ty
                (.scalar (BitVec.ofNat 128 (decodeUInt .little raw))) with
            | .ok v => .ok (some v)
            | .error k => .error k) := by
    intro n hn
    cases ty with
    | bool => injection hn with hn; subst hn; rfl
    | char => injection hn with hn; subst hn; rfl
    | _ => injection ht
  have hL : ∃ n, layoutOfTy ty = some n := by
    cases ty with
    | bool => exact ⟨_, rfl⟩
    | char => exact ⟨_, rfl⟩
    | _ => injection ht
  exact match hL with
  | ⟨n, hn⟩ => by
    rw [hE n hn] at h
    revert h
    induction (!Nat.beq bs.length n.size) with
    | true => intro h; injection h
    | false =>
      induction Nat.beq n.size 0 with
      | true =>
        intro h
        induction h1 : evalConstLit ty .zeroSized with
        | error k => rw [h1] at h; injection h
        | ok u =>
          rw [h1] at h
          injection h with h
          injection h with h
          subst h
          exact evalFlag ht h1
      | false =>
        induction initBytes? bs with
        | none => intro h; injection h with h; injection h
        | some raw =>
          intro h
          dsimp only at h
          induction h1 : evalConstLit ty
              (.scalar (BitVec.ofNat 128 (decodeUInt .little raw))) with
          | error k => rw [h1] at h; injection h
          | ok u =>
            rw [h1] at h
            injection h with h
            injection h with h
            subst h
            exact evalFlag ht h1

/-- A value with these leaves is well typed. -/
@[expose] def knownLeaves : List (Nat × Leaf) → Bool
  | [] => true
  | (_, .ints _ _) :: ls => knownLeaves ls
  | (_, .vec _ _) :: ls => knownLeaves ls
  | (_, .other ty _ _) :: ls => isFlagTy ty && knownLeaves ls

theorem knownLeaves_append : ∀ {xs ys : List (Nat × Leaf)},
    knownLeaves (xs ++ ys) = true →
      knownLeaves xs = true ∧ knownLeaves ys = true
  | [], _, h => ⟨rfl, h⟩
  | (_, .ints _ _) :: xs, _, h => knownLeaves_append (xs := xs) h
  | (_, .vec _ _) :: xs, _, h => knownLeaves_append (xs := xs) h
  | (_, .other ty _ _) :: xs, ys, h => by
    have h1 : (isFlagTy ty && knownLeaves (xs ++ ys)) = true := h
    have h2 := knownLeaves_append (xs := xs) (bool_and_right h1)
    refine ⟨?_, h2.2⟩
    change (isFlagTy ty && knownLeaves xs) = true
    rw [bool_and_left h1, h2.1]
    rfl

theorem knownLeaves_of_append : ∀ {xs ys : List (Nat × Leaf)},
    knownLeaves xs = true → knownLeaves ys = true →
      knownLeaves (xs ++ ys) = true
  | [], _, _, h => h
  | (_, .ints _ _) :: xs, _, h1, h2 => knownLeaves_of_append (xs := xs) h1 h2
  | (_, .vec _ _) :: xs, _, h1, h2 => knownLeaves_of_append (xs := xs) h1 h2
  | (_, .other ty _ _) :: xs, ys, h1, h2 => by
    have h3 : (isFlagTy ty && knownLeaves xs) = true := h1
    change (isFlagTy ty && knownLeaves (xs ++ ys)) = true
    rw [bool_and_left h3,
      knownLeaves_of_append (xs := xs) (bool_and_right h3) h2]
    rfl

/-- `leavesAt_decode` for struct fields. -/
theorem fieldLeaves_decode (bs : List AllocByte)
    {leaves : Nat → MirTy → Option (List (Nat × Leaf))}
    (hL : ∀ (ty : MirTy) (d : Nat) (ls : List (Nat × Leaf))
      (lay : LayoutData), leaves d ty = some ls →
      layoutOfTyV2 ty = some lay → d + lay.size ≤ bs.length →
      (∀ p, p ∈ ls → LeafBytes bs p) →
      ∃ v, decodeValV2 profileV2TargetEndian ty
          ((bs.drop d).take lay.size) = .ok (some v) ∧
        (knownLeaves ls = true → checkValV2 v ty = true)) :
    ∀ (tys : List MirTy)
    (d sz : Nat) (offs : List Nat) (ls : List (Nat × Leaf)),
    fieldLeaves leaves d sz offs tys = some ls → d + sz ≤ bs.length →
    (∀ p, p ∈ ls → LeafBytes bs p) →
    ∃ vs, decodeStructFieldsV2 profileV2TargetEndian
        ((bs.drop d).take sz) offs tys = .ok (some vs) ∧
      (knownLeaves ls = true → checkValV2List vs tys = true)
  | [], d, sz, offs, ls, hls, _, _ => by
    cases offs with
    | cons o offs => injection hls
    | nil => exact ⟨[], rfl, fun _ => rfl⟩
  | ty :: tys, d, sz, offs, ls, hls, hIn, hOk => by
    cases offs with
    | nil => injection hls
    | cons off offs =>
      unfold fieldLeaves at hls
      induction hlay : layoutOfTyV2 ty with
      | none => rw [hlay] at hls; injection hls
      | some fl =>
        rw [hlay] at hls
        dsimp only at hls
        induction hfit : Nat.ble (off + fl.size) sz with
        | false => rw [hfit] at hls; injection hls
        | true =>
          rw [hfit] at hls
          have hle : off + fl.size ≤ sz := (nat_ble_iff _ _).mp hfit
          induction h1 : leaves (d + off) ty with
          | none => rw [h1] at hls; injection hls
          | some xs =>
            rw [h1] at hls
            induction h2 : fieldLeaves leaves d sz offs tys with
            | none => rw [h2] at hls; injection hls
            | some ys =>
              rw [h2] at hls
              injection hls with hls
              subst hls
              have hIn' : d + off + fl.size ≤ bs.length := by
                rw [Nat.add_assoc]
                exact Nat.le_trans (Nat.add_le_add_left hle d) hIn
              exact match hL ty (d + off) xs fl h1 hlay hIn'
                  (fun p hp => hOk p (mem_append_left ys hp)),
                fieldLeaves_decode bs hL tys d sz offs ys h2 hIn
                  (fun p hp => hOk p (mem_append_right xs hp)) with
              | ⟨v, hv, hc⟩, ⟨vs, hvs, hcs⟩ => by
                refine ⟨v :: vs, ?_, ?_⟩
                · rw [decode_fields_eq, hlay]
                  dsimp only
                  rw [window_window bs hle, hv, hvs]
                · intro hk
                  have hk := knownLeaves_append hk
                  change (checkValV2 v ty && checkValV2List vs tys) = true
                  rw [hc hk.1, hcs hk.2]
                  rfl

/-- `leavesAt_decode` for a type that the checker does not take apart. -/
theorem other_decode (bs : List AllocByte) {ty : MirTy} {d : Nat}
    {ls : List (Nat × Leaf)} {lay : LayoutData}
    (hls : otherLeaf d ty = some ls) (hlay : layoutOfTyV2 ty = some lay)
    (hOk : ∀ p, p ∈ ls → LeafBytes bs p) :
    ∃ v, decodeValV2 profileV2TargetEndian ty
        ((bs.drop d).take lay.size) = .ok (some v) ∧
      (knownLeaves ls = true → checkValV2 v ty = true) := by
  unfold otherLeaf at hls
  rw [hlay] at hls
  injection hls with hls
  subst hls
  exact match hOk _ (.head _) with
  | ⟨_, v, hv⟩ => by
    exact ⟨v, hv, fun h => decode_flag (bool_and_left h) hv⟩

/-- A window with well-formed leaves decodes at its pointee type. -/
theorem leavesAt_decode (bs : List AllocByte) : ∀ (n : Nat) (ty : MirTy)
    (d : Nat) (ls : List (Nat × Leaf)) (lay : LayoutData),
    leavesAt n d ty = some ls → layoutOfTyV2 ty = some lay →
    d + lay.size ≤ bs.length → (∀ p, p ∈ ls → LeafBytes bs p) →
    ∃ v, decodeValV2 profileV2TargetEndian ty
        ((bs.drop d).take lay.size) = .ok (some v) ∧
      (knownLeaves ls = true → checkValV2 v ty = true) := by
  intro n
  induction n with
  | zero =>
    intro ty d ls lay hls _ _ _
    injection hls
  | succ n ih =>
    intro ty d ls lay hls hlay hIn hOk
    cases ty with
    | int w s =>
      injection hls with hls
      injection hlay with hlay
      subst hls
      subst hlay
      exact match decode_int_ok w s (length_window bs hIn)
          (window_init_of_leafBytes (hOk _ (.head _))) with
      | ⟨sv, hv, hc⟩ => by exact ⟨_, hv, fun _ => hc⟩
    | array elem k =>
      cases elem with
      | int w s =>
        injection hls with hls
        injection hlay with hlay
        subst hls
        subst hlay
        have hInit := window_init_of_leafBytes (hOk _ (.head _))
        exact match init_chunks_decode w s k _ hInit (length_window bs hIn) with
        | ⟨vs, hvs, hl, hu⟩ => by
          refine ⟨.array vs, ?_, fun _ => ?_⟩
          · rw [decode_array_eq, length_window bs hIn, nat_beq_refl, hvs]
            rfl
          · change (Nat.beq vs.length k &&
              checkValUniformV2 (fun v => checkValV2 v (.int w s)) vs) = true
            rw [hl, nat_beq_refl, hu]
            rfl
      | _ => exact other_decode bs hls hlay hOk
    | vec elem =>
      cases elem with
      | int w s =>
        injection hls with hls
        injection hlay with hlay
        subst hls
        subst hlay
        exact match hOk _ (.head _) with
        | ⟨_, bp, cap, len, hdec⟩ => by
          refine ⟨.vec bp cap len, ?_, fun _ => ?_⟩
          · rw [decode_vec_eq, length_window bs hIn, hdec]
            rfl
          · exact match decodeVecHandle_inv hdec with
            | ⟨bp', cap', len', hv, hw, hcap⟩ => by
              injection hv with h1 h2 h3
              subst h1
              subst h2
              change (IntWidth.beq bp.width .isize &&
                Nat.blt cap.toNat (Nat.pow 2 63)) = true
              rw [hw]
              have h63 : cap.toNat < isizeMaxBytes := (nat_blt_iff _ _).mp hcap
              rw [nat_blt_true (show cap.toNat < Nat.pow 2 63 from h63)]
              rfl
      | _ => exact other_decode bs hls hlay hOk
    | struct_ l fs =>
      unfold leavesAt at hls
      dsimp only at hls
      induction hS : isString l with
      | true =>
        rw [hS] at hls
        exact other_decode bs hls hlay hOk
      | false =>
      rw [hS, hlay] at hls
      exact match fieldLeaves_decode bs ih fs d lay.size l.fieldOffsets ls hls
          hIn hOk with
      | ⟨vs, hvs, hc⟩ => by
        refine ⟨.tuple vs, ?_, hc⟩
        rw [decode_struct_eq, hlay]
        dsimp only
        rw [length_window bs hIn, nat_beq_refl, hvs]
        rfl
    | _ => exact other_decode bs hls hlay hOk

/-- `leavesAt_decode` for the depth that the checker supports. -/
theorem leaves_decode (bs : List AllocByte) (ty : MirTy) (d : Nat)
    (ls : List (Nat × Leaf)) (lay : LayoutData) (hls : leavesOf d ty = some ls)
    (hlay : layoutOfTyV2 ty = some lay) (hIn : d + lay.size ≤ bs.length)
    (hOk : ∀ p, p ∈ ls → LeafBytes bs p) :
    ∃ v, decodeValV2 profileV2TargetEndian ty
        ((bs.drop d).take lay.size) = .ok (some v) ∧
      (knownLeaves ls = true → checkValV2 v ty = true) :=
  leavesAt_decode bs tyDepth ty d ls lay hls hlay hIn hOk

end Anneal.AutoV2
