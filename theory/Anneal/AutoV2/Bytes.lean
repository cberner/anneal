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
public import Anneal.MirWp.Scalars
public import Anneal.MirWp.Reflection
public import Anneal.AutoV2.Ints

public section

/-!
# Integers in memory (`Anneal.AutoV2.Bytes`)

Little-endian integers survive a round trip through memory, and initialized
bytes of the right size always decode. The library restates these facts instead
of importing them, for the reason that `Anneal.AutoV2.Ints` gives.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-! ## Splices -/

theorem length_take_of_le {α : Type} :
    ∀ (xs : List α) (n : Nat), n ≤ xs.length → (xs.take n).length = n
  | _, 0, _ => rfl
  | [], _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: xs, k + 1, h =>
    congrArg Nat.succ (length_take_of_le xs k (Nat.le_of_succ_le_succ h))

theorem length_drop_eq {α : Type} :
    ∀ (xs : List α) (n : Nat), (xs.drop n).length = xs.length - n
  | [], 0 => rfl
  | [], k + 1 => (Nat.zero_sub (k + 1)).symm
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => by
    change (xs.drop k).length = (xs.length + 1) - (k + 1)
    rw [length_drop_eq xs k, Nat.succ_sub_succ]

theorem length_map_eq {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (length_map_eq f xs)

theorem drop_append_len {α : Type} (ys : List α) :
    ∀ (xs : List α) (k : Nat), (xs ++ ys).drop (xs.length + k) = ys.drop k
  | [], k => congrArg (fun n => ys.drop n) (Nat.zero_add k)
  | _ :: xs, k => by
    rw [List.length_cons, Nat.add_right_comm]
    exact drop_append_len ys xs k

theorem take_append_self {α : Type} (ys : List α) :
    ∀ xs : List α, (xs ++ ys).take xs.length = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (take_append_self ys xs)

theorem drop_drop_eq {α : Type} :
    ∀ (xs : List α) (a k : Nat), (xs.drop a).drop k = xs.drop (a + k)
  | xs, 0, k => congrArg (fun n => xs.drop n) (Nat.zero_add k).symm
  | [], _ + 1, 0 => rfl
  | [], _ + 1, _ + 1 => rfl
  | _ :: xs, j + 1, k => by
    rw [Nat.add_right_comm]
    exact drop_drop_eq xs j k

theorem splice_length {α : Type} {xs bs : List α} {off : Nat}
    (h : off + bs.length ≤ xs.length) :
    (xs.take off ++ bs ++ xs.drop (off + bs.length)).length = xs.length := by
  have hOff : off ≤ xs.length := Nat.le_trans (Nat.le_add_right _ _) h
  rw [List.length_append, List.length_append, length_take_of_le xs off hOff,
    length_drop_eq, Nat.add_sub_of_le h]

theorem splice_read_same {α : Type} {xs bs : List α} {off : Nat}
    (hOff : off ≤ xs.length) :
    ((xs.take off ++ bs ++ xs.drop (off + bs.length)).drop off).take
        bs.length = bs := by
  have h := drop_append_len (bs ++ xs.drop (off + bs.length)) (xs.take off) 0
  rw [length_take_of_le xs off hOff] at h
  rw [List.append_assoc]
  change ((xs.take off ++ (bs ++ xs.drop (off + bs.length))).drop
    (off + 0)).take bs.length = bs
  rw [h]
  exact take_append_self _ bs

theorem take_append_prefix {α : Type} (ys : List α) :
    ∀ (xs : List α) (s o : Nat), s ≤ o → o ≤ xs.length →
      (xs.take o ++ ys).take s = xs.take s
  | _, 0, _, _, _ => rfl
  | [], _ + 1, 0, hs, _ => absurd hs (Nat.not_succ_le_zero _)
  | [], _ + 1, _ + 1, _, ho => absurd ho (Nat.not_succ_le_zero _)
  | _ :: _, _ + 1, 0, hs, _ => absurd hs (Nat.not_succ_le_zero _)
  | x :: xs, k + 1, j + 1, hs, ho =>
    congrArg (x :: ·) (take_append_prefix ys xs k j
      (Nat.le_of_succ_le_succ hs) (Nat.le_of_succ_le_succ ho))

theorem drop_take_append_prefix {α : Type} (ys : List α) :
    ∀ (xs : List α) (o' s o : Nat), o' + s ≤ o → o ≤ xs.length →
      ((xs.take o ++ ys).drop o').take s = (xs.drop o').take s
  | xs, 0, s, o, h, ho =>
    take_append_prefix ys xs s o (Nat.le_trans (Nat.le_add_left s 0) h) ho
  | [], k + 1, s, _, h, ho => by
    have h2 := Nat.le_trans h ho
    rw [Nat.add_right_comm k 1 s] at h2
    exact absurd h2 (Nat.not_succ_le_zero _)
  | _ :: _, k + 1, s, 0, h, _ => by
    rw [Nat.add_right_comm k 1 s] at h
    exact absurd h (Nat.not_succ_le_zero _)
  | _ :: xs, k + 1, s, j + 1, h, ho => by
    rw [Nat.add_right_comm k 1 s] at h
    exact drop_take_append_prefix ys xs k s j (Nat.le_of_succ_le_succ h)
      (Nat.le_of_succ_le_succ ho)

/-- A splice does not change a window that it does not touch. -/
theorem splice_read_disjoint {α : Type} (xs bs : List α) {o o' s : Nat}
    (hO : o ≤ xs.length) (hD : o' + s ≤ o ∨ o + bs.length ≤ o') :
    ((xs.take o ++ bs ++ xs.drop (o + bs.length)).drop o').take s =
      (xs.drop o').take s := by
  induction hD with
  | inl h =>
    rw [List.append_assoc]
    exact drop_take_append_prefix _ xs o' s o h hO
  | inr h =>
    have hX : (xs.take o ++ bs).length = o + bs.length := by
      rw [List.length_append, length_take_of_le xs o hO]
    have hK := drop_append_len (xs.drop (o + bs.length)) (xs.take o ++ bs)
      (o' - (o + bs.length))
    rw [drop_drop_eq, hX, Nat.add_sub_of_le h] at hK
    rw [hK]

/-! ## Little-endian numbers -/

theorem leBytes_length :
    ∀ n v : Nat, (leBytesOfNat n v).length = n
  | 0, _ => rfl
  | n + 1, v => congrArg Nat.succ (leBytes_length n (Nat.div v 256))

theorem natOfLe_leBytes :
    ∀ (n v : Nat), v < Nat.pow 256 n → natOfLeBytes (leBytesOfNat n v) = v
  | 0, v, h => (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le v)).symm
  | n + 1, v, h => by
    have hDiv : Nat.div v 256 < Nat.pow 256 n :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    change Nat.mod (Nat.mod v 256) (Nat.pow 2 8) +
      256 * natOfLeBytes (leBytesOfNat n (Nat.div v 256)) = v
    rw [natOfLe_leBytes n (Nat.div v 256) hDiv]
    have hm : Nat.mod (Nat.mod v 256) (Nat.pow 2 8) = Nat.mod v 256 :=
      Nat.mod_eq_of_lt (Nat.mod_lt v (by decide))
    rw [hm]
    exact Nat.mod_add_div v 256

theorem natOfLe_lt :
    ∀ bs : List UInt8, natOfLeBytes bs < Nat.pow 256 bs.length
  | [] => Nat.zero_lt_one
  | b :: rest => by
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have h1 : b.toNat + 256 * natOfLeBytes rest <
        256 + 256 * natOfLeBytes rest := Nat.add_lt_add_right hb _
    have h2 : 256 + 256 * natOfLeBytes rest =
        256 * (natOfLeBytes rest + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    rw [h2] at h1
    have h3 := Nat.mul_le_mul_left 256 (natOfLe_lt rest)
    have hPow : Nat.pow 256 (rest.length + 1) =
        256 * Nat.pow 256 rest.length := Nat.mul_comm _ _
    change b.toNat + 256 * natOfLeBytes rest < Nat.pow 256 (rest.length + 1)
    rw [hPow]
    exact Nat.lt_of_lt_of_le h1 h3

/-! ## Initialized bytes -/

/-- Initialized bytes have values. -/
theorem initBytes_ok :
    ∀ {bs : List AllocByte}, isSliceAllInit bs = true →
      ∃ raw, initBytes? bs = some raw ∧ raw.length = bs.length
  | [], _ => ⟨[], rfl, rfl⟩
  | .uninit :: _, h => by injection h
  | .init b _ :: rest, h => by
    exact match initBytes_ok (bs := rest) h with
    | ⟨raw, hRaw, hLen⟩ => by
      refine ⟨b :: raw, ?_, congrArg Nat.succ hLen⟩
      change (match initBytes? rest with
        | some bs => some (b :: bs)
        | none => none) = some (b :: raw)
      rw [hRaw]

theorem initBytes_map (prov : Option AllocId) :
    ∀ bs : List UInt8,
      initBytes? (bs.map (fun b => AllocByte.init b prov)) = some bs
  | [] => rfl
  | b :: rest => by
    change (match initBytes? (rest.map (fun b => AllocByte.init b prov)) with
      | some bs => some (b :: bs)
      | none => none) = some (b :: rest)
    rw [initBytes_map prov rest]

theorem provMatch_map (a : AllocId) :
    ∀ bs : List UInt8,
      provMatch (some a) (bs.map (fun b => AllocByte.init b (some a))) =
        some (some a)
  | [] => rfl
  | b :: rest => by
    change provMatch (if Nat.beq a a then some a else none)
      (rest.map (fun b => AllocByte.init b (some a))) = some (some a)
    rw [nat_beq_refl]
    exact provMatch_map a rest

theorem provMatch_map_none :
    ∀ bs : List UInt8,
      provMatch none (bs.map (fun b => AllocByte.init b none)) = some none
  | [] => rfl
  | _ :: rest => provMatch_map_none rest

theorem readPtrProv_map (prov : Option AllocId) (x : Nat) :
    readPtrProv? ((encodeUInt .little 8 x).map
      (fun b => AllocByte.init b prov)) = some prov := by
  cases prov with
  | none => exact provMatch_map_none (leBytesOfNat 7 (Nat.div x 256))
  | some a => exact provMatch_map a (leBytesOfNat 7 (Nat.div x 256))

theorem decode_le8 (c : UInt64) :
    UInt64.ofNat (decodeUInt .little (encodeUInt .little 8 c.toNat)) = c := by
  change UInt64.ofNat (natOfLeBytes (leBytesOfNat 8 c.toNat)) = c
  rw [natOfLe_leBytes 8 c.toNat c.toBitVec.isLt, uint64_ofNat_toNat]

/-! ## The codec at the types that the checker supports

Each equation holds by unfolding. Rewriting with them keeps proofs away from the
equations that Lean derives for the whole codec, which are large. -/

theorem decode_array_eq (w : IntWidth) (s : Bool) (n : Nat)
    (bs : List AllocByte) :
    decodeValV2 profileV2TargetEndian (.array (.int w s) n) bs =
      if !Nat.beq bs.length (n * (intLayout w).size) then
        .error .unsupported
      else
        match decodeFixedChunks (intLayout w).size
            (decodeValV2 profileV2TargetEndian (.int w s)) n bs with
        | .error k => .error k
        | .ok none => .ok none
        | .ok (some vs) => .ok (some (.array vs)) := rfl

theorem decode_vec_eq (w : IntWidth) (s : Bool) (bs : List AllocByte) :
    decodeValV2 profileV2TargetEndian (.vec (.int w s)) bs =
      if !Nat.beq bs.length 24 then .error .unsupported
      else .ok (decodeVecHandleV2 .little bs) := rfl

theorem decode_range_eq (bs : List AllocByte) :
    decodeValV2 profileV2TargetEndian (.range (.int .isize false)) bs =
      if !Nat.beq bs.length 16 then .error .unsupported
      else
        match initBytes? bs with
        | none => .ok none
        | some raw =>
          .ok (some (.range (UInt64.ofNat (decodeUInt .little (raw.take 8)))
            (UInt64.ofNat (decodeUInt .little (raw.drop 8))))) := rfl

theorem decode_struct_eq (l : StructLayout) (fs : List MirTy)
    (bs : List AllocByte) :
    decodeValV2 profileV2TargetEndian (.struct_ l fs) bs =
      match layoutOfTyV2 (.struct_ l fs) with
      | none => .error .unsupported
      | some lay =>
        if !Nat.beq bs.length lay.size then .error .unsupported
        else
          match decodeStructFieldsV2 profileV2TargetEndian bs
              l.fieldOffsets fs with
          | .error k => .error k
          | .ok none => .ok none
          | .ok (some vs) => .ok (some (.tuple vs)) := rfl

theorem decode_fields_eq (off : Nat) (offs : List Nat) (ty : MirTy)
    (tys : List MirTy) (bs : List AllocByte) :
    decodeStructFieldsV2 profileV2TargetEndian bs (off :: offs) (ty :: tys) =
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        match decodeValV2 profileV2TargetEndian ty
            ((bs.drop off).take lay.size),
          decodeStructFieldsV2 profileV2TargetEndian bs offs tys with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok none, _ => .ok none
        | _, .ok none => .ok none
        | .ok (some v), .ok (some vs) => .ok (some (v :: vs)) := rfl

theorem encode_array_eq (w : IntWidth) (s : Bool) (n : Nat)
    (vs : List Val) :
    encodeValV2 profileV2TargetEndian (.array (.int w s) n) (.array vs) =
      if !checkValV2 (.array vs) (.array (.int w s) n) then
        .error .unsupported
      else if !(layoutOfTyV2 (.int w s)).isSome || !Nat.beq vs.length n then
        .error .unsupported
      else
        encodeValListWith (encodeValV2 profileV2TargetEndian (.int w s)) vs :=
  rfl

theorem encode_struct_eq (l : StructLayout) (fs : List MirTy)
    (vs : List Val) :
    encodeValV2 profileV2TargetEndian (.struct_ l fs) (.tuple vs) =
      if !checkValV2 (.tuple vs) (.struct_ l fs) then .error .unsupported
      else
        match layoutOfTyV2 (.struct_ l fs) with
        | none => .error .unsupported
        | some _ =>
          encodeStructFieldsV2 profileV2TargetEndian
            (List.replicate l.size .uninit) l.fieldOffsets fs vs := rfl

theorem encode_fields_eq (buf : List AllocByte) (off : Nat)
    (offs : List Nat) (ty : MirTy) (tys : List MirTy) (v : Val)
    (vs : List Val) :
    encodeStructFieldsV2 profileV2TargetEndian buf (off :: offs) (ty :: tys)
        (v :: vs) =
      match encodeValV2 profileV2TargetEndian ty v with
      | .error k => .error k
      | .ok bs =>
        match overwriteBytesAt buf off bs with
        | none => .error .unsupported
        | some buf' =>
          encodeStructFieldsV2 profileV2TargetEndian buf' offs tys vs := rfl

/-! ## Integers -/

theorem intModulus_eq (w : IntWidth) :
    Nat.pow 256 (intLayout w).size = Anneal.MirWp.intWidthModulus w := by
  cases w <;> decide

/-- Bytes with values `raw` decode to the number that they spell. -/
theorem decode_int_raw {w : IntWidth} (s : Bool) {bs : List AllocByte}
    {raw : List UInt8} (hLen : bs.length = (intLayout w).size)
    (hRaw : initBytes? bs = some raw)
    (hLt : natOfLeBytes raw < Anneal.MirWp.intWidthModulus w) :
    decodeValV2 profileV2TargetEndian (.int w s) bs =
      .ok (some (.scalar ⟨w, s, BitVec.ofNat 128 (natOfLeBytes raw)⟩)) := by
  have hT := truncateBits_ofNat_of_lt w hLt
  have hNz : Nat.beq (intLayout w).size 0 = false := by cases w <;> rfl
  change (if !Nat.beq bs.length (intLayout w).size then
      Except.error FaultKind.unsupported
    else if Nat.beq (intLayout w).size 0 then
      match evalConstLit (.int w s) .zeroSized with
      | .ok v => Except.ok (some v)
      | .error k => .error k
    else match initBytes? bs with
      | none => .ok none
      | some r =>
        match (if truncateBits w (BitVec.ofNat 128 (natOfLeBytes r)) !=
            BitVec.ofNat 128 (natOfLeBytes r) then
            Except.error FaultKind.unsupported
          else .ok (Val.scalar ⟨w, s,
            truncateBits w (BitVec.ofNat 128 (natOfLeBytes r))⟩)) with
        | .ok v => .ok (some v)
        | .error k => .error k) = _
  rw [hLen, nat_beq_refl, hNz, hRaw]
  dsimp only
  rw [hT, bne_self_eq_false]
  rfl

theorem int_check_inv {v : Val} {w : IntWidth} {s : Bool}
    (h : checkValV2 v (.int w s) = true) :
    ∃ bits, v = .scalar ⟨w, s, bits⟩ ∧
      truncateBits w bits = bits := by
  cases v with
  | scalar sv =>
    cases sv with
    | mk w' s' bits =>
      change checkVal (.scalar ⟨w', s', bits⟩) (.int w s) = true at h
      unfold checkVal Val.ty? at h
      dsimp only at h
      cases hwf : ScalarVal.wf ⟨w', s', bits⟩ with
      | false => rw [hwf] at h; injection h
      | true =>
        rw [hwf] at h
        have h1 : (IntWidth.beq w' w && (s' == s)) = true := h
        have h2 := intWidth_eq_of_beq (bool_and_left h1)
        have h3 : s' = s := eq_of_beq (bool_and_right h1)
        subst h2
        subst h3
        exact ⟨bits, rfl, eq_of_beq hwf⟩
  | boxPtr p l => cases l <;> injection h
  | optionVal o => cases o <;> injection h
  | _ => injection h

theorem int_check_scalar {w : IntWidth} {s : Bool} {b : BitVec 128}
    (h : truncateBits w b = b) :
    checkValV2 (.scalar ⟨w, s, b⟩) (.int w s) = true := by
  change checkVal (.scalar ⟨w, s, b⟩) (.int w s) = true
  have hWf : ScalarVal.wf ⟨w, s, b⟩ = true := by
    unfold ScalarVal.wf
    dsimp only
    rw [h]
    exact beq_self_eq_true b
  unfold checkVal Val.ty?
  dsimp only
  rw [hWf]
  exact Anneal.MirWp.mirTy_beq_refl (.int w s)

/-- Initialized bytes of an integer's size decode to a value of its type. -/
theorem decode_int_ok (w : IntWidth) (s : Bool) {bs : List AllocByte}
    (hLen : bs.length = (intLayout w).size)
    (hInit : isSliceAllInit bs = true) :
    ∃ sv : ScalarVal,
      decodeValV2 profileV2TargetEndian (.int w s) bs =
          .ok (some (.scalar sv)) ∧
        checkValV2 (.scalar sv) (.int w s) = true := by
  exact match initBytes_ok hInit with
  | ⟨raw, hRaw, hRawLen⟩ => by
    have hLt := natOfLe_lt raw
    rw [hRawLen, hLen, intModulus_eq] at hLt
    exact ⟨_, decode_int_raw s hLen hRaw hLt,
      int_check_scalar (truncateBits_ofNat_of_lt w hLt)⟩

/-- An integer survives a round trip through memory. -/
theorem int_roundtrip {w : IntWidth} {s : Bool} {b : BitVec 128}
    (h : truncateBits w b = b) :
    ∃ bs : List AllocByte,
      encodeValV2 profileV2TargetEndian (.int w s) (.scalar ⟨w, s, b⟩) =
        .ok bs ∧ bs.length = (intLayout w).size ∧
      decodeValV2 profileV2TargetEndian (.int w s) bs =
        .ok (some (.scalar ⟨w, s, b⟩)) := by
  have hc : checkValV2 (.scalar ⟨w, s, b⟩) (.int w s) = true :=
    int_check_scalar h
  have hSz : w.byteSize = (intLayout w).size := by cases w <;> rfl
  have hLt : b.toNat < Anneal.MirWp.intWidthModulus w := by
    rw [← h, Anneal.MirWp.toNat_truncateBits]
    exact Nat.mod_lt _ (Anneal.MirWp.intWidth_modulus_pos w)
  have hBack : natOfLeBytes (leBytesOfNat w.byteSize b.toNat) = b.toNat := by
    apply natOfLe_leBytes
    rw [hSz, intModulus_eq]
    exact hLt
  have hLen : ((leBytesOfNat w.byteSize b.toNat).map
      (fun x => AllocByte.init x none)).length = (intLayout w).size := by
    rw [length_map_eq, leBytes_length, hSz]
  refine ⟨(leBytesOfNat w.byteSize b.toNat).map
    (fun x => AllocByte.init x none), ?_, hLen, ?_⟩
  · change (if !checkValV2 (.scalar ⟨w, s, b⟩) (.int w s) then
        Except.error FaultKind.unsupported
      else if !checkVal (.scalar ⟨w, s, b⟩) (.int w s) then
        Except.error FaultKind.unsupported
      else Except.ok _) = _
    rw [hc, show checkVal (.scalar ⟨w, s, b⟩) (.int w s) = true from hc]
    rfl
  · rw [decode_int_raw s hLen (initBytes_map none _) (by rw [hBack]; exact hLt),
      hBack, bitVec128_ofNat_toNat]

end Anneal.AutoV2
