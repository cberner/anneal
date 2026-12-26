-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedFrame
import SharedOption
import PageInputSpec
import ReadMir
import Anneal.MirWp.V2Memory.Core
import Init.Data.List.Lemmas

namespace SharedGet
open SharedHeap Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open PageInput TbTrace

abbrev byte := MirTy.int .i8 false
abbrev refBytes := MirTy.ref .shared (.slice byte)
abbrev slice (l r : Nat) :=
  Val.slicePtr ⟨some 1, UInt64.ofNat l, .isize⟩ (UInt64.ofNat (r - l))

variable {xs : Spec.Bytes} {l r : Nat}

private theorem offset {n : Nat} (h : n < isizeMaxBytes) :
    (UInt64.ofNat n).toNat = n :=
  toNat_uint64_ofNat_lt (Nat.lt_trans h (by decide))

private theorem checked {m : MemoryState}
    (lookup : findAllocation 1 m.allocations =
      some ⟨1, 0, .shared, storage xs, true⟩)
    (small : xs.length < isizeMaxBytes) :
    sliceFromRawPartsCheck m false 1 0 base (UInt64.ofNat xs.length) =
      .ok (view xs) := by
  let a : Allocation := ⟨1, 0, .shared, storage xs, true⟩
  have room : isInBounds a 0 xs.length = true := by
    change Nat.ble (0 + xs.length) (storage xs).length = true
    rw [Nat.zero_add,
      show (storage xs).length = xs.length from List.length_map _]
    exact Nat.ble_eq_true_of_le (Nat.le_refl _)
  have init (bs : Spec.Bytes) : isSliceAllInit (storage bs) = true := by
    induction bs with
    | nil => rfl
    | cons _ _ ih => exact ih
  dsimp only [sliceFromRawPartsCheck, sliceRefRawCheck, base]
  rw [offset small, Nat.mul_one, blt_true_of_lt small, lookup]
  dsimp only
  rw [show (0 : UInt64).toNat = 0 from rfl, room]
  change (if !isSliceAllInit ((storage xs).take xs.length)
    then Except.error FaultKind.undefined else .ok (view xs)) = _
  rw [isSliceAllInit_take _ _ (init xs)]
  rfl

-- Both calls check the full page before advancing its pointer. The
-- offset may equal the length for an empty slice at the end of the page.
private theorem subslice {m : MemoryState}
    (lookup : findAllocation 1 m.allocations =
      some ⟨1, 0, .shared, storage xs, true⟩)
    (small : xs.length < isizeMaxBytes) (lr : l ≤ r) (bound : r ≤ xs.length) :
    execSliceSubsliceOutcome m .shared .shared byte base
      (UInt64.ofNat xs.length) (UInt64.ofNat l).toNat (UInt64.ofNat r).toNat =
        .ok (slice l r) m := by
  have page := checked lookup small
  have valid := refValidInMem_of_sliceCheck (reqMut := .shared) page
  have hi := Nat.lt_of_le_of_lt bound small
  have room := Nat.le_trans lr bound
  have add := ptrAddInMem_u8_of_sliceCheck l page
    (by rw [offset small]; exact room)
  unfold execSliceSubsliceOutcome
  rw [offset hi, offset (Nat.lt_of_le_of_lt lr hi),
    ite_bool_false (b := !isSizedNoRefV2Ty byte) rfl,
    ite_bool_false (b := Mutability.beq .shared .shared &&
      Mutability.beq .shared .mut) rfl, valid]
  dsimp only
  rw [offset small, Nat.ble_eq_true_of_le lr, Nat.ble_eq_true_of_le bound,
    show layoutOfTyV2 byte = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [add]
  dsimp only [base]
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add]
  rfl

variable {s : StateTb} {x : Loans} {t size : Nat} {cm : CallerMemory}

-- Protect the complete receiver on entry. Only the returned interval
-- needs a new unprotected loan, derived from the protected tag.
private theorem loans (rules : Rules) (valid : Valid s.mem x)
    (found : Found s.mem 1 xs.length) (known : x.known 1 t)
    (small : xs.length < isizeMaxBytes) (lr : l ≤ r) (bound : r ≤ xs.length) :
    ∃ y z : Loans,
      tbBeginTransientSliceCall {} {} (x.apply s) refBytes (view xs)
          (tag t) [] = .ok (x.frame, y.apply s, tag x.next) ∧
      tbReborrowVal (y.apply s) none .default_ false refBytes (slice l r)
          (tag x.next) {} none [] = .ok (z.apply s, tag y.next) ∧
      Valid s.mem z ∧ Active x z 1 ∧ z.known 1 y.next := by
  have bytes : tbPointeeSize (.slice byte)
      ((some (UInt64.ofNat xs.length)).map UInt64.toNat) none =
        some xs.length := by
    change some ((UInt64.ofNat xs.length).toNat * 1) = _
    rw [offset small, Nat.mul_one]
  have full : base.offsetBytes.toNat + xs.length ≤ xs.length :=
    Nat.le_of_eq (Nat.zero_add _)
  let ⟨y, start, validY, active⟩ :=
    SharedOption.beginCall (p := base) rules {} (.slice byte)
      (some (UInt64.ofNat xs.length)) valid found known rfl bytes full
  let p : PtrVal := ⟨some 1, UInt64.ofNat l, .isize⟩
  have hi := Nat.lt_of_le_of_lt bound small
  have room : p.offsetBytes.toNat + (r - l) ≤ xs.length := by
    dsimp only [p]
    rw [offset (Nat.lt_of_le_of_lt lr hi), Nat.add_sub_of_le lr]
    exact bound
  let ⟨z, borrow, validZ, more, fresh⟩ :=
    SharedUse.borrow (p := p) rules validY found active.tagged rfl room
  refine ⟨y, z, start, ?_, validZ, active.extend more, fresh⟩
  change tbReborrowOnePtr (y.apply s) none .default_ false .shared false
    p (tag x.next) {} ((UInt64.ofNat (r - l)).toNat * 1) = _
  rw [offset (Nat.lt_of_le_of_lt (Nat.sub_le r l) hi), Nat.mul_one, borrow]

-- The niche-encoded Some stores its only reference in a one-field struct.
theorem reborrowSome {u v : StateTb} {a b : TbTagVal}
    (step : tbReborrowVal u none .default_ false refBytes (slice l r)
      a {} none [] = .ok (v, b)) :
    tbReborrowVal u none .default_ false ReadMir.ty_17
        (.adtVal 1 (.tuple [slice l r])) (.some (.seq [a])) {} none [] =
      .ok (v, .some (.seq [b])) := by
  change (match (match (match tbReborrowVal u none .default_ false refBytes
      (slice l r) a {} none [] with
    | .error k => Except.error k
    | .ok (st, t) => .ok (st, [t])) with
    | .error k => Except.error k
    | .ok (st, ts) => .ok (st, TbTagVal.seq ts)) with
    | .error k => Except.error k
    | .ok (st, t) => .ok (st, TbTagVal.some t)) = _
  rw [step]

theorem sliceIndexRange (rules : Rules) (i : Nat) (valid : Valid s.mem x)
    (found : Found s.mem 1 size) (known : x.known 1 t)
    (mem : s.mem = entryMemoryWithCaller cm)
    (lookup : findAllocation 1 cm.allocations =
      some ⟨1, 0, .shared, storage xs, true⟩)
    (len : size = xs.length) (small : size < 9223372036854775808)
    (lr : l ≤ r) (bound : r ≤ size) :
    ∃ y t', execCoreCallTb {} i {} (x.apply s) (.sliceIndexRange .shared byte)
        [(refBytes, view xs),
         (.range SharedUse.usize, .range (UInt64.ofNat l) (UInt64.ofNat r))]
        [tag t, .none] refBytes [] =
        (.ok (slice l r) s.mem, tag t', y.apply s) ∧
      Valid s.mem y ∧ Extends x y ∧ y.known 1 t' := by
  subst size
  let ⟨y, z, start, borrow, validZ, active, fresh⟩ :=
    loans rules valid found known small lr bound
  let ⟨w, finish, validW, kept, keep⟩ :=
    SharedOption.endCall rules valid validZ found active
      (slice l r) (tag y.next)
  have result : execCoreCallOpWithMemOutcome s.mem
      (.sliceIndexRange .shared byte) [(refBytes, view xs),
        (.range SharedUse.usize, .range (UInt64.ofNat l) (UInt64.ofNat r))]
      refBytes = .ok (slice l r) s.mem := by
    rw [mem]
    exact subslice (m := entryMemoryWithCaller cm) lookup small lr bound
  refine ⟨w, y.next, ?_, validW, kept, keep 1 _ fresh⟩
  dsimp only [execCoreCallTb, refBytes, view, lookupLocalFacts]
    at start result borrow ⊢
  rw [start]
  dsimp only
  rw [show (y.apply s).mem = s.mem from rfl, result]
  dsimp only
  rw [show { y.apply s with mem := s.mem } = y.apply s from rfl, borrow]
  exact finish

theorem sliceGetRange (rules : Rules) (i : Nat) (valid : Valid s.mem x)
    (found : Found s.mem 1 size) (known : x.known 1 t)
    (mem : s.mem = entryMemoryWithCaller cm)
    (lookup : findAllocation 1 cm.allocations =
      some ⟨1, 0, .shared, storage xs, true⟩)
    (len : size = xs.length) (small : size < 9223372036854775808)
    (lr : l ≤ r) (bound : r ≤ size) :
    ∃ y t', execCoreCallTb {} i {} (x.apply s) (.sliceGetRange byte)
        [(refBytes, view xs),
         (.range SharedUse.usize, .range (UInt64.ofNat l) (UInt64.ofNat r))]
        [tag t, .none] ReadMir.ty_17 [] =
        (.ok (.adtVal 1 (.tuple [slice l r])) s.mem,
          .some (.seq [tag t']), y.apply s) ∧
      Valid s.mem y ∧ Extends x y ∧ y.known 1 t' := by
  subst size
  let ⟨y, z, start, borrow, validZ, active, fresh⟩ :=
    loans rules valid found known small lr bound
  let ⟨w, finish, validW, kept, keep⟩ :=
    SharedOption.endCall rules valid validZ found active
      (.adtVal 1 (.tuple [slice l r])) (.some (.seq [tag y.next]))
  have result : execSliceGetRange (y.apply s).mem byte [(refBytes, view xs),
        (.range SharedUse.usize, .range (UInt64.ofNat l) (UInt64.ofNat r))]
      ReadMir.ty_17 = .ok (.adtVal 1 (.tuple [slice l r])) s.mem := by
    change (match execSliceSubsliceOutcome s.mem .shared .shared byte base
        (UInt64.ofNat xs.length) (UInt64.ofNat l).toNat
        (UInt64.ofNat r).toNat with
      | .fault k => CoreCallOutcome.fault k
      | .panicked => .ok (.adtVal 0 (.tuple [])) s.mem
      | .ok v m => .ok (.adtVal 1 (.tuple [v])) m) = _
    rw [mem, subslice (m := entryMemoryWithCaller cm) lookup small lr bound]
  have wrapped := reborrowSome borrow
  refine ⟨w, y.next, ?_, validW, kept, keep 1 _ fresh⟩
  dsimp only [execCoreCallTb, refBytes, view, lookupLocalFacts]
    at start result ⊢
  rw [start]
  dsimp only
  rw [result]
  change tbEndTransientSliceCall x.frame
    (match tbReborrowVal (y.apply s) none .default_ false ReadMir.ty_17
        (.adtVal 1 (.tuple [slice l r])) (.some (.seq [tag x.next])) {} none []
      with
    | .error k => (.fault k, .none, y.apply s)
    | .ok (st, tv) => (.ok (.adtVal 1 (.tuple [slice l r])) st.mem, tv, st)) = _
  rw [wrapped]
  exact finish

end SharedGet
