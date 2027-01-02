-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Captured
public import Anneal.MirWp.TbGetter
public import Anneal.MirWp.TbCore
public import Anneal.MirWp.TbCalls
public import Anneal.MirWp.TbTransient
public import Anneal.MirWp.Scalars
public import Anneal.MirSymExec.V2.Program.Arithmetic
public import Anneal.Redb.LeafHeader
public import Anneal.Redb.LeafKeys
public import Anneal.Redb.KeyOrder

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured
open Anneal.Redb.Retained

abbrev uint : MirTy := .int .isize false
abbrev pair : MirTy := .tuple [uint, .bool]
abbrev pairVal (i : Nat) (hit : Bool) := Val.tuple [usize i, .bool hit]
abbrev pairTag := TbTagVal.seq [.none, .none]
abbrev unit := live .unit

-- Both accessors skip debug_assert_eq! at run time. The captured frame
-- still has the panic destination (!) among the erased unit slots and
-- two uninitialized scalar copies at the end of the local list.
abbrev assertEqSlots : List LocalSlot :=
  [unit, unset, unit, unit, unit, unit, unit, unit]

abbrev assertEqCopies : List LocalSlot := [unset, unset]

abbrev bytes := MirTy.slice (.int .i8 false)
abbrev slice := MirTy.ref .shared bytes

theorem small {n : Nat} (h : n ≤ 65535) : checkValV2 (usize n) uint = true := by
  apply Anneal.MirSymExec.V2.ProgramExec.unsigned_ok
  rw [bv_toNat_ofNat_of_lt (Nat.lt_of_le_of_lt h (by decide))]
  exact Nat.lt_of_le_of_lt h (by decide)

theorem binary {d : Nat} {tys : List MirTy} {s : StateTb}
    {ls ls₁ ls₂ : List LocalSlot} {ts ts₁ ts₂ : List TbTagVal}
    {op : BinOp} {x y z : Val} {lhs rhs : Operand} {ty : MirTy}
    {vt : List VTableDesc}
    (ok : op = .lt ∨ op = .addWithOverflow)
    (left : evalPrimitiveOperandTb tys ls ts s lhs = .ok (x, ls₁, ts₁, s))
    (right : evalPrimitiveOperandTb tys ls₁ ts₁ s rhs = .ok (y, ls₂, ts₂, s))
    (compute : evalBinOp op x y = .ok z) :
    evalRvalueTb {} (some d) tys ls ts s ty (.binaryOp op lhs rhs) vt =
      .ok (z, .none, ls₂, ts₂, s) := by
  cases ok <;> subst op <;>
    (dsimp only [evalRvalueTb]
     rw [left]
     dsimp only
     rw [right]
     dsimp only
     rw [compute])

/-- A valid, shared Rust slice with the specified pointer-free contents. -/
structure View (s : StateTb) (v : Val) (t : TbTagVal) (xs : Bytes) : Prop where
  data : ∃ p len, v = .slicePtr p len ∧ PlainSlice s.mem (p,len) xs
  live : Shared s bytes v t
  check : checkValV2 v slice = true

variable {s u : StateTb} {v : Val} {t t' : TbTagVal} {xs : Bytes} {n : Nat}

theorem View.retag (h : View s v t xs) (mem : u.mem = s.mem) (live : Shared u bytes v t') :
    View u v t' xs := by
  refine ⟨?_, live, h.check⟩
  rw [mem]
  exact h.data

theorem View.keep (h : View s v t xs) (pres : Preserve s u) : View u v t xs :=
  h.retag pres.mem (h.live.keep pres)

theorem View.ref (h : View s v t xs) : Ref s bytes v t := by
  let ⟨p, len, shape, plain⟩ := h.data
  subst v
  exact ⟨h.live, plain.valid, h.check⟩

def Fits (n : Nat) := n < Nat.pow 2 64

theorem Fits.valid {n : Nat} (h : Fits n) : checkValV2 (usize n) uint = true := by
  apply Anneal.MirSymExec.V2.ProgramExec.unsigned_ok
  rw [bv_toNat_ofNat_of_lt (Nat.lt_trans h (by decide))]
  exact h

abbrev someWord (x : Nat) := Val.optionVal (some (usize x))
abbrev tagged := TbTagVal.some .none

theorem Fits.option {n : Nat} (h : Fits n) : checkValV2 (someWord n) (.option uint) = true :=
  h.valid

theorem View.size {s : StateTb} {v : Val} {t : TbTagVal} {raw : Bytes}
    (view : View s v t raw) : Fits raw.length := by
  let ⟨_, n, _, data⟩ := view.data
  rw [← data.size]
  exact u64_toNat_lt n

variable {s : StateTb} {xs ys : Bytes} {p : PtrVal} {len : UInt64} {t : TbTagVal}

theorem byte_range (h : Shared s bytes (.slicePtr p len) t) : Range s p t len.toNat := by
  cases h with
  | slice size range =>
    change some (len.toNat * 1) = _ at size
    rw [Nat.mul_one] at size
    cases size
    exact range

abbrev advance (p : PtrVal) (x : Nat) :=
  PtrVal.mk p.allocId (UInt64.ofNat (p.offsetBytes.toNat + x)) p.width

abbrev portion (p : PtrVal) (x y : Nat) :=
  Val.slicePtr (advance p x) (UInt64.ofNat (y-x))

abbrev byte := MirTy.int .i8 false
abbrev halfOpen (x y : Nat) := Val.range (UInt64.ofNat x) (UInt64.ofNat y)

open Anneal.MirWp.V2Memory.Internal in
theorem decodeByte (x : UInt8) :
    decodeValV2 .little byte [.init x none] = .ok (some (byteValue x)) ∧
    checkValV2 (byteValue x) byte = true := by
  let b := BitVec.ofNat 128 x.toNat
  have fit : b.toNat < intWidthModulus .i8 := by
    unfold b
    rw [bv_toNat_ofNat_of_lt (Nat.lt_trans (u8_toNat_lt x)
      (by decide : Nat.pow 2 8 < Nat.pow 2 128))]
    exact u8_toNat_lt x
  refine ⟨?_, checkVal_scalar_of_toNat_lt fit⟩
  change decodeVal .little (.int .i8 false) [.init x none] = _
  unfold decodeVal
  dsimp only [layoutOfTy]
  rw [ite_bool_false (show (!Nat.beq ([AllocByte.init x none].length) (intLayout .i8).size) = false from rfl),
    ite_bool_false (show Nat.beq (intLayout .i8).size 0 = false from rfl),
    show initBytes? [.init x none] = some [x] from rfl]
  dsimp only [evalConstLit]
  rw [show decodeUInt .little [x] = x.toNat from Nat.add_zero _]
  have same : (b != b) = false := by
    change (!(b == b)) = false
    rw [beq_self_eq_true]
    rfl
  rw [truncateBits_of_toNat_lt fit, ite_bool_false same]
  rfl

private theorem init_map (bs : Bytes) (x n : Nat) :
    (((bs.map (fun b => AllocByte.init b none)).drop x).take n) =
      ((bs.drop x).take n).map (fun b => AllocByte.init b none) := by
  induction x generalizing bs with
  | zero =>
    induction n generalizing bs with
    | zero => rfl
    | succ n ih =>
      cases bs with
      | nil => rfl
      | cons b bs => exact congrArg (List.cons (.init b none)) (ih bs)
  | succ x ih =>
    cases bs with
    | nil => cases n <;> rfl
    | cons _ bs => exact ih bs

variable {p : PtrVal} {len : UInt64} {s : StateTb} {tv : TbTagVal} {raw : Bytes}
  {x y : Nat}

theorem slice_size {a b : Nat} (h : b ≤ raw.length) :
    ((raw.drop a).take (b - a)).length = b - a := by
  have take (xs : Bytes) (i : Nat) (hi : i ≤ xs.length) : (xs.take i).length = i := by
    induction i generalizing xs with
    | zero => rfl
    | succ i ih =>
      cases xs with
      | nil => cases hi
      | cons x xs => exact congrArg Nat.succ (ih xs (Nat.le_of_succ_le_succ hi))
  have drop (xs : Bytes) (i : Nat) : (xs.drop i).length = xs.length - i := by
    induction i generalizing xs with
    | zero => rfl
    | succ i ih =>
      cases xs with
      | nil => exact (Nat.zero_sub _).symm
      | cons x xs => exact (ih xs).trans (Nat.succ_sub_succ_eq_sub _ _).symm
  apply take
  rw [drop]
  exact Nat.sub_le_sub_right h _

/-- Only the allocation backing the borrowed slice is accessed. -/
def LimitedAt (m : MemoryState) (p : PtrVal) : Prop :=
  ∀ aid a, p.allocId = some aid → findAllocation aid m.allocations = some a → Fits a.bytes.length

private theorem within {m : MemoryState} (limited : LimitedAt m p)
    (plain : PlainSlice m (p,len) raw) (le : x ≤ len.toNat) :
    Fits (p.offsetBytes.toNat + x) := by
  let ⟨_, _, empty, backed⟩ :=
    sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem plain.valid)
  cases e : p.allocId with
  | none =>
    have small : x ≤ 0 := Nat.le_trans le (Nat.le_of_eq (empty e).2)
    rw [Nat.eq_zero_of_le_zero small]
    exact u64_toNat_lt _
  | some id =>
    let ⟨a, found, _, bound, _⟩ := backed id e
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left le _) bound) (limited id a e found)

private theorem range_shift (h : Range s p tv len.toNat) (inside : x + (y-x) ≤ len.toNat)
    (fits : Fits (p.offsetBytes.toNat + x)) :
    Range s (advance p x) tv (y-x) := by
  generalize e : len.toNat = n at h inside
  cases h with
  | empty none =>
    have zero : y-x = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) inside)
    rw [zero]
    exact .empty none
  | backed alloc parent tag find bound =>
    refine .backed alloc parent tag find ?_
    change (UInt64.ofNat (p.offsetBytes.toNat+x)).toNat + (y-x) ≤ _
    rw [toNat_uint64_ofNat_lt fits, Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left inside _) bound

theorem View.subslice_at (h : View s (.slicePtr p len) tv raw) (limit : LimitedAt s.mem p)
    (le : x ≤ y) (bound : y ≤ raw.length) :
    View s (portion p x y) tv ((raw.drop x).take (y-x)) := by
  let ⟨_, _, shape, plain⟩ := h.data
  cases shape
  have small : y ≤ len.toNat := Nat.le_trans bound (Nat.le_of_eq plain.size.symm)
  have inside : x+(y-x) ≤ len.toNat := by rw [Nat.add_sub_of_le le]; exact small
  have fit := within limit plain (Nat.le_trans le small)
  have lenFit := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le y x) small) (u64_toNat_lt _)
  have sub := sliceFromRawPartsCheck_u8_to_subslice x (y-x) (fun h => h)
    (sliceCheck_of_refValidInMem plain.valid) inside fit
  have size : tbPointeeSize bytes (some (UInt64.ofNat (y-x)).toNat) none = some (y-x) := by
    change some ((UInt64.ofNat (y-x)).toNat * 1) = _
    rw [Nat.mul_one, toNat_uint64_ofNat_lt lenFit]
  refine ⟨⟨advance p x, UInt64.ofNat (y-x), rfl, refValidInMem_of_sliceCheck sub, ?_, ?_⟩,
    .slice size (range_shift (byte_range h.live) inside fit), h.check⟩
  · change (UInt64.ofNat (y-x)).toNat = _
    rw [toNat_uint64_ofNat_lt lenFit]
    exact (slice_size bound).symm
  · intro aid a alloc found
    change ((a.bytes.drop (UInt64.ofNat (p.offsetBytes.toNat+x)).toNat).take
      (UInt64.ofNat (y-x)).toNat) = _
    rw [toNat_uint64_ofNat_lt fit, toNat_uint64_ofNat_lt lenFit]
    rw [← SharedBorrow.subfield (bs := a.bytes) (base := p.offsetBytes.toNat) inside]
    rw [plain.contents aid a alloc found]
    exact init_map raw x (y-x)

abbrev indexOp := CoreCallOp.sliceIndexRange .shared byte

theorem index_memory {m : MemoryState} (plain : PlainSlice m (p,len) raw)
    (le : x ≤ y) (bound : y ≤ raw.length) :
    execCoreCallOpWithMemOutcome m indexOp
      [(slice, .slicePtr p len), (.range uint, halfOpen x y)] slice =
        .ok (portion p x y) m := by
  have fit := Nat.le_trans bound (Nat.le_of_eq plain.size.symm)
  have small := Nat.lt_of_le_of_lt fit (u64_toNat_lt _)
  have left := Nat.lt_of_le_of_lt le small
  have shift := ptrAddInMem_u8_of_sliceCheck x (sliceCheck_of_refValidInMem plain.valid)
    (Nat.le_trans le fit)
  change execSliceSubsliceOutcome m .shared .shared byte p len (UInt64.ofNat x).toNat
    (UInt64.ofNat y).toNat = _
  rw [toNat_uint64_ofNat_lt left, toNat_uint64_ofNat_lt small]
  unfold execSliceSubsliceOutcome
  rw [ite_bool_false (show (!(isSizedNoRefV2Ty byte ||
      (isSharedRecord byte && Mutability.beq .shared .shared &&
        Mutability.beq .shared .shared))) = false from rfl),
    ite_bool_false (show (Mutability.beq .shared .shared && Mutability.beq .shared .mut) =
      false from rfl)]
  have valid : refValidInMem m .shared bytes (.slicePtr p len) = .ok () := plain.valid
  unfold bytes at valid
  rw [valid]
  dsimp only
  rw [nat_ble_true le, nat_ble_true fit, ite_bool_false (show (!true || !true) = false from rfl),
    show layoutOfTyV2 byte = some ⟨1,0⟩ from rfl]
  dsimp only
  rw [shift]

theorem use_slice {s : StateTb} {v : Val} {t : TbTagVal} {raw : Bytes}
    {tys : List MirTy} {ls : List LocalSlot} {ts : List TbTagVal} {op : Operand}
    (view : View s v t raw) (dst : Nat)
    (operand : evalOperandToSlotTb tys ls ts s op = .ok (slice,some v,t,ls,ts,s)) :
    ∃ u w, evalRvalueTb {} (some dst) tys ls ts s slice (.useRetag op) [] =
      .ok (v,w,ls,ts,u) ∧ Stable s u ∧ View u v w raw := by
  let ⟨u,w,share,keep,fresh⟩ := view.live.share
  have ok : refsValidInMemTb s.mem slice v (lookupLocalFacts dst [])
      (lookupPointeeSize dst []) [] [] = .ok () := view.ref.valid
  refine ⟨u,w,?_,keep,view.retag keep.mem fresh⟩
  dsimp only [evalRvalueTb]
  rw [operand]
  dsimp only
  rw [ok]
  dsimp only
  have step : tbReborrowVal s none .default_ false slice v t (lookupLocalFacts dst [])
      (lookupPointeeSize dst []) [] [] = .ok (u,w) := share
  rw [step]
  rfl

end Search

namespace Search
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp.SharedBorrow Captured

variable {p : Program} {s t u : StateTb}

theorem Steps.follow (reach : Steps p s t) {o : TerminalOut}
    (run : ∃ n, Run p {} o t n)
    (fixed : programChoicesExactV2 p = true := by rfl) :
    ∃ n, Run p {} o s n := by
  induction reach with
  | refl => exact run
  | tail _ step ih =>
    let ⟨n, r⟩ := run
    exact ih ⟨n + 1, .step
      ((TbChoice.step_iff (TbChoice.fixed_of_exact fixed _)).mp step) r⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured
open Anneal.Redb.Retained

def order (ord : KeyOrder) (query key : Bytes) : OrderingVal :=
  if ord.lt query key then .less else if ord.lt key query then .greater else .equal

abbrev midpointOp := CoreCallOp.numMidpoint .isize false

theorem midpointResult (st : StateTb) {lo hi : Nat} (running : lo < hi) (fit : hi ≤ 65535) :
    execCoreCallTb {} 11 {} st midpointOp [(uint, usize lo), (uint, usize hi)]
      [.none, .none] uint [] =
      (.ok (usize (Nat.div (lo + hi) 2)) st.mem, .none, st) := by
  change (match execCoreCallWithMemOutcome st.mem (.numMidpoint .isize false)
      [(.int .isize false, usize lo), (.int .isize false, usize hi)]
      (.int .isize false) with
    | .fault k => (CoreCallOutcome.fault k, TbTagVal.none, st)
    | .panicked => (.panicked, .none, st)
    | .ok v m => (.ok v m, .none, {st with mem := m})) = _
  rw [exec_midpoint st.mem running fit]

variable {s : StateTb} {xs ys : Bytes} {x y : TbTagVal}

theorem compareValid {l r : Val} (a : View s l x xs) (b : View s r y ys) :
    Valid s.mem [(slice,l),(slice,r)] [slice,slice] [l,r] := by
  let ⟨p, n, hx, first⟩ := a.data
  let ⟨q, m, hy, second⟩ := b.data
  subst l r
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change (checkValV2 (.slicePtr p n) slice && (checkValV2 (.slicePtr q m) slice && true)) = true
    rw [a.check, b.check]
    rfl
  · have ok : refsValidInMemTb s.mem slice (.slicePtr p n) (lookupLocalFacts 1 [])
        (lookupPointeeSize 1 []) [] [] = .ok () := first.valid
    have yes : refsValidInMemTb s.mem slice (.slicePtr q m) (lookupLocalFacts (1+1) [])
        (lookupPointeeSize (1+1) []) [] [] = .ok () := second.valid
    dsimp only [entryRefsValidTb, tbRefsValidList]
    rw [ok, yes]
    rfl
  all_goals
    cases p with
    | mk pid _ _ =>
      cases q with
      | mk qid _ _ => cases pid <;> cases qid <;> rfl

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {a b : Nat}

theorem Fits.bits (h : Fits a) : (BitVec.ofNat 128 a).toNat = a :=
  bv_toNat_ofNat_of_lt (Nat.lt_trans h (by decide))

theorem Fits.encoded (h : Fits a) : (BitVec.ofNat 128 a).toNat < intWidthModulus .isize := by
  rw [h.bits]
  exact h

theorem Fits.pair (h : Fits a) :
    checkValV2 (pairVal a false) Search.pair = true := by
  change (checkValV2 (usize a) uint && true) = true
  rw [h.valid]
  rfl

theorem Fits.add (left : Fits a) (right : Fits b) (h : Fits (a + b)) :
    evalBinOp .addWithOverflow (usize a) (usize b) = .ok (pairVal (a + b) false) := by
  have bound : a + b < intWidthModulus .isize := h
  rw [evalBinOp_addWithOverflow_unsigned_eq .isize left.encoded right.encoded, left.bits,
    right.bits, nat_mod_eq_of_lt bound, decide_eq_false (Nat.not_le_of_lt bound)]

theorem Fits.mul (left : Fits a) (right : Fits b) (h : Fits (a * b)) :
    evalBinOp .mulWithOverflow (usize a) (usize b) = .ok (pairVal (a * b) false) := by
  have bound : a * b < intWidthModulus .isize := h
  rw [evalBinOp_mulWithOverflow_unsigned_eq .isize left.encoded right.encoded, left.bits,
    right.bits, nat_mod_eq_of_lt bound, decide_eq_false (Nat.not_le_of_lt bound)]

theorem sizeOp {d : Nat} {tys : List MirTy} {s : StateTb}
    {ls ls₁ ls₂ : List LocalSlot} {ts ts₁ ts₂ : List TbTagVal}
    {op : BinOp} {x y z : Val} {lhs rhs : Operand} {ty : MirTy}
    {vt : List VTableDesc}
    (ok : op = .mulWithOverflow ∨ op = .subWithOverflow ∨ op = .ge)
    (left : evalPrimitiveOperandTb tys ls ts s lhs = .ok (x, ls₁, ts₁, s))
    (right : evalPrimitiveOperandTb tys ls₁ ts₁ s rhs = .ok (y, ls₂, ts₂, s))
    (compute : evalBinOp op x y = .ok z) :
    evalRvalueTb {} (some d) tys ls ts s ty (.binaryOp op lhs rhs) vt =
      .ok (z, .none, ls₂, ts₂, s) := by
  cases ok <;> first | subst op | (rename_i oo; cases oo <;> subst op)
  all_goals
    (dsimp only [evalRvalueTb]
     rw [left]
     dsimp only
     rw [right]
     dsimp only
     rw [compute])

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {i n : Nat}

theorem Fits.succ_nonzero (h : Fits (i+1)) :
    evalBinOp .eq (usize (i+1)) (usize 0) = .ok (.bool false) := by
  have z : Fits 0 := Nat.zero_lt_succ _
  rw [(evalBinOp_cmp_eq .isize false _ _).1, decodeScalar_unsigned_of_lt h.encoded,
    decodeScalar_unsigned_of_lt z.encoded, h.bits, z.bits]
  rfl

theorem Fits.ge_false (x : Fits i) (y : Fits n) (lt : i < n) :
    evalBinOp .ge (usize i) (usize n) = .ok (.bool false) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.2.2.2, decodeScalar_unsigned_of_lt x.encoded,
    decodeScalar_unsigned_of_lt y.encoded, x.bits, y.bits,
    decide_eq_false (fun ge => Nat.not_le_of_lt lt ((int_ofNat_le_iff n i).mp ge))]

theorem Fits.pred (h : Fits (i+1)) :
    evalBinOp .subWithOverflow (usize (i+1)) (usize 1) = .ok (pairVal i false) := by
  have one : Fits 1 := by unfold Fits; decide
  have small : i < intWidthModulus .isize := Nat.lt_trans (Nat.lt_succ_self _) h
  have pos : ¬i + 1 < 1 := Nat.not_lt_of_le (Nat.succ_le_succ (Nat.zero_le _))
  have exactSub : i+1+(intWidthModulus .isize-1) = i + intWidthModulus .isize := by
    rw [Nat.add_assoc, show 1+(intWidthModulus .isize-1) = intWidthModulus .isize from rfl]
  rw [evalBinOp_subWithOverflow_unsigned_eq .isize h.encoded one.encoded, h.bits, one.bits,
    exactSub, nat_add_mod_self_right, nat_mod_eq_of_lt small, decide_eq_false pos]

theorem Fits.someResult (h : Fits i) {tys : List MirTy} {s : StateTb}
    {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {op : Operand}
    (operand : evalRvalueTb {} (some 0) tys ls ts s (.option uint)
      (.aggregateOption 1 uint (some op)) [] =
      if !true || !checkValV2 (usize i) uint then Except.error FaultKind.unsupported
      else .ok (someWord i, tagged, ls', ts', s)) :
    evalRvalueTb {} (some 0) tys ls ts s (.option uint)
      (.aggregateOption 1 uint (some op)) [] = .ok (someWord i, tagged, ls', ts', s) := by
  rw [operand, h.valid]
  rfl

theorem equal_op {d : Nat} {tys : List MirTy} {s : StateTb}
    {ls ls₁ ls₂ : List LocalSlot} {ts ts₁ ts₂ : List TbTagVal}
    {x y z : Val} {lhs rhs : Operand} {ty : MirTy}
    (left : evalPrimitiveOperandTb tys ls ts s lhs = .ok (x, ls₁, ts₁, s))
    (right : evalPrimitiveOperandTb tys ls₁ ts₁ s rhs = .ok (y, ls₂, ts₂, s))
    (compute : evalBinOp .eq x y = .ok z) :
    evalRvalueTb {} (some d) tys ls ts s ty (.binaryOp .eq lhs rhs) [] =
      .ok (z, .none, ls₂, ts₂, s) := by
  dsimp only [evalRvalueTb]
  rw [left]
  dsimp only
  rw [right]
  dsimp only
  rw [compute]

end Search
