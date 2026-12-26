-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RootBits

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed
open Anneal.MirWp.ReadState

abbrev octet : MirTy := .int .i8 false
abbrev octets : MirTy := .array octet 8
abbrev array (xs : Bytes) : Val := .array (xs.map byteValue)
abbrev wide : MirTy := .int .i64 false
abbrev short : MirTy := .int .i32 false
private theorem array_ok (xs : Bytes) :
    (xs.map byteValue).length = xs.length ∧
    checkValUniformV2 (fun v => checkValV2 v octet) (xs.map byteValue) = true := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have ok : checkValV2 (byteValue x) octet = true := field_valid (w := .i8) (u8_toNat_lt x)
    exact ⟨congrArg Nat.succ ih.1, by
      dsimp only [List.map, checkValUniformV2]
      rw [ok,ih.2]
      rfl⟩

theorem valid_input {xs : Bytes} (size : xs.length = 8) :
    checkValV2 (array xs) octets = true := by
  change (Nat.beq (xs.map byteValue).length 8 &&
    checkValUniformV2 (fun v => checkValV2 v octet) (xs.map byteValue)) = true
  rw [(array_ok xs).1, (array_ok xs).2, size]
  rfl

noncomputable abbrev wire (x : Nat) := array (leBytesOfNat 8 x)

theorem wire_ok (x : Nat) : checkValV2 (wire x) octets = true :=
  valid_input (xs := leBytesOfNat 8 x) rfl

theorem extend {w : IntWidth} {x : Nat} (hx : Fits w x) (large : Long x) :
    evalIntToIntCast (field w x) wide = .ok (long x) := by
  unfold long field wide
  rw [evalIntToIntCast_unsigned,bounded hx,nat_mod_eq_of_lt hx,nat_mod_eq_of_lt large]

theorem widen (s : StateTb) (d : Nat) {w : IntWidth} {x : Nat} (hw : w = .i32 ∨ w = .i8)
    (hx : Fits w x) (large : Long x) :
    execCoreCallTb {} d {} s (.intFrom w false .i64 false)
      [(.int w false,field w x)] [.none] wide [] = (.ok (long x) s.mem,.none,s) := by
  change (match execCoreCallOpWithMemOutcome s.mem (.intFrom w false .i64 false)
      [(.int w false,field w x)] wide with
    | .fault k => (CoreCallOutcome.fault k, TbTagVal.none, s)
    | .panicked => (.panicked, .none, s)
    | .ok v m => (.ok v m, .none, {s with mem := m})) = _
  have read : execCoreCallOpWithMemOutcome s.mem (.intFrom w false .i64 false)
      [(.int w false,field w x)] wide = .ok (long x) s.mem := by
    change (match execIntFrom w false .i64 false [(.int w false,field w x)] wide with
      | .ok v => CoreCallOutcome.ok v s.mem
      | .error k => .fault k) = _
    have cast : execIntFrom w false .i64 false [(.int w false,field w x)] wide =
        .ok (long x) := by
      cases hw <;> subst w <;> exact extend hx large
    rw [cast]
  rw [read]

theorem as_bytes {x : Nat} (h : Long x) :
    execIntToBytes .little .i64 false [(wide,long x)] octets = .ok (wire x) := by
  let sv : ScalarVal := ⟨.i64,false,BitVec.ofNat 128 x⟩
  have wf : sv.wf = true := by
    change (truncateBits .i64 (BitVec.ofNat 128 x) == BitVec.ofNat 128 x) = true
    rw [truncateBits_of_toNat_lt (fits h),beq_self_eq_true]
  change (if !sv.wf then Except.error FaultKind.unsupported else
    Except.ok (wire (BitVec.ofNat 128 x).toNat)) = _
  rw [wf,bounded h]
  rfl

theorem serialize (s : StateTb) {x : Nat} (h : Long x) :
    execCoreCallTb {} 0 {} s (.intToLeBytes .i64 false)
      [(wide,long x)] [.none] octets [] = (.ok (wire x) s.mem,.none,s) := by
  change (match execCoreCallOpWithMemOutcome s.mem (.intToLeBytes .i64 false)
      [(wide,long x)] octets with
    | .fault k => (CoreCallOutcome.fault k, TbTagVal.none, s)
    | .panicked => (.panicked, .none, s)
    | .ok v m => (.ok v m, .none, {s with mem := m})) = _
  have read : execCoreCallOpWithMemOutcome s.mem (.intToLeBytes .i64 false)
      [(wide,long x)] octets = .ok (wire x) s.mem := by
    change (match execIntToBytes .little .i64 false [(wide,long x)] octets with
      | .ok v => CoreCallOutcome.ok v s.mem
      | .error k => .fault k) = _
    rw [as_bytes h]
  rw [read]

end Branch
