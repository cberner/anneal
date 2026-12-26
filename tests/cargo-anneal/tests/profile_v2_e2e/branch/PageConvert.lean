-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PageArithmetic
public import Anneal.MirSymExec.V2.Program.Conversion

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured
open Anneal.MirSymExec.V2.ProgramExec

abbrev octet : MirTy := .int .i8 false
abbrev octets : MirTy := .array octet 8
abbrev array (xs : Bytes) : Val := .array (xs.map byteValue)
abbrev wide : MirTy := .int .i64 false
abbrev short : MirTy := .int .i32 false
abbrev checkedIndex (n : Nat) : Val := .adtVal 0 (.tuple [field .i32 (pgIndex n)])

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

theorem from_bytes (s : StateTb) {xs : Bytes} (size : xs.length = 8) :
    execCoreCallTb {} 2 {} s (.intFromLeBytes .i64 false)
      [(octets,array xs)] [inputTag] wide [] = (.ok (word xs) s.mem,.none,s) := by
  change (match execCoreCallOpWithMemOutcome s.mem (.intFromLeBytes .i64 false)
      [(octets,array xs)] wide with
    | .fault k => (CoreCallOutcome.fault k, TbTagVal.none, s)
    | .panicked => (.panicked, .none, s)
    | .ok v m => (.ok v m, .none, {s with mem := m})) = _
  have read : execCoreCallOpWithMemOutcome s.mem (.intFromLeBytes .i64 false)
      [(octets,array xs)] wide = .ok (word xs) s.mem := by
    change (match execIntFromBytes .little .i64 false
        [(.array (.int .i8 false) 8, .array (xs.map byteValue))] (.int .i64 false) with
      | .ok v => CoreCallOutcome.ok v s.mem
      | .error k => .fault k) = _
    rw [exec_from_le size]
  rw [read]

theorem valid_narrow (n : Nat) : checkValV2 (checkedIndex n) pageTry = true := by
  change (checkValV2 (field .i32 (pgIndex n)) short && true) = true
  rw [field_valid (index_ok n)]
  rfl

theorem to_index (s : StateTb) (n : Nat) :
    execCoreCallTb {} 10 {} s (.intTryFrom .i64 false .i32 false)
      [(wide,long (pgIndex n))] [.none] pageTry [] = (.ok (checkedIndex n) s.mem,.none,s) := by
  change (match execCoreCallOpWithMemOutcome s.mem (.intTryFrom .i64 false .i32 false)
      [(wide,long (pgIndex n))] pageTry with
    | .fault k => (CoreCallOutcome.fault k, TbTagVal.none, s)
    | .panicked => (.panicked, .none, s)
    | .ok v m => (.ok v m, .none, {s with mem := m})) = _
  have small : (BitVec.ofNat 128 (pgIndex n)).toNat < intWidthModulus .i32 :=
    fits (index_ok n)
  have ok : execCoreCallOpWithMemOutcome s.mem (.intTryFrom .i64 false .i32 false)
      [(wide,long (pgIndex n))] pageTry = .ok (checkedIndex n) s.mem := by
    refine (try_unsigned (fits (masked_ok n)) rfl rfl rfl (decide_eq_true small)).trans ?_
    rw [bounded (masked_ok n)]
    dsimp only [narrowResult, scalarResult]
    rw [Nat.mod_eq_of_lt (index_ok n)]
    rfl
  rw [ok]

theorem unwrap_index (s : StateTb) (n : Nat) :
    execCoreCallTb {} 9 {} s (.resultUnwrap short pageErr)
      [(pageTry,checkedIndex n)] [.none] short [] = (.ok (field .i32 (pgIndex n)) s.mem,.none,s) := by
  change (match execCoreCallOpWithMemOutcome s.mem (.resultUnwrap short pageErr)
      [(pageTry,checkedIndex n)] short with
    | .fault k => (CoreCallOutcome.fault k, TbTagVal.none, s)
    | .panicked => (.panicked, .none, s)
    | .ok v m => (.ok v m, .none, {s with mem := m})) = _
  have ok : execCoreCallOpWithMemOutcome s.mem (.resultUnwrap short pageErr)
      [(pageTry,checkedIndex n)] short =
      (if !checkValV2 (field .i32 (pgIndex n)) short || !refsValidInMem s.mem short
          (field .i32 (pgIndex n)) then CoreCallOutcome.fault .undefined
       else .ok (field .i32 (pgIndex n)) s.mem) := rfl
  rw [ok, field_valid (index_ok n)]
  rfl

end Branch
