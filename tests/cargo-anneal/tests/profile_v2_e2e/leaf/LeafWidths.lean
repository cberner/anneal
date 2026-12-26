-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadTags
public import Anneal.MirWp.V2Memory.Core

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured


open Anneal.MirWp.V2Memory.Internal

theorem plainSplit (n : Nat) (bs : List AllocByte) (ok : tbBytesHaveNoProv bs = true) :
    tbBytesHaveNoProv (bs.take n) = true ∧ tbBytesHaveNoProv (bs.drop n) = true := by
  induction n generalizing bs with
  | zero => exact ⟨rfl,ok⟩
  | succ n ih =>
    cases bs with
    | nil => exact ⟨rfl,rfl⟩
    | cons b bs =>
      let valid := fun x : AllocByte => match x with
        | .init _ (some _) => false
        | _ => true
      change (valid b && tbBytesHaveNoProv bs) = true at ok
      let ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp ok
      let ⟨first,last⟩ := ih bs tail
      refine ⟨?_,last⟩
      change (valid b && tbBytesHaveNoProv (bs.take n)) = true
      rw [head,first]
      rfl

theorem widthData {bs : List AllocByte} {w : Nat}
    (decoded : decodeValV2 .little widthTy bs = .ok (some (optWidth (some w)))) :
    decodeValV2 .little uint (bs.drop 8) = .ok (some (usize w)) := by
  change (if !Nat.beq bs.length 16 then Except.error FaultKind.unsupported else
    match initBytes? (bs.take 8) with
    | none => .ok (none : Option Val)
    | some raw =>
      if Nat.beq (decodeUInt .little raw) 0 then .ok (some (.optionVal none))
      else if Nat.beq (decodeUInt .little raw) 1 then
        match decodeValV2 .little uint (bs.drop 8) with
        | .ok (some v) => .ok (some (.optionVal (some v)))
        | .ok none => .ok none
        | .error k => .error k
      else .ok none) = _ at decoded
  cases sized : Nat.beq bs.length 16 with
  | false => rw [sized] at decoded; cases decoded
  | true =>
    rw [sized, ite_bool_false (show (!true) = false from rfl)] at decoded
    cases tag : initBytes? (bs.take 8) with
    | none => rw [tag] at decoded; cases decoded
    | some raw =>
      rw [tag] at decoded
      dsimp only at decoded
      cases z : Nat.beq (decodeUInt .little raw) 0 with
      | true => rw [ite_bool_true z] at decoded; cases decoded
      | false =>
        rw [ite_bool_false z] at decoded
        cases one : Nat.beq (decodeUInt .little raw) 1 with
        | false => rw [ite_bool_false one] at decoded; cases decoded
        | true =>
          rw [ite_bool_true one] at decoded
          cases h : decodeValV2 .little uint (bs.drop 8) with
          | error _ => rw [h] at decoded; cases decoded
          | ok opt =>
            rw [h] at decoded
            cases opt with
            | none => cases decoded
            | some _ => cases decoded; rfl

theorem asWidth {m : MemoryState} {aid d extent : Nat} {off : UInt64} {w : Option Nat}
    (field : Field m aid off d 16 widthTy (optWidth w) extent) :
    Width m aid off d w extent := by
  let ⟨a,live,small,decoded,plain⟩ := field.backing
  refine ⟨field.fits,a,live,small,decoded,?_⟩
  let bs := a.bytes.drop (startByte off d)
  have ok : tbBytesHaveNoProv (bs.take 16) = true := by cases w <;> exact plain
  have clean := (plainSplit 8 _ ok).1
  rw [list_take_take_le _ _ _ (by decide)] at clean
  exact clean

theorem payloadWidth {m : MemoryState} {aid d w extent : Nat} {off : UInt64}
    (field : Field m aid off d 16 widthTy (optWidth (some w)) extent) :
    Field m aid off (d+1) 8 uint (usize w) extent := by
  let ⟨a,live,small,decoded,plain⟩ := field.backing
  have eq : startByte off d + 8 = startByte off (d+1) := by
    unfold startByte
    rw [Nat.mul_succ, Nat.add_assoc]
  refine ⟨rfl,?_,a,live,small,?_,?_⟩
  · rw [Nat.mul_succ, Nat.add_assoc]
    exact field.fits
  · have inner := widthData decoded
    rw [list_take_drop, list_drop_drop, eq] at inner
    exact inner
  · let bs := a.bytes.drop (startByte off d)
    have ok : tbBytesHaveNoProv (bs.take 16) = true := plain
    have clean := (plainSplit 8 _ ok).2
    unfold bs at clean
    rw [list_take_drop, list_drop_drop, eq] at clean
    exact clean

end Search
