-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CountReceiver
import WidthRead
import CountSteps
import CountLoad
import SharedArith
import SharedRules
import SharedOption
import SharedFrame

namespace ReadRecord
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec
open PageInput SharedHeap SharedFrame TbTrace SharedUse SharedSteps
open SharedRules ReadMir

abbrev addr := Count.ptr
abbrev objAlloc (bs : List AllocByte) : Allocation :=
  ⟨2, 3, .shared, bs, true⟩

structure Conditions (m : MemoryState) (c : Config) (n : Nat) : Prop where
  record : ∃ bs, findAllocation 2 m.allocations = some (objAlloc bs) ∧
    bs.length = 56 ∧
    decodeValV2 profileV2TargetEndian usize ((bs.drop 48).take 8) =
      .ok (some (word n))
  key : Width m 0 56 c.keyWidth.isNone
  value : Width m 16 56 c.valueWidth.isNone
  count : n < 65536
  clean : tbCheckMemProvOk m 2 48 8 usize (word n) = true

variable {m : MemoryState} {x : Loans} {t n k : Nat} {c : Config}
  {tys : List MirTy} {xs : Slots} {ts : TbTrace.Tags}

theorem Conditions.small (h : Conditions m c n) :
    n < 18446744073709551616 := Nat.lt_trans h.count (by decide)

theorem isNone {off : Nat} {answer : Bool} (valid : Valid m x)
    (w : Width m off 56 answer) (known : x.known 2 t) (i : Nat) :
    Calls x m {} i {} (.optionIsNone usize) [(refOpt, .ptr (ptr off))]
      [tag t] .bool (.bool answer) .none := by
  intro st he
  subst m
  exact SharedOption.optionIsNone shared st x valid 2 56 t w.found known
    (ptr off) rfl w.room {} i _ w.clean w.exec

private theorem room {bs : List AllocByte} (len : bs.length = 56) :
    isInBounds (objAlloc bs) 0 56 = true := by
  dsimp only [isInBounds, objAlloc]
  rw [len]
  rfl

theorem project {j off : Nat} {answer : Bool}
    (h : Conditions m c n) (valid : Valid m x) (known : x.known 2 t)
    (w : Width m off 56 answer)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? xs 1 = some (slot (.ptr addr)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t))
    (proj : projectMemoryLayoutV2 ty_2 [.field j opt] = .ok (opt, off))
    (aligned : pathIsUnderAlignedV2 (.ref .shared ty_2)
      [.deref, .field j opt] = false) :
    Reads x m {} k tys xs ts refOpt (.ref .shared ⟨1, [.deref, .field j opt]⟩)
      (.ptr (ptr off)) (tag x.next) (fun y => y.known 2 x.next) := by
  let ⟨bs, find, len, _⟩ := h.record
  exact widthRef (align := 3) shared valid known w find rfl (room len) rfl
    ty val tv rfl rfl proj aligned

theorem readCount (h : Conditions m c n) (valid : Valid m x)
    (known : x.known 2 t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? xs 1 = some (slot (.ptr addr)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x m {} k tys xs ts usize (.use (.copy ⟨1, [.deref, .field 3 usize]⟩))
      (word n) .none (fun _ => True) := by
  intro st he
  subst m
  let ⟨bs, find, len, decoded⟩ := h.record
  let ⟨y, access, frame, next, valid', grows⟩ :=
    shared.read _ _ valid 2 56 h.key.found t 48 8 known (by decide)
  have get := CountLoad.projectedRead (p := addr) ty val rfl find rfl
    (room len) rfl (by decide) decoded
  have read := CountSteps.read_field (st := x.apply st) (p := addr)
    ty val tv rfl get h.clean access
  refine ⟨y, ?_, valid', grows, trivial⟩
  unfold evalRvalueTb
  dsimp only [evalOperandToSlotTb]
  rw [read]
  dsimp only [Loans.apply]
  rw [frame, next]
  rfl

theorem conditions {page : Bytes} {bs : List AllocByte}
    (hk : fits c.keyWidth) (hv : fits c.valueWidth) (bound : n < 65536)
    (record : CountReceiver.Fields page c.keyWidth c.valueWidth n bs)
    (clean : Count.Clean (Count.receiver page bs).callerMem addr) :
    Conditions (entryMemoryWithCaller (Count.receiver page bs).callerMem)
      c n := by
  have found : Found
      (entryMemoryWithCaller (Count.receiver page bs).callerMem) 2 56 :=
    ⟨objAlloc bs, rfl, rfl, record.length⟩
  let ⟨kg, kc, kr⟩ :=
    WidthRead.isNone page bs record.length _ hk 0 (.inl rfl) record.key
  let ⟨vg, vc, vr⟩ :=
    WidthRead.isNone page bs record.length _ hv 16 (.inr rfl) record.value
  exact ⟨⟨bs, rfl, record.length, record.count⟩,
    ⟨found, by decide, kg, kc, kr⟩, ⟨found, by decide, vg, vc, vr⟩, bound,
    clean 2 (objAlloc bs) rfl rfl⟩

end ReadRecord
