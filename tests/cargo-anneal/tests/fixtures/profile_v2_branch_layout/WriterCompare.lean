-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import LeafState
import WriterEntry
import WriterSteps

namespace WriterCompare
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open WriterHeap LeafContext
open SharedUse (usize)
open WriterSteps (Reads)

abbrev refWord := MirTy.ref .shared usize
abbrev pairTy := MirTy.tuple [refWord, refWord]
abbrev addr (id : Nat) (off : UInt64) : PtrVal := ⟨some id, off, .isize⟩

-- In Drop, the `written` and `count` fields share the builder allocation.
-- Keep the byte facts independent of the heap as each retag adds a reader.
def WordAt (m : MemoryState) (id : Nat) (off : UInt64) (n : Nat) : Prop :=
  ∃ a, findAllocation id m.allocations = some a ∧ a.live = true ∧
    off.toNat + 8 ≤ a.bytes.length ∧ isAligned a off.toNat 3 = true ∧
    LeafRecord.Plain usize (word n) ((a.bytes.drop off.toNat).take 8)

variable {m : MemoryState} {s : StateTb} {d : Data} {x : Heap}
  {id n t i dst : Nat} {off : UInt64} {tys : List MirTy} {ls : Slots}
  {ts : TbTrace.Tags}

theorem WordAt.written (h : Ready d s) : WordAt s.mem 2 64 d.index :=
  ⟨_, h.found, rfl, Nat.le_of_eq h.stored.length.symm, rfl, h.stored.written⟩

theorem WordAt.count (h : Ready d s) : WordAt s.mem 2 48 d.count :=
  ⟨_, h.found, rfl, Nat.le_trans (show 56 ≤ 72 by decide)
    (Nat.le_of_eq h.stored.length.symm), rfl, h.stored.count⟩

theorem WordAt.spill
    (hit : findAllocation id m.allocations =
      some ⟨id, 3, .mut, LeafRecord.wordBytes n, true⟩)
    (bound : n < 2 ^ 64) : WordAt m id 0 n :=
  ⟨_, hit, rfl, Nat.le_refl 8, rfl, LeafRecord.wordField bound⟩

-- The assignment checks the decoded value separately from the read.
theorem WordAt.checked (h : WordAt m id off n) :
    checkValV2 (word n) usize = true := by
  let ⟨_, _, _, _, _, field⟩ := h
  have enc := field.encoded
  cases ok : checkValV2 (word n) usize with
  | true => rfl
  | false =>
    change (if !checkValV2 (word n) usize then
      Except.error FaultKind.unsupported
      else encodeVal profileV2TargetEndian usize (word n)) = _ at enc
    rw [ok] at enc
    cases enc

private theorem WordAt.valid (h : WordAt m id off n) :
    refValidInMemTb m .shared usize (.ptr (addr id off)) {} none [] =
      .ok () := by
  let ⟨a, hit, live, room, aligned, field⟩ := h
  have bounds : isInBounds a off.toNat 8 = true := Nat.ble_eq_true_of_le room
  change (match findAllocation id m.allocations with
    | none => Except.error FaultKind.undefined
    | some a =>
      if !a.live || !isInBounds a off.toNat 8 || !isAligned a off.toNat 3
      then .error .undefined
      else tbDecodeOwnedValid m false [id] usize
        ((a.bytes.drop off.toNat).take 8)) = _
  rw [hit]
  dsimp only
  rw [live, bounds, aligned, tbDecodeOwnedValid, field.decoded]
  rfl

private theorem WordAt.borrow (h : WordAt s.mem id off n)
    (ok : Valid s.mem x) (active : (x.path id).active t) :
    ∃ y, tbReborrowValCore [] [] none .default_ false (.ptr (addr id off))
        (x.apply s) refWord (tag t) {} none = .ok (y.apply s, tag x.next) ∧
      Valid s.mem y ∧ Preserves x y ∧ (y.path id).reader x.next ∧
      y.next = x.next + 1 := by
  let ⟨a, hit, live, room, _, _⟩ := h
  have found : SharedHeap.Found s.mem id a.bytes.length :=
    ⟨a, (CountRoots.miriFindAllocation_eq _ _).trans hit, live, rfl⟩
  let ⟨y, step, good, change⟩ :=
    fork (mode := .default_) (frame := none) (kind := .shared)
      (ptr := addr id off) (len := 8) rules ok found (.inl ⟨rfl, active⟩)
      (fun e => nomatch e) rfl room false rfl rfl rfl
  refine ⟨y, step, good, change.shared, ?_, change.next⟩
  rw [change.here]
  exact .inr rfl

variable {j k u : Nat} {pos : UInt64}

abbrev pair (p q : PtrVal) := Val.tuple [.ptr p, .ptr q]
abbrev pairTags (t u : Nat) := TbTagVal.seq [tag t, tag u]

private theorem retagPair {mid out : StateTb} {p q : PtrVal} {a b : Nat}
    (left : tbReborrowValCore [] [] none .default_ false (.ptr p) s
      refWord (tag t) {} none = .ok (mid, tag a))
    (right : tbReborrowValCore [] [] none .default_ false (.ptr q) mid
      refWord (tag u) {} none = .ok (out, tag b)) :
    tbReborrowVal s none .default_ false pairTy (pair p q)
      (pairTags t u) {} none [] [] = .ok (out, pairTags a b) := by
  change (match tbReborrowValList [] [] none .default_ false
      [.ptr p, .ptr q] s [refWord, refWord] [tag t, tag u] {} with
    | .error e => Except.error e
    | .ok (st, tags) => .ok (st, TbTagVal.seq tags)) = _
  simp only [tbReborrowValList, List.headD, List.tail, left, right]

-- At each assert_eq! site, rfl computes the slots and tags left by the
-- two moves. The aggregate then validates both references and issues two
-- new tags in operand order.
theorem aggregate (left : WordAt s.mem id off n) (right : WordAt s.mem j pos k)
    (ok : Valid s.mem x) (first : (x.path id).active t)
    (second : (x.path j).active u) :
    let p := addr id off
    let q := addr j pos
    ∃ z, Valid s.mem z ∧ Preserves x z ∧
      (z.path id).reader x.next ∧ (z.path j).reader (x.next + 1) ∧
      ∀ {dst : Nat} {tys : List MirTy} {ls ls' : Slots}
        {ts ts' : TbTrace.Tags} {ops : List Operand},
        evalArgOperandsTb tys ls ts (x.apply s) ops =
          .ok ([(refWord, .ptr p), (refWord, .ptr q)], [tag t, tag u],
            ls', ts', x.apply s) →
        evalRvalueTb {} (some dst) tys ls ts (x.apply s) pairTy
          (.aggregateTuple ops) [] =
          .ok (pair p q, pairTags x.next (x.next + 1), ls', ts',
            z.apply s) := by
  intro p q
  let ⟨y, a, vy, xy, fresh, next⟩ := left.borrow ok first
  let ⟨z, b, vz, yz, added, _⟩ := right.borrow vy (xy.keep second)
  rw [next] at b added
  refine ⟨z, vz, xy.trans yz, yz.reader _ _ fresh, added, ?_⟩
  intro dst tys ls ls' ts ts' ops moves
  have checked : refsValidInMemTb (x.apply s).mem pairTy (pair p q)
      {} none [] [] = .ok () := by
    change refsValidInMemTbList [] [] s.mem [.ptr p, .ptr q]
      [refWord, refWord] = _
    simp only [refsValidInMemTbList, refsValidInMemTbCore, p, q,
      left.valid, right.valid]
  have step : tbValidateAndRetagAggregate (x.apply s) pairTy (.tuple (argValues
      [(refWord, .ptr p), (refWord, .ptr q)])) (pairTags t u) {} none [] [] =
      .ok (pairTags x.next (x.next + 1), z.apply s) := by
    change tbValidateAndRetagAggregate (x.apply s) pairTy (pair p q)
      (pairTags t u) {} none [] [] = _
    unfold tbValidateAndRetagAggregate
    rw [checked, retagPair a b]
    rfl
  simp only [evalRvalueTb, moves, lookupLocalFacts, lookupPointeeSize, step]
  rfl

private theorem project {v : Val} {tv : TbTagVal}
    (ty : Trusted.MirSemantics.getElem? tys i = some pairTy)
    (val : Trusted.MirSemantics.getElem? ls i = some (slot v))
    (tags : Trusted.MirSemantics.getElem? ts i = some tv)
    (field : projectValFieldV2 pairTy v [.field j refWord] =
      .ok (refWord, .ptr (addr id off)))
    (source : tbProjectValField pairTy v tv [.field j refWord] = tag t) :
    readPlaceTb tys ls ts s false ⟨i, [.field j refWord]⟩ =
      .ok (refWord, some (.ptr (addr id off)), tag t, ls, ts, s) := by
  have value : readPlaceV2 tys ls s.mem false ⟨i, [.field j refWord]⟩ =
      .ok (refWord, some (.ptr (addr id off)), ls, s.mem) := by
    dsimp only [readPlaceV2]
    rw [ty, val]
    change (match projectValFieldV2 pairTy v [.field j refWord] with
      | .error e => Except.error e
      | .ok (ft, fv) => .ok (ft, some fv, ls, s.mem)) = _
    rw [field]
  dsimp only [readPlaceTb]
  rw [ty, val]
  dsimp only [slot, tbTouchIndexProjs, resolveIndexProjsV2, consResolvedProjV2]
  rw [ite_bool_false (b := false && false) rfl]
  dsimp only
  rw [value]
  dsimp only
  rw [val, tags, ← source]
  rfl

-- A .useRetag copy always validates the selected reference. Both captured
-- bodies request a new tag. Disabling retagging leaves the heap unchanged.
theorem useField {v : Val} {tv : TbTagVal}
    (h : WordAt m id off n) (ok : Valid m x) (active : (x.path id).active t)
    (ty : Trusted.MirSemantics.getElem? tys i = some pairTy)
    (val : Trusted.MirSemantics.getElem? ls i = some (slot v))
    (tags : Trusted.MirSemantics.getElem? ts i = some tv)
    (field : projectValFieldV2 pairTy v [.field j refWord] =
      .ok (refWord, .ptr (addr id off)))
    (source : tbProjectValField pairTy v tv [.field j refWord] = tag t)
    (retag : Bool := true) :
    Reads x m {retagSafeUse := retag} dst tys ls ts refWord
      (.useRetag (.copy ⟨i, [.field j refWord]⟩)) (.ptr (addr id off))
      (tag (if retag then x.next else t))
      (fun y => if retag then (y.path id).reader x.next else y = x) := by
  intro st mem
  subst m
  have copy := project (s := x.apply st) ty val tags field source
  have checked : refsValidInMemTb (x.apply st).mem refWord
      (.ptr (addr id off)) {} none [] [] = .ok () := h.valid
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [copy]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  rw [checked]
  cases retag with
  | false => exact ⟨x, rfl, ok, .refl _, rfl⟩
  | true =>
    let ⟨y, step, valid, more, fresh, _⟩ := h.borrow ok active
    have retagged : tbReborrowVal (x.apply st) none .default_ false refWord
        (.ptr (addr id off)) (tag t) {} none [] [] =
          .ok (y.apply st, tag x.next) := step
    refine ⟨y, ?_, valid, more, fresh⟩
    rw [retagged]
    rfl

-- The integer load must pass both the access check for its tag and the
-- provenance check for the same eight bytes that decoded to the word.
theorem deref (h : WordAt m id off n) (ok : Valid m x)
    (active : (x.path id).active t)
    (ty : Trusted.MirSemantics.getElem? tys i = some refWord)
    (val : Trusted.MirSemantics.getElem? ls i =
      some (slot (.ptr (addr id off))))
    (tv : Trusted.MirSemantics.getElem? ts i = some (tag t)) :
    Reads x m {} dst tys ls ts usize (.use (.copy ⟨i, [.deref]⟩))
      (word n) .none (fun _ => True) := by
  intro st mem
  subst m
  let ⟨a, hit, live, room, aligned, field⟩ := h
  have found : SharedHeap.Found st.mem id a.bytes.length :=
    ⟨a, (CountRoots.miriFindAllocation_eq _ _).trans hit, live, rfl⟩
  let ⟨y, access, good, more⟩ := WriterHeap.read (len := 8) (off := off.toNat)
    rules ok found active room
  have bytes := readBytes_ok_of_alloc (place := ⟨id, off.toNat⟩)
    (size := 8) hit live (Nat.ble_eq_true_of_le room) aligned
  have value : readPlaceV2 tys ls (x.apply st).mem false ⟨i, [.deref]⟩ =
      .ok (usize, some (word n), ls, st.mem) := by
    dsimp only [readPlaceV2]
    rw [ty, val]
    change (match loadIndirectV2 st.mem usize ⟨id, off.toNat⟩ with
      | .error e => Except.error e
      | .ok v => .ok (usize, v, ls, st.mem)) = _
    simp only [loadIndirectV2, show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl,
      bytes, field.decoded]
  have clean : tbCheckMemProvOk (y.apply st).mem id off.toNat 8 usize
      (word n) = true := by
    change tbCheckMemProvOk st.mem id off.toNat 8 usize (word n) = true
    rw [tbCheckMemProvOk, hit]
    exact field.clean
  have read : readPlaceTb tys ls ts (x.apply st) false ⟨i, [.deref]⟩ =
      .ok (usize, some (word n), .none, ls, ts, y.apply st) := by
    dsimp only [readPlaceTb]
    rw [ty, val, tv]
    simp only [readSlotValTb, tbTouchIndexProjs, resolveIndexProjsV2,
      tbCheckDowncastProjs, projsHaveDowncastV2, Bool.not_false,
      ite_prop_true True.intro, ite_bool_false (b := false) rfl, value, addr,
      List.isEmpty, Option.getD, tbExtractPtrTag?, tag, tbCommitMemRead,
      show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl, access, clean]
    rfl
  refine ⟨y, ?_, good, more, trivial⟩
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [read]
  rfl

end WriterCompare
