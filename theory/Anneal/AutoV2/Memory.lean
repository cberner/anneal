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
public import Anneal.AutoV2.Lists

public section

/-!
# Memory evolution under safe code (`Anneal.AutoV2.Memory`)

A frame of safe code starts from a snapshot `B` of memory. While it runs, it
creates allocations of its own, and it may overwrite initialized integer bytes
that a `&mut` argument reaches. `MemExt W B m` states that `m` arose that way:
every allocation of `B` is still there, and its bytes changed only at positions
in the write set `W`, where the new byte is initialized.

`MemUpd` describes the effect of one allocation, store, or deallocation on a
single allocation.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Allocation lookup in a memory state. -/
@[expose] noncomputable def look (m : MemoryState) (aid : AllocId) :
    Option Allocation :=
  findAllocation aid m.allocations

/-- Positions of caller memory that a frame may overwrite. -/
abbrev WriteSet := AllocId → Nat → Prop

/-- Byte `i` of `bs` exists and is initialized. -/
@[expose] def InitAt (bs : List AllocByte) (i : Nat) : Prop :=
  ∃ b p, Trusted.MirSemantics.getElem? bs i = some (.init b p)

/-- `b` is `a` after overwriting some positions in `w` with initialized
bytes. -/
structure AllocEvolves (w : Nat → Prop) (a b : Allocation) : Prop where
  id : b.allocId = a.allocId
  align : b.alignLog2 = a.alignLog2
  mutab : b.mutability = a.mutability
  live : b.live = a.live
  len : b.bytes.length = a.bytes.length
  bytes : ∀ i, Trusted.MirSemantics.getElem? b.bytes i =
      Trusted.MirSemantics.getElem? a.bytes i ∨ (w i ∧ InitAt b.bytes i)

/-- `m` arose from `B`. -/
structure MemExt (W : WriteSet) (B m : MemoryState) : Prop where
  /-- Every allocation of `B` survives in `m`, changed only at positions in
  `W`. -/
  keep : ∀ aid a, look B aid = some a →
    ∃ b, look m aid = some b ∧ AllocEvolves (W aid) a b
  /-- The list of allocations never shrinks. -/
  size : B.allocations.length ≤ m.allocations.length

/-- Allocation identifiers are below the allocation counter, and every
allocation is small enough to be addressed. -/
@[expose] def MemWf (m : MemoryState) : Prop :=
  ∀ aid a, look m aid = some a →
    aid < m.nextAllocId ∧ a.bytes.length < isizeMaxBytes

/-- `m'` is `m` with allocation `aid` set to `a'`. -/
structure MemUpd (m : MemoryState) (aid : AllocId) (a' : Allocation)
    (m' : MemoryState) : Prop where
  next : m.nextAllocId ≤ m'.nextAllocId
  lt : aid < m'.nextAllocId
  same : look m' aid = some a'
  other : ∀ i, i ≠ aid → look m' i = look m i
  size : m.allocations.length ≤ m'.allocations.length

/-! ## Evolution of one allocation -/

theorem AllocEvolves.refl (w : Nat → Prop) (a : Allocation) :
    AllocEvolves w a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => .inl rfl⟩

theorem InitAt.congr {bs cs : List AllocByte} {i j : Nat}
    (h : Trusted.MirSemantics.getElem? cs j =
      Trusted.MirSemantics.getElem? bs i) (hb : InitAt bs i) : InitAt cs j := by
  exact match hb with
  | ⟨b, p, hp⟩ => by exact ⟨b, p, h.trans hp⟩

theorem AllocEvolves.trans {w : Nat → Prop} {a b c : Allocation}
    (h1 : AllocEvolves w a b) (h2 : AllocEvolves w b c) :
    AllocEvolves w a c := by
  refine ⟨h2.id.trans h1.id, h2.align.trans h1.align, h2.mutab.trans h1.mutab,
    h2.live.trans h1.live, h2.len.trans h1.len, fun i => ?_⟩
  induction h2.bytes i with
  | inr h => exact .inr h
  | inl he =>
    induction h1.bytes i with
    | inl he' => exact .inl (he.trans he')
    | inr h => exact .inr ⟨h.1, h.2.congr he⟩

/-- An initialized byte stays initialized. -/
theorem AllocEvolves.init {w : Nat → Prop} {a b : Allocation}
    (h : AllocEvolves w a b) {i : Nat} (hi : InitAt a.bytes i) :
    InitAt b.bytes i := by
  induction h.bytes i with
  | inl he => exact hi.congr he
  | inr h => exact h.2

/-! ## Evolution of memory -/

theorem MemExt.refl (W : WriteSet) (m : MemoryState) : MemExt W m m :=
  ⟨fun _ a h => ⟨a, h, .refl _ a⟩, Nat.le_refl _⟩

theorem MemExt.trans {W : WriteSet} {m1 m2 m3 : MemoryState}
    (h1 : MemExt W m1 m2) (h2 : MemExt W m2 m3) : MemExt W m1 m3 := by
  refine ⟨fun aid a ha => ?_, Nat.le_trans h1.size h2.size⟩
  exact match h1.keep aid a ha with
  | ⟨b, hb, hab⟩ => by
    exact match h2.keep aid b hb with
    | ⟨c, hc, hbc⟩ => by exact ⟨c, hc, hab.trans hbc⟩

/-- Updating an allocation that the snapshot does not know preserves the
snapshot relation. -/
theorem MemExt.upd {W : WriteSet} {B m m' : MemoryState} {aid : AllocId}
    {a' : Allocation} (h : MemExt W B m) (hu : MemUpd m aid a' m')
    (hNew : look B aid = none) : MemExt W B m' := by
  refine ⟨fun i a ha => ?_, Nat.le_trans h.size hu.size⟩
  exact match h.keep i a ha with
  | ⟨b, hb, hab⟩ => by
    refine ⟨b, ?_, hab⟩
    rw [hu.other i (fun he => by
      subst he
      rw [hNew] at ha
      injection ha)]
    exact hb

theorem MemWf.upd {m m' : MemoryState} {aid : AllocId} {a' : Allocation}
    (h : MemWf m) (hu : MemUpd m aid a' m')
    (hLen : a'.bytes.length < isizeMaxBytes) : MemWf m' := by
  intro i a hi
  cases Nat.decEq i aid with
  | isTrue he =>
    subst he
    rw [hu.same] at hi
    injection hi with hi
    subst hi
    exact ⟨hu.lt, hLen⟩
  | isFalse hne =>
    rw [hu.other i hne] at hi
    exact ⟨Nat.lt_of_lt_of_le (h i a hi).1 hu.next, (h i a hi).2⟩

/-! ## Allocation, store, deallocation -/

theorem findAllocation_cons (aid : AllocId) (x : Allocation)
    (xs : List Allocation) :
    findAllocation aid (x :: xs) =
      if Nat.beq x.allocId aid then some x else findAllocation aid xs := rfl

theorem findAllocation_append (aid : AllocId) (a : Allocation) :
    ∀ xs : List Allocation,
      findAllocation aid (xs ++ [a]) =
        match findAllocation aid xs with
        | some x => some x
        | none => if Nat.beq a.allocId aid then some a else none
  | [] => rfl
  | x :: xs => by
    change findAllocation aid (x :: (xs ++ [a])) = _
    rw [findAllocation_cons, findAllocation_cons,
      findAllocation_append aid a xs]
    cases Nat.beq x.allocId aid <;> rfl

/-- A lookup at or above the allocation counter finds nothing. -/
theorem MemWf.fresh {m : MemoryState} (h : MemWf m) {aid : AllocId}
    (hNew : m.nextAllocId ≤ aid) : look m aid = none := by
  cases hl : look m aid with
  | none => rfl
  | some a => exact absurd (h aid a hl).1 (Nat.not_lt.mpr hNew)

theorem le_length_append {α : Type} : ∀ xs ys : List α,
    xs.length ≤ (xs ++ ys).length
  | [], _ => Nat.zero_le _
  | _ :: xs, ys => Nat.succ_le_succ (le_length_append xs ys)

/-- The allocation created by `allocateStack`. -/
@[expose] noncomputable def freshStack (m : MemoryState) (lay : LayoutData) :
    Allocation :=
  { allocId := m.nextAllocId
    alignLog2 := lay.alignLog2
    mutability := .mut
    bytes := List.replicate lay.size .uninit
    live := true }

theorem allocateStack_upd {m : MemoryState} (h : MemWf m) (lay : LayoutData) :
    MemUpd m m.nextAllocId (freshStack m lay) (allocateStack m lay).1 := by
  refine ⟨Nat.le_succ _, Nat.lt_succ_self _, ?_, ?_, le_length_append _ _⟩
  · change findAllocation m.nextAllocId (m.allocations ++ [freshStack m lay]) =
      some (freshStack m lay)
    rw [findAllocation_append]
    have hf : findAllocation m.nextAllocId m.allocations = none :=
      h.fresh (Nat.le_refl _)
    rw [hf]
    change (if Nat.beq m.nextAllocId m.nextAllocId then _ else _) = _
    rw [nat_beq_refl]
    rfl
  · intro i hi
    change findAllocation i (m.allocations ++ [freshStack m lay]) =
      findAllocation i m.allocations
    rw [findAllocation_append]
    cases findAllocation i m.allocations with
    | some x => rfl
    | none =>
      change (if Nat.beq m.nextAllocId i then _ else _) = _
      cases hb : Nat.beq m.nextAllocId i with
      | false => rfl
      | true => exact absurd (nat_eq_of_beq hb).symm hi

/-- The allocation created by `allocRodataMemory`. -/
@[expose] noncomputable def freshRodata (m : MemoryState)
    (bytes : List AllocByte) (alignLog2 : Nat) : Allocation :=
  { allocId := m.nextAllocId
    bytes := bytes
    alignLog2 := alignLog2
    mutability := .shared
    live := true }

theorem allocRodataMemory_upd (m : MemoryState) (bytes : List AllocByte)
    (alignLog2 : Nat) :
    MemUpd m m.nextAllocId (freshRodata m bytes alignLog2)
      (allocRodataMemory m bytes alignLog2).1 := by
  refine ⟨Nat.le_succ _, Nat.lt_succ_self _, ?_, ?_, Nat.le_succ _⟩
  · change (if Nat.beq m.nextAllocId m.nextAllocId then
      some (freshRodata m bytes alignLog2) else _) = _
    rw [nat_beq_refl]
    rfl
  · intro i hi
    change (if Nat.beq m.nextAllocId i then _ else _) = _
    cases hb : Nat.beq m.nextAllocId i with
    | false => rfl
    | true => exact absurd (nat_eq_of_beq hb).symm hi

theorem findAllocation_id {aid : AllocId} :
    ∀ {xs : List Allocation} {a : Allocation},
      findAllocation aid xs = some a → a.allocId = aid
  | [], _, h => by injection h
  | x :: xs, a, h => by
    unfold findAllocation at h
    cases hb : Nat.beq x.allocId aid with
    | true =>
      rw [hb] at h
      injection h with h
      subst h
      exact nat_eq_of_beq hb
    | false =>
      rw [hb] at h
      exact findAllocation_id (xs := xs) h

theorem findAllocation_replace_same (a' : Allocation) :
    ∀ {xs : List Allocation} {a : Allocation},
      findAllocation a'.allocId xs = some a →
      findAllocation a'.allocId (replaceAllocation a' xs) = some a'
  | [], _, h => by injection h
  | x :: xs, a, h => by
    unfold findAllocation at h
    unfold replaceAllocation
    cases hb : Nat.beq x.allocId a'.allocId with
    | true =>
      change (if Nat.beq a'.allocId a'.allocId then some a' else _) = _
      rw [nat_beq_refl]
      rfl
    | false =>
      rw [hb] at h
      change (if Nat.beq x.allocId a'.allocId then some x
        else findAllocation a'.allocId (replaceAllocation a' xs)) = _
      rw [hb]
      exact findAllocation_replace_same a' (xs := xs) h

theorem findAllocation_replace_other (a' : Allocation) {i : AllocId}
    (hne : i ≠ a'.allocId) :
    ∀ xs : List Allocation,
      findAllocation i (replaceAllocation a' xs) = findAllocation i xs
  | [] => rfl
  | x :: xs => by
    unfold replaceAllocation
    cases hb : Nat.beq x.allocId a'.allocId with
    | true =>
      have hx : x.allocId = a'.allocId := nat_eq_of_beq hb
      change (if Nat.beq a'.allocId i then some a' else findAllocation i xs) =
        (if Nat.beq x.allocId i then some x else findAllocation i xs)
      rw [hx]
      cases hc : Nat.beq a'.allocId i with
      | false => rfl
      | true => exact absurd (nat_eq_of_beq hc).symm hne
    | false =>
      change (if Nat.beq x.allocId i then some x
          else findAllocation i (replaceAllocation a' xs)) =
        (if Nat.beq x.allocId i then some x else findAllocation i xs)
      rw [findAllocation_replace_other a' hne xs]

theorem replaceAllocation_length (a' : Allocation) :
    ∀ xs : List Allocation, (replaceAllocation a' xs).length = xs.length
  | [] => rfl
  | x :: xs => by
    unfold replaceAllocation
    cases Nat.beq x.allocId a'.allocId with
    | true => rfl
    | false => exact congrArg Nat.succ (replaceAllocation_length a' xs)

/-- Replacing a known allocation by one with the same identifier. -/
theorem replace_upd {m : MemoryState} {aid : AllocId} {a a' : Allocation}
    (hWf : MemWf m) (ha : look m aid = some a) (hId : a'.allocId = aid) :
    MemUpd m aid a'
      { m with allocations := replaceAllocation a' m.allocations } := by
  subst hId
  exact ⟨Nat.le_refl _, (hWf _ a ha).1, findAllocation_replace_same a' ha,
    fun i hi => findAllocation_replace_other a' hi m.allocations,
    Nat.le_of_eq (replaceAllocation_length a' m.allocations).symm⟩

/-- `a` with `bs` stored at `off`. -/
@[expose] noncomputable def splice (a : Allocation) (off : Nat)
    (bs : List AllocByte) : Allocation :=
  { a with
    bytes := a.bytes.take off ++ bs ++ a.bytes.drop (off + bs.length) }

/-- `writeBytes` succeeds on a live, mutable, aligned, in-bounds region. -/
theorem writeBytes_ok {m : MemoryState} {aid : AllocId} {a : Allocation}
    {off al : Nat} {bs : List AllocByte} (hWf : MemWf m)
    (ha : look m aid = some a) (hLive : a.live = true)
    (hMut : a.mutability = .mut) (hAl : isAligned a off al = true)
    (hIn : off + bs.length ≤ a.bytes.length) :
    ∃ m', writeBytes m ⟨aid, off⟩ al bs = .ok m' ∧
      (bs.length = 0 ∧ m' = m ∨ MemUpd m aid (splice a off bs) m') := by
  have hf : findAllocation aid m.allocations = some a := ha
  have hId : a.allocId = aid := findAllocation_id hf
  have hB : isInBounds a off bs.length = true := nat_ble_true hIn
  unfold writeBytes
  dsimp only
  rw [hf]
  change ∃ m', (if Nat.beq bs.length 0 then
      (if !isAligned a off al then Except.error FaultKind.undefined
        else Except.ok m)
    else if !a.live || !isInBounds a off bs.length || !isAligned a off al then
      Except.error FaultKind.undefined
    else match a.mutability with
      | .shared => Except.error FaultKind.undefined
      | .mut => Except.ok { m with
          allocations := replaceAllocation (splice a off bs)
            m.allocations }) = _ ∧ _
  rw [hAl, hLive, hB, hMut]
  cases hz : Nat.beq bs.length 0 with
  | true => exact ⟨m, rfl, .inl ⟨nat_eq_of_beq hz, rfl⟩⟩
  | false => exact ⟨_, rfl, .inr (replace_upd hWf ha hId)⟩

/-- `a` after its storage ended. -/
@[expose] noncomputable def dead (a : Allocation) : Allocation :=
  { a with live := false }

/-- `deallocateStack` succeeds on a live, mutable allocation. -/
theorem deallocateStack_ok {m : MemoryState} {aid : AllocId} {a : Allocation}
    (hWf : MemWf m) (ha : look m aid = some a) (hLive : a.live = true)
    (hMut : a.mutability = .mut) :
    ∃ m', deallocateStack m ⟨aid, 0⟩ = .ok m' ∧
      MemUpd m aid (dead a) m' := by
  have hf : findAllocation aid m.allocations = some a := ha
  have hId : a.allocId = aid := findAllocation_id hf
  unfold deallocateStack
  dsimp only
  rw [hf]
  change ∃ m', (if !a.live then Except.error FaultKind.undefined
    else match a.mutability with
      | .shared => Except.error FaultKind.undefined
      | .mut => Except.ok { m with
          allocations := replaceAllocation (dead a) m.allocations }) = _ ∧ _
  rw [hLive, hMut]
  exact ⟨_, rfl, replace_upd hWf ha hId⟩

end Anneal.AutoV2
