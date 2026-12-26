-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteSpec
import Anneal.MirWp
import Anneal.MirSymExec.V2.Program.Reclaim
import Anneal.MirSymExec.V2.MemLawsBytes
import Init.Data.List.TakeDrop
import Init.Data.UInt.Lemmas

namespace Write
open Trusted.MirAst Trusted.MirSemantics Spec PageInput
open Anneal.MirWp Anneal.InitLemmas
open Anneal.MirSymExec.V2 Anneal.MirSymExec.V2.ProgramExec

-- Writes preserve the caller's allocation order. A spill into a fresh
-- stack slot can follow them without changing the caller's visible bytes.
def Same (cm after : CallerMemory) : Prop :=
  validCallerMemory after = true ∧
    allocIdsOf after.allocations = allocIdsOf cm.allocations

theorem Same.trans {orig cm after : CallerMemory}
    (h : Same orig cm) (h' : Same cm after) : Same orig after :=
  ⟨h'.1, h'.2.trans h.2⟩

noncomputable def heap (orig cm : CallerMemory) : MemoryState :=
  { entryMemoryWithCaller orig with allocations := cm.allocations }

theorem Same.fresh {cm after : CallerMemory} (h : Same cm after) :
    Fresh (heap cm after) := by
  intro a ha
  have member := mem_allocIdsOf (l := after.allocations) ha
  rw [h.2] at member
  let ⟨b, hb, eq⟩ := mem_allocIdsOf_inv member
  rw [← eq]
  exact entry_allocId_lt cm b hb

private theorem snapshot (m : MemoryState) :
    ∀ (xs ys : List Allocation), allocIdsOf ys = allocIdsOf xs →
    (∀ a, a ∈ ys → findAllocation a.allocId m.allocations = some a) →
    extractCallerAllocations m xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, eq, _ => by cases eq
  | _ :: _, [], eq, _ => by cases eq
  | a :: xs, b :: ys, eq, get => by
    let ⟨id, rest⟩ := List.cons.inj eq
    change (findAllocation a.allocId m.allocations).getD a ::
      extractCallerAllocations m xs = b :: ys
    rw [← id, get b (.head _), snapshot m xs ys rest
      (fun c h => get c (.tail _ h))]
    rfl

theorem Same.extract {cm after : CallerMemory} (h : Same cm after)
    {m : MemoryState} {more : List Allocation}
    (alloc : m.allocations = after.allocations ++ more) :
    extractCallerMemory cm m = after := by
  have get := findAllocation_in_allocIdsValid [] after.allocations []
    (fun _ h => by cases h) (fun _ h => by cases h) h.1
  unfold extractCallerMemory
  rw [snapshot m _ _ h.2 (fun a ha => by
    rw [alloc, findAllocation_append_left (xs := after.allocations) (get a ha)])]

theorem Same.abort {cm after : CallerMemory} (h : Same cm after) :
    extractCallerMemory cm (heap cm after) = after :=
  h.extract (List.append_nil after.allocations).symm

theorem Same.finish {cm after : CallerMemory} (h : Same cm after)
    {m : MemoryState} {extra : Allocation} (ls : List LocalSlot)
    (alloc : m.allocations = after.allocations ++ [extra])
    (dead : extra.live = false) : extractReturnMemoryV2 cm m ls = after := by
  refine (extractReturnMemoryV2_of_sub_or_dead ls ?_).trans (h.extract alloc)
  intro a ha
  rw [alloc] at ha
  cases List.mem_append.mp ha with
  | inl caller => exact Or.inl (h.2 ▸ mem_allocIdsOf caller)
  | inr last =>
    rw [List.mem_singleton.mp last]
    exact Or.inr dead

-- Replacing the bytes of a known allocation leaves its structural
-- validity intact, including the allocation size and alignment limits.
private theorem change_bytes {id : AllocId} {a : Allocation} {bs : List AllocByte}
    (size : bs.length = a.bytes.length) :
    ∀ {xs : List Allocation}, findAllocation id xs = some a →
    let ys := replaceAllocation { a with bytes := bs } xs
    allocIdsOf ys = allocIdsOf xs ∧
      (∀ seen, allocIdsValid seen ys = allocIdsValid seen xs) ∧
      (∀ more, replaceAllocation { a with bytes := bs } (xs ++ more) =
        ys ++ more)
  | [], h => by cases h
  | x :: xs, h => by
    have ha := findAllocation_allocId_eq h
    change (if Nat.beq x.allocId id then some x
      else findAllocation id xs) = some a at h
    have test : Nat.beq x.allocId { a with bytes := bs : Allocation }.allocId =
        Nat.beq x.allocId id := congrArg _ ha
    cases eq : Nat.beq x.allocId id with
    | true =>
      have matchId := test.trans eq
      rw [ite_bool_true eq] at h
      cases h
      dsimp only
      rw [replaceAllocation_cons_eq matchId]
      refine ⟨rfl, ?_, fun more => replaceAllocation_cons_eq matchId⟩
      intro seen
      rw [allocIdsValid, allocIdsValid]
      dsimp only
      rw [size]
    | false =>
      have different := test.trans eq
      rw [ite_bool_false eq] at h
      let ⟨ids, ok, tail⟩ := change_bytes size h
      dsimp only
      rw [replaceAllocation_cons_ne different]
      refine ⟨congrArg (x.allocId :: ·) ids, ?_, ?_⟩
      · intro seen
        rw [allocIdsValid, allocIdsValid, ok]
      · intro more
        rw [List.cons_append, replaceAllocation_cons_ne different, tail]
        rfl

abbrev byteTy := MirTy.int .i8 false
abbrev mutTy := MirTy.ref .mut (.slice byteTy)
abbrev sharedTy := MirTy.ref .shared (.slice byteTy)
abbrev pairTy := MirTy.array byteTy 2
abbrev sizeTy := MirTy.int .isize false
abbrev widthTy := MirTy.option sizeTy
abbrev valid (m : MemoryState) (p : PtrVal) (n : UInt64) :=
  refValidInMem m .mut (.slice byteTy) (.slicePtr p n) = .ok ()

private theorem split_take (i j : Nat) (xs : List AllocByte) :
    xs.take (i + j) = xs.take i ++ (xs.drop i).take j := by
  induction i generalizing xs with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    cases xs with
    | nil => rw [List.take_nil, List.take_nil, List.drop_nil, List.take_nil]; rfl
    | cons x xs =>
      rw [Nat.succ_add, List.take_succ_cons, List.take_succ_cons,
        List.drop_succ_cons, ih]
      rfl

private theorem init_join {ys : List AllocByte} :
    ∀ {xs : List AllocByte} {k : Nat}, isSliceAllInit xs = true →
    isSliceAllInit (ys.take (k - xs.length)) = true →
    isSliceAllInit ((xs ++ ys).take k) = true
  | [], _, _, hi => hi
  | _ :: _, 0, _, _ => rfl
  | .uninit :: _, _ + 1, h, _ => by cases h
  | .init x p :: xs, k + 1, h, hi => by
    rw [List.length_cons, Nat.succ_sub_succ_eq_sub] at hi
    exact init_join (xs := xs) (k := k) h hi

private theorem storage_init (xs : Bytes) : isSliceAllInit (storage xs) = true := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem put_bytes {xs : List AllocByte} {off len i : Nat} {data : Bytes}
    (room : off + len ≤ xs.length) (fits : i + data.length ≤ len)
    (init : isSliceAllInit ((xs.drop off).take len) = true) :
    let ys := xs.take (off + i) ++ storage data ++
      xs.drop (off + i + data.length)
    ys.length = xs.length ∧ isSliceAllInit ((ys.drop off).take len) = true := by
  have ends : off + i + data.length ≤ xs.length := by
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left fits _) room
  have front := Nat.le_trans (Nat.le_add_right (off + i) data.length) ends
  have start := Nat.le_trans (Nat.le_add_right off len) room
  have enough := Nat.le_trans (Nat.le_add_right i data.length) fits
  have saved : (storage data).length = data.length := List.length_map _
  dsimp only
  constructor
  · rw [List.length_append, List.length_append, List.length_take,
      Nat.min_eq_left front, saved, List.length_drop, Nat.add_sub_of_le ends]
  · rw [split_take, List.append_assoc, List.append_assoc,
      List.drop_left' (show (xs.take off).length = off from
        List.length_take.trans (Nat.min_eq_left start))]
    apply init_join
    · have h := isSliceAllInit_take i _ init
      rw [List.take_take, Nat.min_eq_left enough] at h
      exact h
    rw [list_drop_take_len off i xs front]
    apply init_join (storage_init _)
    rw [saved, Nat.sub_sub, Nat.add_assoc, ← List.drop_drop,
      List.take_drop, Nat.add_sub_of_le fits]
    exact isSliceAllInit_drop _ _ init

theorem valid_of_find {m : MemoryState} {p : PtrVal} {n : UInt64}
    {id : AllocId} {a : Allocation} (hid : p.allocId = some id)
    (found : findAllocation id m.allocations = some a)
    (live : a.live = true) (mutable : a.mutability = .mut)
    (small : n.toNat < isizeMaxBytes)
    (room : p.offsetBytes.toNat + n.toNat ≤ a.bytes.length)
    (init : isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take n.toNat) =
      true) : valid m p n := by
  have ok : isInBounds a p.offsetBytes.toNat n.toNat = true :=
    Nat.ble_eq_true_of_le room
  have raw : sliceRefRawCheck m true 1 0 p n = .ok (some a) := by
    unfold sliceRefRawCheck
    dsimp only
    rw [Nat.mul_one, nat_blt_true small, hid]
    dsimp only
    rw [found]
    dsimp only
    rw [live, ok, isAligned_zero, mutable]
    rw [show (!Mutability.beq .mut .mut) = false from rfl, Bool.and_false]
    rfl
  apply refValidInMem_of_sliceCheck (v := .slicePtr p n)
  change sliceFromRawPartsCheck m true 1 0 p n = _
  unfold sliceFromRawPartsCheck
  rw [raw]
  dsimp only
  rw [Nat.mul_one, init]
  rfl

-- The memory theorem covers a page starting anywhere in an allocation.
-- In particular the two count bytes can be copied from a stack temporary
-- that did not exist when the mutable page was borrowed.
structure Written (orig before after : CallerMemory) (p : PtrVal) (n : UInt64)
    (id : AllocId) (i : Nat) (xs : Bytes) : Prop where
  alloc : p.allocId = some id
  effect : put before p i xs = some after
  same : Same orig after
  validAfter : valid (heap orig after) p n
  write : ∀ (m : MemoryState) (more : List Allocation),
    m.allocations = before.allocations ++ more →
    writeBytes m ⟨id, p.offsetBytes.toNat + i⟩ 0 (storage xs) =
      .ok { m with allocations := after.allocations ++ more }

theorem write_in_page {orig before : CallerMemory} {p : PtrVal} {n : UInt64}
    {i : Nat} {xs : Bytes} (hc : Same orig before)
    (hv : valid (heap orig before) p n)
    (pos : 0 < xs.length) (room : i + xs.length ≤ n.toNat) :
    ∃ id after, Written orig before after p n id i xs := by
  have len := Nat.lt_of_lt_of_le pos (Nat.le_trans (Nat.le_add_left _ i) room)
  let ⟨_, small, empty, full⟩ :=
    sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem hv)
  cases aid : p.allocId with
  | none =>
    rw [(empty aid).2] at len
    exact False.elim (Nat.lt_irrefl _ len)
  | some id =>
    let ⟨a, get, live, bound, mutable, init⟩ := full id aid
    have found : findAllocation id before.allocations = some a := get
    have ident := findAllocation_allocId_eq found
    let offset := p.offsetBytes.toNat + i
    let bs := a.bytes.take offset ++ storage xs ++
      a.bytes.drop (offset + xs.length)
    let b := { a with bytes := bs }
    let after : CallerMemory := ⟨replaceAllocation b before.allocations⟩
    let ⟨size, init'⟩ := put_bytes bound room init
    let ⟨ids, ok, ext⟩ := change_bytes size found
    have current : findAllocation b.allocId before.allocations = some a := by
      change findAllocation a.allocId before.allocations = some a
      rw [ident, found]
    have updated : findAllocation id after.allocations = some b := by
      rw [← ident]
      exact findAllocation_replaceAllocation_same _ a b current
    refine ⟨id, after, aid, ?_, hc.trans ⟨(ok []).trans hc.1, ids⟩, ?_, ?_⟩
    · unfold put
      rw [aid]
      dsimp only [Bind.bind, Option.bind]
      rw [found]
      rfl
    · exact valid_of_find aid updated live (mutable rfl len) small
        (Nat.le_trans bound (Nat.le_of_eq size.symm)) init'
    · intro m more alloc
      have lookup : findAllocation id m.allocations = some a := by
        rw [alloc, findAllocation_append_left found]
      have fits : offset + (storage xs).length ≤ a.bytes.length := by
        dsimp only [offset, storage]
        rw [List.length_map, Nat.add_assoc]
        exact Nat.le_trans (Nat.add_le_add_left room _) bound
      have length : (storage xs).length = xs.length := List.length_map _
      have nonempty : Nat.beq (storage xs).length 0 = false := by
        rw [length]
        cases eq : Nat.beq xs.length 0 with
        | false => rfl
        | true => exact False.elim (Nat.ne_of_gt pos (Nat.eq_of_beq_eq_true eq))
      rw [writeBytes_nonempty_ok_of_alloc nonempty lookup live
        (mutable rfl len) (Nat.ble_eq_true_of_le fits) (isAligned_zero a _)]
      dsimp only
      rw [length, alloc, ext]

theorem Written.direct {cm before after : CallerMemory} {p : PtrVal}
    {n : UInt64} {id i : Nat} {xs : Bytes}
    (hw : Written cm before after p n id i xs) :
    writeBytes (heap cm before) ⟨id, p.offsetBytes.toNat + i⟩ 0 (storage xs) =
      .ok (heap cm after) := by
  have e := hw.write (heap cm before) [] (List.append_nil _).symm
  rw [List.append_nil] at e
  exact e

end Write
