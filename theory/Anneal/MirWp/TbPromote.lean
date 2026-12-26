-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.V2Memory.Refs
public import Anneal.InitLemmas
public import Anneal.MirWp.TbStack

@[expose] public section

namespace Anneal.MirWp.Promotion
open Anneal.MirWp.ReadState
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas

/-- The stack slot allocated when taking the address of an immediate local. -/
abbrev slot (m : MemoryState) : MemPlace := ⟨m.nextAllocId,0⟩

abbrev stored (id : Nat) (lay : LayoutData) (bs : List AllocByte) : Allocation :=
  ⟨id,lay.alignLog2,.mut,bs,true⟩

def extend (m : MemoryState) (lay : LayoutData) (bs : List AllocByte) : MemoryState :=
  { m with
    nextAllocId := m.nextAllocId + 1
    allocations := m.allocations ++ [stored m.nextAllocId lay bs] }

private theorem fill {id : Nat} {xs : List Allocation} (lay : LayoutData) (before after : List AllocByte)
    (free : findAllocation id xs = none) :
    replaceAllocation (stored id lay after) (xs ++ [stored id lay before]) =
      xs ++ [stored id lay after] := by
  induction xs with
  | nil =>
    change (if Nat.beq id id then [stored id lay after] else _) = _
    rw [nat_beq_refl]
    rfl
  | cons a xs ih =>
    rw [findAllocation] at free
    cases eq : Nat.beq a.allocId id with
    | true => rw [eq] at free; cases free
    | false =>
      rw [eq] at free
      change replaceAllocation _ (a :: _) = _
      rw [replaceAllocation]
      change (if Nat.beq a.allocId id then _ else _) = _
      rw [eq]
      exact congrArg (List.cons a) (ih free)

private theorem blank_size (n : Nat) :
    (List.replicate n AllocByte.uninit).length = n ∧
    (List.replicate n AllocByte.uninit).drop n = [] := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ⟨congrArg Nat.succ ih.1,ih.2⟩

variable {m : MemoryState} {lay : LayoutData} {bs : List AllocByte}

theorem write_stack (free : findAllocation m.nextAllocId m.allocations = none)
    (find : findAllocation m.nextAllocId (allocateStack m lay).1.allocations =
      some (stored m.nextAllocId lay (List.replicate lay.size .uninit)))
    (size : bs.length = lay.size) (positive : 0 < lay.size) :
    writeBytes (allocateStack m lay).1 (slot m) lay.alignLog2 bs = .ok (extend m lay bs) := by
  let before := List.replicate lay.size AllocByte.uninit
  let a := stored m.nextAllocId lay before
  have pos : Nat.beq bs.length 0 = false := by
    rw [size]
    cases eq : Nat.beq lay.size 0 with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true eq] at positive; cases positive
  have bound : isInBounds a 0 bs.length = true := by
    change Nat.ble (0 + bs.length) before.length = true
    rw [Nat.zero_add,size,(blank_size _).1]
    exact Nat.ble_eq_true_of_le (Nat.le_refl _)
  have aligned : isAligned a 0 lay.alignLog2 = true := by
    change (Nat.ble lay.alignLog2 lay.alignLog2 && Nat.beq (Nat.mod 0 _) 0) = true
    rw [Nat.ble_eq_true_of_le (Nat.le_refl _),nat_zero_mod]
    rfl
  rw [writeBytes_nonempty_ok_of_alloc (place := slot m) pos find rfl rfl bound aligned]
  have out : before.take 0 ++ bs ++ before.drop (0 + bs.length) = bs := by
    rw [Nat.zero_add,size,(blank_size _).2]
    exact List.append_nil bs
  change Except.ok { (allocateStack m lay).1 with
    allocations :=
      replaceAllocation (stored m.nextAllocId lay (before.take 0 ++ bs ++ before.drop (0+bs.length)))
        (m.allocations ++ [stored m.nextAllocId lay before]) } = _
  rw [out,fill lay before bs free]
  rfl

variable {s : StateTb} {ty : MirTy} {v : Val} {t : TbTagVal}

/-- A promoted argument or local after its initializing write, including
the tags of any pointers in the stored value. -/
noncomputable def packed (s : StateTb) (lay : LayoutData) (ty : MirTy)
    (v : Val) (t : TbTagVal) (bs : List AllocByte) :=
  { reserve s lay with
    mem := extend s.mem lay bs
    memTags := tbRecordValTags s.mem.nextAllocId 0 ty v t
      (tbClearMemTagsRange s.mem.nextAllocId 0 lay.size s.memTags) }

theorem store (free : findAllocation s.mem.nextAllocId s.mem.allocations = none)
    (layout : layoutOfTyV2 ty = some lay) (encode : encodeValV2 .little ty v = .ok bs)
    (size : bs.length = lay.size) (pos : 0 < lay.size) (t : TbTagVal) :
    storeIndirectTb (reserve s lay) ty (slot s.mem) (some s.nextTag) v t =
      .ok (packed s lay ty v t bs) := by
  have write : storeIndirectV2 (reserve s lay).mem ty (slot s.mem) v =
      .ok (extend s.mem lay bs) := by
    rw [storeIndirectV2,layout]
    change (match encodeValV2 .little ty v with
      | .error k => Except.error k
      | .ok bytes => writeBytes (allocateStack s.mem lay).1 (slot s.mem) lay.alignLog2 bytes) = _
    rw [encode]
    exact write_stack free (reserve_find s lay free) size pos
  rw [storeIndirectTb,layout]
  dsimp only [slot]
  rw [reserve_write]
  dsimp only
  rw [write]
  rfl

theorem promote (free : findAllocation s.mem.nextAllocId s.mem.allocations = none)
    (layout : layoutOfTyV2 ty = some lay) (encode : encodeValV2 .little ty v = .ok bs)
    (size : bs.length = lay.size) (pos : 0 < lay.size)
    {tys : List MirTy} {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} {i : Nat}
    (typ : Trusted.MirSemantics.getElem? tys i = some ty)
    (live : Trusted.MirSemantics.getElem? ls i = some (.immediate (some v)))
    (tag : Trusted.MirSemantics.getElem? ts i = some t)
    (slots : Trusted.MirSemantics.setElem? ls i (.indirect (slot s.mem)) = some ls')
    (tags : Trusted.MirSemantics.setElem? ts i .none = some ts') :
    promoteLocalToMemoryTb tys ls ts s i =
      .ok (ty,slot s.mem,ls',ts',packed s lay ty v t bs) := by
  rw [promoteLocalToMemoryTb,typ,live]
  dsimp only
  rw [layout]
  dsimp only
  rw [tag]
  have init := store free layout encode size pos t
  change (match storeIndirectTb (reserve s lay) ty (slot s.mem) (some s.nextTag) v t with
    | .error k => Except.error k
    | .ok u =>
      match Trusted.MirSemantics.setElem? ls i (.indirect (slot s.mem)),
          Trusted.MirSemantics.setElem? ts i .none with
      | some l,some r => .ok (ty,slot s.mem,l,r,u)
      | _,_ => .error .unsupported) = _
  rw [init]
  dsimp only
  rw [slots,tags]

end Anneal.MirWp.Promotion
