-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Tree
public import Anneal.MirWp.V2ReturnMem

public section

/-!
# Shared references to immediate locals

A symbolic caller's allocation list is unknown. Looking up the newly
appended allocation by reduction would inspect that entire list. Instead
use freshness to prove the lookup, store and subsequent read once. Keep the
actual bytes and allocation ID in the state, including after a return.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

@[expose] def Fresh (m : MemoryState) : Prop :=
  ∀ a, a ∈ m.allocations → a.allocId < m.nextAllocId

theorem fresh_entry (cm : CallerMemory) : Fresh (entryMemoryWithCaller cm) :=
  entry_allocId_lt cm

/-- The typed spill must be nonempty and round-trip through the target's
codec. In particular an encoding failure gives no witness. -/
@[expose] def RoundTrip (ty : MirTy) (v : Val) (l : LayoutData) : Prop :=
  layoutOfTyV2 ty = some l ∧ Nat.beq l.size 0 = false ∧
    ∃ bs, encodeValV2 profileV2TargetEndian ty v = .ok bs ∧
      bs.length = l.size ∧
      decodeValV2 profileV2TargetEndian ty bs = .ok (some v)

@[expose] noncomputable def stored (ty : MirTy) (v : Val) : List AllocByte :=
  match encodeValV2 profileV2TargetEndian ty v with
  | .error _ => []
  | .ok bs => bs

theorem RoundTrip.bytes {ty : MirTy} {v : Val} {l : LayoutData}
    (h : RoundTrip ty v l) :
    encodeValV2 profileV2TargetEndian ty v = .ok (stored ty v) ∧
    (stored ty v).length = l.size ∧
    decodeValV2 profileV2TargetEndian ty (stored ty v) = .ok (some v) := by
  let ⟨bs, he, hl, hd⟩ := h.2.2
  unfold stored
  rw [he]
  exact ⟨rfl, hl, hd⟩

@[expose] def stackAlloc (m : MemoryState) (l : LayoutData)
    (bytes : List AllocByte) (live : Bool) : Allocation :=
  ⟨m.nextAllocId, l.alignLog2, .mut, bytes, live⟩

@[expose] def extend (m : MemoryState) (l : LayoutData)
    (bytes : List AllocByte) (live : Bool) : MemoryState :=
  ⟨m.nextAllocId + 1, m.allocations ++ [stackAlloc m l bytes live],
    m.exposedAllocs⟩

@[expose] noncomputable def spill (m : MemoryState) (ty : MirTy) (v : Val)
    (l : LayoutData) : MemoryState :=
  extend m l (stored ty v) true

@[expose] def address (m : MemoryState) : MemPlace := ⟨m.nextAllocId, 0⟩

@[expose] def pointer (m : MemoryState) : PtrVal :=
  ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩

theorem fresh_extend {m : MemoryState} (h : Fresh m)
    (l : LayoutData) (bytes : List AllocByte) (live : Bool) :
    Fresh (extend m l bytes live) :=
  allocId_lt_append_single h rfl

theorem find_extend {m : MemoryState} (h : Fresh m)
    (l : LayoutData) (bytes : List AllocByte) (live : Bool) :
    findAllocation m.nextAllocId (extend m l bytes live).allocations =
      some (stackAlloc m l bytes live) :=
  findAllocation_append_single_fresh (x := stackAlloc m l bytes live)
    (fun a ha => Nat.ne_of_lt (h a ha))

theorem replace_extend {m : MemoryState} (h : Fresh m)
    (l : LayoutData) (bs bs' : List AllocByte) (live live' : Bool) :
    replaceAllocation (stackAlloc m l bs' live')
      (extend m l bs live).allocations =
      (extend m l bs' live').allocations :=
  replaceAllocation_append_fresh (u := stackAlloc m l bs live)
    (a' := stackAlloc m l bs' live') rfl m.allocations
    (fun a ha => Nat.ne_of_lt (h a ha))

theorem stack_bounds (m : MemoryState) (l : LayoutData)
    (bs : List AllocByte) (hl : bs.length = l.size) :
    isInBounds (stackAlloc m l bs true) 0 l.size = true := by
  dsimp only [isInBounds, stackAlloc]
  rw [Nat.zero_add, hl, Nat.ble_eq_true_of_le (Nat.le_refl _)]

theorem stack_aligned (m : MemoryState) (l : LayoutData) (bs : List AllocByte) :
    isAligned (stackAlloc m l bs true) 0 l.alignLog2 = true := by
  dsimp only [isAligned, stackAlloc]
  rw [Nat.ble_eq_true_of_le (Nat.le_refl _), nat_zero_mod]
  rfl

theorem take_all {α : Type} : ∀ xs : List α, xs.take xs.length = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (take_all xs)

theorem drop_all {α : Type} : ∀ xs : List α, xs.drop xs.length = []
  | [] => rfl
  | _ :: xs => drop_all xs

theorem store_fresh {m : MemoryState} {ty : MirTy} {v : Val} {l : LayoutData}
    (hf : Fresh m) (h : RoundTrip ty v l) :
    storeIndirectV2 (allocateStack m l).1 ty (address m) v =
      .ok (spill m ty v l) := by
  let bs := List.replicate l.size AllocByte.uninit
  have hlen : bs.length = l.size := List.length_replicate
  have hdrop : bs.drop l.size = [] :=
    by rw [← hlen]; exact drop_all bs
  unfold storeIndirectV2
  rw [h.1]
  dsimp only
  rw [h.bytes.1]
  change writeBytes (extend m l bs true) (address m) l.alignLog2 (stored ty v) =
    .ok (spill m ty v l)
  unfold writeBytes
  rw [show (address m).allocId = m.nextAllocId from rfl, find_extend hf]
  dsimp only
  rw [h.bytes.2.1, h.2.1, ite_bool_false rfl,
    show (address m).offset = 0 from rfl, stack_bounds m l bs hlen,
    stack_aligned]
  have hok : (!(stackAlloc m l bs true).live || !true || !true) = false := rfl
  rw [ite_bool_false hok]
  dsimp only [stackAlloc]
  rw [List.take_zero, List.nil_append, Nat.zero_add, hdrop, List.append_nil]
  exact congrArg (fun xs => Except.ok (MemoryState.mk (m.nextAllocId + 1)
    xs m.exposedAllocs)) (replace_extend hf l bs (stored ty v) true true)

theorem load_fresh {m : MemoryState} {ty : MirTy} {v : Val} {l : LayoutData}
    (hf : Fresh m) (h : RoundTrip ty v l) :
    loadIndirectV2 (spill m ty v l) ty (address m) = .ok (some v) := by
  unfold loadIndirectV2
  rw [h.1]
  dsimp only
  have hread : readBytes (spill m ty v l) (address m) l.size l.alignLog2 =
      .ok (stored ty v) := by
    unfold readBytes spill
    rw [show (address m).allocId = m.nextAllocId from rfl, find_extend hf]
    dsimp only
    rw [h.2.1, ite_bool_false rfl, show (address m).offset = 0 from rfl,
      stack_bounds m l (stored ty v) h.bytes.2.1, stack_aligned]
    have hok : (!(stackAlloc m l (stored ty v) true).live || !true ||
        !true) = false := rfl
    rw [ite_bool_false hok]
    dsimp only [stackAlloc]
    rw [List.drop_zero, ← h.bytes.2.1, take_all]
  rw [hread]
  exact h.bytes.2.2

theorem deallocate_extend {m : MemoryState} (hf : Fresh m)
    (l : LayoutData) (bs : List AllocByte) :
    deallocateStack (extend m l bs true) (address m) =
      .ok (extend m l bs false) := by
  unfold deallocateStack
  rw [ite_bool_false (b := !Nat.beq (address m).offset 0) rfl,
    show (address m).allocId = m.nextAllocId from rfl, find_extend hf]
  dsimp only
  rw [ite_bool_false (b := !(stackAlloc m l bs true).live) rfl]
  exact congrArg (fun xs => Except.ok (MemoryState.mk (m.nextAllocId + 1)
    xs m.exposedAllocs)) (replace_extend hf l bs bs true false)

end Anneal.MirSymExec.V2.ProgramExec
