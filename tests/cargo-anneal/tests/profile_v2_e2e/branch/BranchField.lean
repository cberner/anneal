-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadBase
public import Anneal.Redb.BranchKeys

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument Field startByte)

abbrev receiver := MirTy.ref .shared ty_4
abbrev countAt : Place := ⟨1, [.deref, .field 1 uint]⟩

structure Header (m : MemoryState) (v : Val) (n : Nat) : Prop where
  count : ∃ aid off, v = argument aid off ∧ Field m aid off 3 8 uint (usize n) 32
  valid : refValidInMemTb m .shared ty_4 v {} none [] = .ok ()
  nested : tbEntryNestedRefsValid m receiver v = .ok ()
  fit : n ≤ 65535

variable {m : MemoryState} {s u : StateTb} {v : Val} {tv : TbTagVal} {n : Nat}

theorem Header.keep (h : Header s.mem v n) (pres : Preserve s u) : Header u.mem v n := by
  rw [pres.mem]
  exact h

theorem Header.ref (h : Header s.mem v n) (live : Shared s ty_4 v tv) : Ref s ty_4 v tv := by
  let ⟨_, _, shape, _⟩ := h.count
  exact ⟨live, h.valid, by rw [shape]; rfl⟩

theorem Header.call (h : Header m v n) : Valid m [(receiver,v)] [receiver] [v] := by
  let ⟨aid, off, shape, _⟩ := h.count
  subst v
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  have ok : refsValidInMemTb m receiver (argument aid off) (lookupLocalFacts 1 [])
      (lookupPointeeSize 1 []) [] [] = .ok () := h.valid
  dsimp only [entryRefsValidTb, tbRefsValidList]
  rw [ok, h.nested]
  rfl

theorem Header.indexed {i : Nat} (h : Header m v n) (fit : i ≤ 65535) :
    Valid m [(receiver,v),(uint,usize i)] [receiver,uint] [v,usize i] := by
  let ⟨aid, off, shape, _⟩ := h.count
  subst v
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩
  · change (true && (checkValV2 (usize i) uint && true)) = true
    rw [small fit]
    rfl
  · have ok : refsValidInMemTb m receiver (argument aid off) (lookupLocalFacts 1 [])
        (lookupPointeeSize 1 []) [] [] = .ok () := h.valid
    dsimp only [entryRefsValidTb, tbRefsValidList]
    rw [ok, h.nested]
    rfl

structure Receiver (s : StateTb) (v : Val) (t : TbTagVal) (n : Nat) : Prop where
  header : Header s.mem v n
  shared : Shared s ty_4 v t
  below : Below s.nextFrameId s.tbState.frames

theorem Receiver.keep (h : Receiver s v tv n) (pres : Stable s u) : Receiver u v tv n := by
  refine ⟨h.header.keep pres.toPreserve, h.shared.keep pres.toPreserve, ?_⟩
  rw [pres.frames]
  exact fun f hf => Nat.lt_of_lt_of_le (h.below f hf) pres.next

theorem branch_range {aid : Nat} {off : UInt64} (h : Shared s ty_4 (argument aid off) tv) :
    Range s ⟨some aid,off,.isize⟩ tv 32 := by
  cases h with
  | ptr size range =>
    change some 32 = _ at size
    cases size
    exact range

abbrev numAt (k : Link) (s : StateTb) (v : Val) (tv : TbTagVal) (i : Nat) (out : LocalSlot) :=
  k.atPc s 10 0 i [out, live v] [.none, tv]

/-- `BranchAccessor::num_keys` reads the cached count from the final machine
word of the accessor. The nested page handle may share its allocation. -/
theorem num_keys (e : Nat) (k : Link) (h : Header s.mem v n) (shared : Shared s ty_4 v tv) :
    ∃ u, Steps (entryProgForBody program e) (numAt k s v tv 0 unset)
      (numAt k u v tv 1 (word n)) ∧ Stable s u := by
  let ⟨aid, offset, shape, field⟩ := h.count
  subst v
  let arg := argument aid offset
  let t := numAt k s arg tv 0 unset
  have init : Stable s t := overlay _ _
  have data : Field t.mem aid offset 3 8 uint (usize n) 32 := field
  let ls := [unset, live arg]
  let ts := [TbTagVal.none, tv]
  let ⟨u, operand, ready⟩ := data.copyRange (branch_range (shared.keep init.toPreserve)) ls ts
  have operandOk : evalOperandToSlotTb [uint, receiver] ls ts t (.copy countAt) =
      .ok (uint, some (usize n), .none, ls, ts, u) := operand
  have rhs : evalRvalueTb {} (some 0) [uint,receiver] ls ts t uint (.use (.copy countAt)) [] =
      .ok (usize n, .none, ls, ts, u) := by
    dsimp only [evalRvalueTb]
    rw [operandOk]
    rfl
  refine ⟨u, Steps.one ?_, init.trans ready⟩
  exact statement rfl rfl rfl rfl (assign (s' := u) rfl rfl rhs
    (write_local (small h.fit) rfl rfl rfl) rfl)

end Branch
