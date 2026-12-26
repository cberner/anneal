-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.LeafField
public import Anneal.MirWp.TbCalls

@[expose] public section

namespace Anneal.Redb.LeafHeader
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed Anneal.Redb.LeafField

abbrev machine := MirTy.int .isize false
abbrev asWord (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

structure CountField (m : MemoryState) (aid : Nat) (off : UInt64) (a : Allocation)
    (n : Nat) : Prop where
  baseOk : SharedBorrow.InMemory m aid off.toNat 56 3 a
  limit : a.bytes.length < Nat.pow 2 64
  decoded : decodeValV2 .little machine ((a.bytes.drop (off.toNat + 48)).take 8) =
    .ok (some (asWord n))
  plain : tbBytesHaveNoProv ((a.bytes.drop (off.toNat + 48)).take 8) = true

structure Header (m : MemoryState) (v : Val) (n : Nat) : Prop where
  count : ∃ aid off a, v = argument aid off ∧ CountField m aid off a n
  valid : refValidInMemTb m .shared leaf v { isFreeze := true } none [] = .ok ()
  nested : tbEntryNestedRefsValid m accessor v = .ok ()
  fit : n ≤ 65535

variable {m : MemoryState} {s u : StateTb} {v : Val} {tv : TbTagVal} {n : Nat}

theorem Header.keep (h : Header s.mem v n) (pres : Preserve s u) : Header u.mem v n := by
  rw [pres.mem]
  exact h

theorem Header.ref (h : Header s.mem v n) (live : Shared s leaf v tv) : Ref s leaf v tv := by
  let ⟨_, _, _, shape, _⟩ := h.count
  exact ⟨live, h.valid, by rw [shape]; rfl⟩

theorem Header.call (h : Header m v n) : Valid m [(accessor,v)] [accessor] [v] := by
  let ⟨aid, off, _, shape, _⟩ := h.count
  subst v
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  have ok : refsValidInMemTb m accessor (argument aid off) (lookupLocalFacts 1 [])
      (lookupPointeeSize 1 []) [] [] = .ok () := h.valid
  dsimp only [entryRefsValidTb, tbRefsValidList]
  rw [ok, h.nested]
  rfl

abbrev countPlace : Place := ⟨1, [.deref, .field 3 machine]⟩

variable {aid : Nat} {off : UInt64} {a : Allocation}

theorem CountField.read (h : CountField s.mem aid off a n)
    (shared : Shared s leaf (argument aid off) tv) :
    let ls := [unset, live (argument aid off)]
    ∃ u, evalOperandToSlotTb [machine, accessor] ls [.none, tv] s (.copy countPlace) =
      .ok (machine, some (asWord n), .none, ls, [.none, tv], u) ∧ Stable s u := by
  have field : Field s.mem aid off 6 8 machine (asWord n) :=
    ⟨rfl, Nat.le_refl _, a, h.baseOk, h.limit, h.decoded, h.plain⟩
  exact field.copy shared [unset, live (argument aid off)] [.none,tv]

abbrev numAt (k : Link) (id : Nat) (s : StateTb) (v : Val)
    (tv : TbTagVal) (i : Nat) (out : LocalSlot) :=
  k.atPc s id 0 i [out, live v] [.none, tv]

/-- Read the count slot of an actual LeafAccessor. The getter body may
appear at different indices in different selected units. -/
theorem num_pairs {p : Program} {id : Nat} {body : Body} {bb : BasicBlock}
    (k : Link) (h : Header s.mem v n) (shared : Shared s leaf v tv)
    (hb : get p.bodies id = some body) (start : get body.basicBlocks 0 = some bb)
    (pc : get bb.statements 0 = some (.assign (localPlace 0) (.use (.copy countPlace))))
    (hmeta : lookupBodyTbMeta id body.tbMeta [] = { localFacts := [] })
    (ls : body.locals = [machine, accessor]) (vt : body.vtables = []) :
    ∃ u, Steps p (numAt k id s v tv 0 unset) (numAt k id u v tv 1 (word n)) ∧
      Stable s u := by
  let ⟨aid, offset, alloc, shape, field⟩ := h.count
  subst v
  let arg := argument aid offset
  let t := numAt k id s arg tv 0 unset
  have init : Stable s t := overlay _ _
  let ⟨u, operandOk, ready⟩ := field.read (s := t) (shared.keep init.toPreserve)
  let getter := Rvalue.use (.copy countPlace)
  have rhs : evalRvalueTb { localFacts := [] } (some 0) body.locals [unset, live arg] [.none,tv]
      t machine getter body.vtables =
      .ok (asWord n, .none, [unset, live arg], [.none,tv], u) := by
    rw [ls, vt]
    unfold evalRvalueTb
    dsimp only [getter]
    rw [operandOk]
    rfl
  have valid : checkValV2 (asWord n) machine = true := by
    apply checkVal_scalar_of_toNat_lt
    have small := Nat.lt_of_le_of_lt h.fit (by decide : 65535 < Nat.pow 2 128)
    rw [bv_toNat_ofNat_of_lt small]
    exact Nat.lt_of_le_of_lt h.fit (by decide)
  refine ⟨u, Steps.one ?_, init.trans ready⟩
  refine statement hb start pc hmeta (assign (s' := u) ?_ ?_ rhs
    (write_local valid rfl rfl rfl) ?_) <;> rw [ls] <;> rfl

end Anneal.Redb.LeafHeader
