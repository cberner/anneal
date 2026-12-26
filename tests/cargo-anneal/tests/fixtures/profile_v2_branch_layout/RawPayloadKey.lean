-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawState
import RawSlice

namespace RawPayload
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawContext RawState PageInput WriterHeap
open SharedHeap (Found)
open SharedUse (usize)
open LeafInput (arg)
open WriterEntry (byte slice)

variable {d : Data} {key page : Bytes} {locals : List Allocation} {s : StateTb}
  {x : Heap} {t dst : Nat} {tys : List MirTy} {ls : Slots} {ts : TbTrace.Tags}

private theorem keyRef {m : MemoryState}
    (found : findAllocation 3 m.allocations =
      some ⟨3, 0, .shared, storage key, true⟩)
    (small : key.length < 9223372036854775808) :
    refValidInMem m .shared (.slice byte) (arg 3 key) = .ok () :=
  WriterBytes.sliceRef (off := 0) (len := key.length) found
    (fun h => nomatch h) (Nat.le_of_eq (Nat.zero_add _)) small

-- The offset computation and the payload copy both borrow the same
-- protected key through the second argument.
theorem keyBorrow (h : Running d (some key) page s x locals)
    (small : key.length < 9223372036854775808)
    (ty : Trusted.MirSemantics.getElem? tys 2 = some (slice .shared))
    (val : Trusted.MirSemantics.getElem? ls 2 = some (slot (arg 3 key)))
    (tagged : Trusted.MirSemantics.getElem? ts 2 = some (tag 5)) :
    WriterSteps.Reads x s.mem {} dst tys ls ts (slice .shared)
      (.ref .shared ⟨2, [.deref]⟩) (arg 3 key) (tag x.next)
      (fun y => (y.path 3).reader x.next) :=
  LeafSlice.refDeref h.valid (.inr (h.key key rfl))
    (keyRef h.keyAlloc small) ty val tagged

-- Even for an empty key, sliceLen enters and releases a transient frame.
theorem keyLen (h : Running d (some key) page s x locals)
    (small : key.length < 9223372036854775808)
    (active : (x.path 3).reader t) (dst : Nat) :
    WriterSteps.Calls x s.mem {} dst {} .sliceLen
      [(slice .shared, arg 3 key)] [tag t] usize (word key.length) .none := by
  intro st mem
  have lookup := h.keyAlloc
  have valid := h.valid
  rw [← mem] at lookup valid ⊢
  have get : Found st.mem 3 key.length :=
    ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans lookup, rfl,
      List.length_map _⟩
  have fit : key.length < 18446744073709551616 := Nat.lt_trans small (by decide)
  have count := toNat_uint64_ofNat_lt fit
  have size : tbPointeeSize (.slice byte)
      ((some (UInt64.ofNat key.length)).map UInt64.toNat) none =
      some key.length := by
    change some ((UInt64.ofNat key.length).toNat * 1) = _
    rw [count, Nat.mul_one]
  let ⟨y, start, ok, new⟩ :=
    beginCall (p := WriterEntry.ptr 3) {} (.slice byte)
      (some (UInt64.ofNat key.length)) valid get (.inr active) rfl size
      (Nat.le_of_eq (Nat.zero_add _))
  let ⟨z, finish, good, kept, _⟩ :=
    endCall valid ok new (word key.length) .none
  have call : execCoreCallOp (y.apply st).mem .sliceLen
      [(slice .shared, arg 3 key)] usize = .ok (word key.length) := by
    have safe := keyRef (m := (y.apply st).mem) lookup small
    dsimp only [execCoreCallOp, slice, arg] at safe ⊢
    rw [ite_bool_false (b := !MirTy.beq usize usize) rfl, safe]
    dsimp only
    rw [count, truncateBits_ofNat_of_lt .isize fit]
    rfl
  refine ⟨z, ?_, good, kept⟩
  dsimp only [execCoreCallTb, slice, arg, Option.elim, WriterEntry.ptr]
    at start call ⊢
  rw [start]
  dsimp only
  rw [call]
  exact finish

end RawPayload
