-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterFrame
import WriterReference
import WriterSupported
import SharedArith

namespace WriterSource
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open WriterEntry (byte slice)

-- A call to sliceLen protects the entire source, even if it is empty.
theorem length {s : StateTb} {x : Heap} {t id : Nat} {bytes : Bytes}
    (valid : Valid s.mem x)
    (lookup : findAllocation id s.mem.allocations =
      some ⟨id, 0, .shared, storage bytes, true⟩)
    (small : bytes.length < 9223372036854775808)
    (active : (x.path id).reader t) (dst : Nat) :
    WriterSteps.Calls x s.mem {} dst {} .sliceLen
      [(slice .shared, arg id bytes)] [tag t] usize
      (word bytes.length) .none := by
  intro st mem
  rw [← mem] at lookup valid ⊢
  have get : Found st.mem id bytes.length :=
    ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans lookup, rfl,
      List.length_map _⟩
  have fit : bytes.length < 18446744073709551616 := Nat.lt_trans small (by decide)
  have count := toNat_uint64_ofNat_lt fit
  have size : tbPointeeSize (.slice byte)
      ((some (UInt64.ofNat bytes.length)).map UInt64.toNat) none =
      some bytes.length := by
    change some ((UInt64.ofNat bytes.length).toNat * 1) = _
    rw [count, Nat.mul_one]
  let ⟨y, start, ok, new⟩ :=
    beginCall (p := WriterEntry.ptr id) {} (.slice byte)
      (some (UInt64.ofNat bytes.length)) valid get (.inr active) rfl size
      (Nat.le_of_eq (Nat.zero_add _))
  let ⟨z, finish, good, kept, _⟩ :=
    endCall valid ok new (word bytes.length) .none
  have call : execCoreCallOp (y.apply st).mem .sliceLen
      [(slice .shared, arg id bytes)] usize = .ok (word bytes.length) := by
    have safe := LeafTypes.sliceRef (m := (y.apply st).mem) lookup small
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

end WriterSource
