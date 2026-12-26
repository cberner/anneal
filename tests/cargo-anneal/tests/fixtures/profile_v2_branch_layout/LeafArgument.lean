-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafWrite
import LeafWidth

namespace LeafArgument
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)
open LeafState
open LeafWidth (Field)

abbrev input (field : Field) (a : Entry) :=
  match field with
  | .key => a.1
  | .value => a.2

abbrev id (field : Field) := field.index + 2
abbrev localId (field : Field) := field.index + 1
abbrev inputTag (field : Field) := field.index + 5

variable {d : Data} {a : Entry} {page : Bytes} {locals : List Allocation}
  {s : StateTb} {x : Heap} {t dst : Nat} {tys : List MirTy} {ls : Slots}
  {ts : TbTrace.Tags}

theorem found (h : Running d (some a) page s x locals) (field : Field) :
    findAllocation (id field) s.mem.allocations =
      some ⟨id field, 0, .shared, storage (input field a), true⟩ := by
  cases field with
  | key => exact h.keyAlloc
  | value => exact h.valueAlloc

theorem tagged (h : Running d (some a) page s x locals) (field : Field) :
    (x.path (id field)).reader (inputTag field) := by
  cases field with
  | key => exact h.key a rfl
  | value => exact h.value a rfl

theorem borrow (h : Running d (some a) page s x locals) (field : Field)
    (small : (input field a).length < 9223372036854775808)
    (ty : Trusted.MirSemantics.getElem? tys (localId field) =
      some (slice .shared))
    (val : Trusted.MirSemantics.getElem? ls (localId field) =
      some (slot (arg (id field) (input field a))))
    (taggedAt : Trusted.MirSemantics.getElem? ts (localId field) =
      some (tag (inputTag field))) :
    WriterSteps.Reads x s.mem {} dst tys ls ts (slice .shared)
      (.ref .shared ⟨localId field, [.deref]⟩)
      (arg (id field) (input field a)) (tag x.next)
      (fun y => (y.path (id field)).reader x.next) :=
  LeafSlice.refDeref h.valid (.inr (tagged h field))
    (LeafTypes.sliceRef (found h field) small) ty val taggedAt

-- The length call protects the entire source, including an empty slice.
theorem length (h : Running d (some a) page s x locals) (field : Field)
    (small : (input field a).length < 9223372036854775808)
    (active : (x.path (id field)).reader t) (dst : Nat) :
    WriterSteps.Calls x s.mem {} dst {} .sliceLen
      [(slice .shared, arg (id field) (input field a))] [tag t] usize
      (word (input field a).length) .none := by
  intro st mem
  let bytes := input field a
  have lookup := found h field
  have valid := h.valid
  rw [← mem] at lookup valid ⊢
  have get : Found st.mem (id field) bytes.length :=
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
    beginCall (p := WriterEntry.ptr (id field)) {} (.slice byte)
      (some (UInt64.ofNat bytes.length)) valid get (.inr active) rfl size
      (Nat.le_of_eq (Nat.zero_add _))
  let ⟨z, finish, good, kept, _⟩ :=
    endCall valid ok new (word bytes.length) .none
  have call : execCoreCallOp (y.apply st).mem .sliceLen
      [(slice .shared, arg (id field) bytes)] usize = .ok (word bytes.length) := by
    have safe := LeafTypes.sliceRef (m := (y.apply st).mem) lookup small
    dsimp only [execCoreCallOp, slice, arg] at safe ⊢
    rw [ite_bool_false (b := !MirTy.beq usize usize) rfl, safe]
    dsimp only
    rw [count, truncateBits_ofNat_of_lt .isize fit]
    rfl
  refine ⟨z, ?_, good, kept⟩
  dsimp only [execCoreCallTb, slice, arg, Option.elim, bytes, WriterEntry.ptr]
    at start call ⊢
  rw [start]
  dsimp only
  rw [call]
  exact finish

end LeafArgument
