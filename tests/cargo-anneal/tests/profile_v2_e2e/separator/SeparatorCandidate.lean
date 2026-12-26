-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorCount
import InsLength

namespace Separator.Method

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

variable {m : Method} {s u : StateTb} {xs ys : List UInt8} {l r : TbTagVal}

open Anneal.Redb.BinarySearch (usize)

variable {n : Nat}

abbrev number (n : Nat) := live (usize n)

-- The checked addition lives in slot 19. Moving out the flag and
-- result leaves it uninitialized before either length comparison.
abbrev afterAdd (m : Method) (n : Nat) :=
  m.head ++ [number n] ++ List.replicate 7 dead ++ [unset]

abbrev pc (m : Method) (s : StateTb) (n b i : Nat) (slots : List LocalSlot) :=
  m.k.atPc s 3 b i
    (m.afterAdd n ++ slots ++ List.replicate (15 - slots.length) dead) (m.tags 3 [])

theorem increment (m : Method) (s : StateTb) (ok : n < isizeMaxBytes) :
    Steps prog (m.counted s n) (m.pc s (n+1) 11 2 []) := by
  have a := fits ok
  have one : Fits 1 := by unfold Fits; decide
  have sum : Fits (n+1) := Nat.lt_of_le_of_lt ok (by decide)
  let q := m.k.atPc s 3 10 1 (m.setup [unset, number n]) (m.tags 3 [])
  refine Steps.move (t := q) rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr rfl) rfl rfl (Fits.add a one sum)) sum.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl sum.valid rfl rfl rfl rfl) ?_
  exact Steps.one rfl

theorem measure {a : Key} (h : Ref s bytes a.val l)
    (below : Below s.nextFrameId s.tbState.frames) (dst : Nat) :
    ∃ z : StateTb, execCoreCallTb {} dst {} s .sliceLen [(slice, a.val)] [l] uint [] =
      (.ok (usize a.len.toNat) z.mem, .none, z) ∧ Stable s z := by
  let ⟨z, call, keep⟩ := Insert.bytesLen h below dst
  rw [asWord (show Fits a.len.toNat from a.len.toBitVec.isLt)] at call
  exact ⟨z, call, keep⟩

theorem less {k : Nat} (x : Fits n) (y : Fits k) :
    evalBinOp .lt (usize n) (usize k) = .ok (.bool (decide (n < k))) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.1, decodeScalar_unsigned_of_lt x.encoded,
    decodeScalar_unsigned_of_lt y.encoded, x.bits, y.bits]
  by_cases h : n < k
  · rw [decide_eq_true h, decide_eq_true ((int_ofNat_lt_iff n k).mpr h)]
  · rw [decide_eq_false h, decide_eq_false (fun lt => h ((int_ofNat_lt_iff n k).mp lt))]

end Separator.Method
