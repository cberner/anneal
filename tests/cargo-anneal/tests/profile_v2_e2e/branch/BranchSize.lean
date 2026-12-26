-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchRead

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

abbrev Site.startSize (a : Site) (s : StateTb) :=
  a.k.atPc s a.id a.block a.pc (a.slots unset unset) (a.tags .none)

abbrev Site.inSize (a : Site) (s u : StateTb) (i : Nat) (out : LocalSlot) :=
  (a.next s).atPc u 21 0 i [out] [.none]

/-- PageNumber::serialized_size is a plain Rust function call at five
sites in the pinned branch capture. It returns the constant eight. -/
theorem Site.size (a : Site) {s : StateTb} (below : Below s.nextFrameId s.tbState.frames)
    (push : evalStepTbWith a.prog tbProgramMeta 0 (a.startSize s) = continuing
      (enterCalleeTb tbProgramMeta a.prog a.saved a.k.rest (a.startSize s) 21 body_21
        [] [] (localPlace a.dst) (some (a.block+1))))
    (dest : ∀ u, resolvePlaceDestTb a.tys (a.slots unset unset) (a.tags .none) u
        (localPlace a.dst) uint = .ok (imm a.dst, u))
    (empty : get (a.slots unset unset) a.dst = some unset)
    (write : set (a.slots unset unset) a.dst (word 8) = some (a.slots (word 8) unset))
    (tags : set (a.tags .none) a.dst .none = some (a.tags .none))
    (ret : ∀ u, let st := a.inSize s u 1 (word 8)
      evalStepTbWithState a.prog tbProgramMeta 0 st =
        retDirect st s.nextFrameId [word 8] a.k a.id (a.block+1) a.dst a.tys
          (a.slots unset unset) (a.tags .none) uint (usize 8) .none) :
    ∃ u, Steps a.prog (a.startSize s) (a.after u 8) ∧ Stable s u := by
  let st := a.startSize s
  have ready : Stable s st := overlay _ _
  have valid : Valid st.mem [] [] [] := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  let ⟨u,_,call,keep,top,args⟩ := direct (s := st) valid below .nil rfl rfl rfl push
  cases args
  have step : Steps a.prog (a.inSize s u 0 unset) (a.inSize s u 1 (word 8)) := Steps.one rfl
  have done : Stable u (a.inSize s u 1 (word 8)) := overlay _ _
  let ⟨z,return_,pres⟩ := pop (ready.toPreserve.trans (keep.trans done.toPreserve))
    (done.top top) (slots := [word 8]) (fun _ => rfl) rfl dest empty write tags (ret u)
  exact ⟨z,Steps.thenDo call (Steps.thenDo step return_),pres⟩

variable {n i : Nat}

theorem fit_count (h : n ≤ 65535) : Fits n := Nat.lt_of_le_of_lt h (by decide)

theorem fit_product {w : Nat} (hw : w ≤ 24) (hn : n ≤ 65536) : Fits (w*n) :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul hw hn) (by decide)

theorem fit_header {w : Nat} (hw : w ≤ 24) (hn : n ≤ 65536) : Fits (8+w*n) :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul hw hn) 8) (by decide)

theorem fit_child (hn : n ≤ 65535) (hi : i ≤ n+1) : Fits (childOffset n i) :=
  Nat.lt_of_le_of_lt (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left 16 (Nat.succ_le_succ hn)) 8)
    (Nat.mul_le_mul_left 8 (Nat.le_trans hi (Nat.succ_le_succ hn)))) (by decide)

theorem branch_table (n : Nat) : branchTable n = 8 + 24*(n+1) := by
  unfold branchTable childOffset childStart
  rw [Nat.add_assoc,← Nat.add_mul]

theorem fit_separator (hn : n ≤ 65535) (hi : i ≤ n) : Fits (branchTable n + 4*i) := by
  rw [branch_table]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left 24 (Nat.succ_le_succ hn)) 8)
    (Nat.mul_le_mul_left 4 (Nat.le_trans hi hn))) (by decide)

theorem fit_base (hn : n ≤ 65535) (w : Option Nat) : Fits (branchStart w n) := by
  cases w with
  | none => exact fit_separator hn (Nat.le_refl _)
  | some _ =>
    unfold branchStart
    rw [branch_table]
    exact fit_header (Nat.le_refl _) (Nat.succ_le_succ hn)

end Branch
