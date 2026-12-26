-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchCastAbort

namespace BranchCast
open Trusted.MirAst Trusted.MirSemantics Spec BranchBuild BuilderBudget
open Narrow (branchEnd)

-- Evaluate the move from the frame produced by RawMark.measure, for any
-- spill and borrow tags created along the path to the conversion.
def Argument (a : RawPlace.Args) (stop : Nat) :=
  ∀ d t u s, ∃ ls ts,
    evalArgOperandsTb branchEnd.body.locals (RawMark.summed a d)
      (RawDest.both .offset t u) s [.move ⟨branchEnd.slot + 1, []⟩] =
      .ok ([(SharedUse.usize, word stop)], [.none], ls, ts, s)

private theorem argument (a : RawPlace.Args) : Argument a a.stop := by
  intro d t u s
  exact ⟨_, _, TbTrace.argument rfl rfl rfl rfl rfl⟩

-- This is the writer's cursor on the actual page after both child writes.
-- Relate the operand of try_from to the absolute end of the input prefix.
def Operand (w : Option Nat) (ks : List Bytes) (i : Nat) (page key : Bytes)
    (child : Page) (sum : BitVec 128) :=
  let mid := writeChild page ks.length (i + 1) child sum
  let pos := keyOffset w ks.length mid i
  pos = keyAt w ks i ∧ pos + key.length = keyAt w ks (i + 1) ∧
    (w = none → branchEnd.Calls ∧ ∀ id root,
      Argument ⟨w, ks.length, ⟨id, root, i⟩, child, sum, key, pos⟩
        (keyAt w ks (i + 1)))

def Converted (w : Option Nat) (ks : List Bytes) (i : Nat) :=
  w = none →
    let stop := keyAt w ks (i + 1)
    stop < 4294967296 ∧ branchEnd.Exact stop ∧ branchEnd.Returns stop ∧
    ∀ s, execCoreCallTb {} branchEnd.slot {} s branchEnd.convert
        [(SharedUse.usize, word stop)] [.none] branchEnd.result [] =
        (.ok (WriterArray.success stop) s.mem, .none, s) ∧
      execCoreCallTb {} (branchEnd.slot - 1) {} s branchEnd.extract
        [(branchEnd.result, WriterArray.success stop)] [.none]
        branchEnd.dst [] =
        (.ok (WriterArray.u32 stop) s.mem, .none, s)

def Failed (w : Option Nat) (ks : List Bytes) (i : Nat) (page key : Bytes)
    (child : Page) (sum : BitVec 128) :=
  w = none ∧ 4294967296 ≤ keyAt w ks (i + 1) ∧
    branchEnd.Panics (keyAt w ks (i + 1)) ∧
    Overflow ks.length i page key child sum

variable {w : Option Nat} {ks : List Bytes} {ps : List Page} {i : Nat}
  {old page key : Bytes} {child : Page} {sums : Checksums}

-- A fixed width is the length of an actual input key. Its machine-word
-- bound follows from the allocation even without the four-byte end bound.
theorem widthFits (width : Width w ks) (atKey : ks[i]? = some key)
    (wide : size w ks < 2 ^ 64) : PageInput.fits w := by
  intro n fixed
  let ⟨advance, bound⟩ := key_range w atKey
  rw [← advance] at bound
  rw [← width key (List.mem_of_getElem? atKey) n fixed]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) bound) wide

private theorem field {n : Nat} (lt : i < n)
    (space : dataStart none n ≤ page.length) :
    endAt n i + 4 ≤ page.length := by
  rw [endAt, Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 lt) _) space

-- The prefix needs only its last end to be readable. At index zero the
-- cursor is the section start, bounded by the key count alone.
theorem step (narrow : ks.length < 65536) (small : old.length < 2 ^ 63)
    (room : size w ks ≤ old.length) (width : Width w ks)
    (h : Prefix w ps ks sums old i page)
    (prior : w = none → keyAt w ks i < 4294967296)
    (atKey : ks[i]? = some key) (atChild : ps[i + 1]? = some child)
    (ok : child.valid) :
    let sum := sums (i + 1)
    Operand w ks i page key child sum ∧
    ((RawExec.Step w ks.length i page key child sum ∧ Converted w ks i ∧
      Prefix w ps ks sums old (i + 1)
        (writeNthKey w ks.length i page key child sum)) ∨
      Failed w ks i page key child sum) := by
  intro sum
  have fits : fitsColumn w (dataStart w ks.length) (ks.take i) := by
    cases w with
    | none => exact prior rfl
    | some n => exact fun x hx => width x (List.mem_of_mem_take hx) n rfl
  let ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atKey
  let ⟨actual, after⟩ := write_from_prefix room fits h atKey atChild
  let ⟨advance, stop⟩ := key_range w atKey
  refine ⟨⟨actual, by rw [actual, advance], ?_⟩, ?_⟩
  · intro _
    refine ⟨Narrow.branchEndChecks.1, ?_⟩
    intro id root
    rw [actual, ← advance]
    exact argument _
  have cap := h.capacity
  rw [← cap] at room small
  have space : dataStart w ks.length ≤ page.length :=
    Nat.le_trans (Nat.le_add_right _ _) room
  have bound : keyAt w ks i + key.length ≤ page.length :=
    advance.symm ▸ Nat.le_trans stop room
  have wide : size w ks < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt room small) (by decide)
  have checks := Narrow.branchEndChecks.2 _ (Nat.lt_of_le_of_lt stop wide)
  have success (fitsEnd : w = none → keyAt w ks (i + 1) < 4294967296) :
      RawExec.Step w ks.length i page key child sum ∧ Converted w ks i ∧
      Prefix w ps ks sums old (i + 1)
        (writeNthKey w ks.length i page key child sum) := by
    have fit := widthFits width atKey wide
    refine ⟨RawProof.nth fit narrow small lt ok sum space _ actual.symm
      bound ?_ (after.capacity.trans cap.symm), ?_, after⟩
    · intro eq
      rw [advance]
      exact ⟨field lt (eq ▸ space), fitsEnd eq⟩
    · intro eq
      have fits32 := fitsEnd eq
      exact ⟨fits32, checks.2.1 fits32, checks.1.mpr fits32, fun s =>
        ⟨WriterArray.intTryFrom s _ fits32,
          WriterArray.resultUnwrap s _ fits32⟩⟩
  cases w with
  | some _ => exact .inl (success (fun eq => nomatch eq))
  | none =>
    cases Nat.lt_or_ge (keyAt none ks (i + 1)) 4294967296 with
    | inl fitsEnd => exact .inl (success (fun _ => fitsEnd))
    | inr large =>
      exact .inr ⟨rfl, large, checks.2.2 large, overflow narrow small lt ok sum
        space _ actual.symm bound (field lt space) (advance.symm ▸ large)⟩

end BranchCast
