-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchCastStep
import PageCallsSpec

namespace BranchCast
open Trusted.MirAst Trusted.MirSemantics Spec BranchBuild
open RawContext (api)
open RawMir (tbProgramMeta)
open RawInput (caller)
open RawExec (Encoded)

-- Re-enter each method with fresh borrows. Keep allocations 2 and 1 (the
-- receiver and backing page) from the actual return, dropping the transient
-- key if present. Impose no postcondition on their contents or the result.
def Returned (fn : Nat) (q : Query) (m : CallerMemory) :=
  ∃ out, BehaviorTbWith (api fn) tbProgramMeta q (.returned out) ∧
    m.allocations = out.callerMem.allocations.take 2

def resume (m : CallerMemory) (key : Bytes) (child : Page)
    (sum : BitVec 128) (i : Nat) : Query :=
  ⟨(RawInput.nth [] [] key child sum i).args,
    ⟨m.allocations ++ RawInput.extra (some key)⟩⟩

-- Start from the constructor's byte image. The first call writes child
-- zero. Subsequent calls take their inputs from the two lists in order.
def Through (c : Config) (old : Bytes) (ps : List Page) (ks : List Bytes)
    (sums : Checksums) : Nat → CallerMemory → Prop
  | 0, m =>
    let initial := newPage false c.keyWidth ks.length old
    ∃ child bs, ps[0]? = some child ∧
      Encoded (.branch c.keyWidth ks.length 0) initial bs ∧
      Returned 1 (RawInput.first initial bs child (sums 0)) m
  | i + 1, m =>
    ∃ prev key child, Through c old ps ks sums i prev ∧
      ks[i]? = some key ∧ ps[i + 1]? = some child ∧
      Returned 2 (resume prev key child (sums (i + 1)) i) m

def Successful (c : Config) (old : Bytes) (ps : List Page) (ks : List Bytes)
    (sums : Checksums) :=
  ∃ m, Through c old ps ks sums ks.length m

-- An exact image gives both existence and uniqueness for the next call.
def Image (c : Config) (old : Bytes) (ps : List Page) (ks : List Bytes)
    (sums : Checksums) (i : Nat) (page : Bytes) :=
  ∃ bs, Encoded (.branch c.keyWidth ks.length i) page bs ∧
    ∀ m, Through c old ps ks sums i m ↔ m = caller page bs none

variable {c : Config} {old page key : Bytes} {ps : List Page} {ks : List Bytes}
  {sums : Checksums} {child : Page} {i j : Nat} {m : CallerMemory}

private theorem returned_iff {fn : Nat} {name : String} {q : Query}
    {bs : List AllocByte} {e : Option Bytes}
    (exec : RawExec.Returns fn name q (caller page bs e)) :
    Returned fn q m ↔ m = caller page bs none := by
  cases m with
  | mk allocs =>
    constructor
    · intro h
      let ⟨out, ran, eq⟩ := h
      have same := TerminalOut.returned.inj (exec.exactResult.2.2.2 _ ran)
      rw [same] at eq
      exact congrArg CallerMemory.mk eq
    · intro eq
      exact ⟨_, exec.exactResult.2.2.1, congrArg CallerMemory.allocations eq⟩

theorem Image.first (found : ps[0]? = some child)
    (call : RawExec.First c.keyWidth ks.length
      (newPage false c.keyWidth ks.length old) child (sums 0)) :
    Image c old ps ks sums 0
      (writeChild (newPage false c.keyWidth ks.length old)
        ks.length 0 child (sums 0)) := by
  let ⟨bs, before, after, exec⟩ := call
  refine ⟨bs, after, ?_⟩
  intro m
  rw [Through]
  constructor
  · intro h
    let ⟨_, _, atChild, enc, ran⟩ := h
    cases Option.some.inj (atChild.symm.trans found)
    cases Except.ok.inj (enc.symm.trans before)
    exact (returned_iff exec).mp ran
  · intro eq
    exact ⟨child, bs, found, before, (returned_iff exec).mpr eq⟩

theorem Image.next (image : Image c old ps ks sums i page)
    (atKey : ks[i]? = some key) (atChild : ps[i + 1]? = some child)
    (call : RawExec.Step c.keyWidth ks.length i page key child (sums (i + 1))) :
    Image c old ps ks sums (i + 1)
      (writeNthKey c.keyWidth ks.length i page key child (sums (i + 1))) := by
  let ⟨bs, enc, prior⟩ := image
  let ⟨_, next, before, after, exec⟩ := call
  cases Except.ok.inj (before.symm.trans enc)
  refine ⟨next, after, ?_⟩
  intro m
  rw [Through]
  constructor
  · intro h
    let ⟨_, _, _, prev, row, found, ran⟩ := h
    cases Option.some.inj (row.symm.trans atKey)
    cases Option.some.inj (found.symm.trans atChild)
    rw [(prior _).mp prev] at ran
    exact (returned_iff exec).mp ran
  · intro eq
    exact ⟨_, key, child, (prior _).mpr rfl, atKey, atChild,
      (returned_iff exec).mpr eq⟩

theorem Through.earlier (h : Through c old ps ks sums j m) (le : i ≤ j) :
    ∃ prev, Through c old ps ks sums i prev := by
  induction le generalizing m with
  | refl => exact ⟨m, h⟩
  | step _ ih =>
    rw [Through] at h
    let ⟨_, _, _, prev, _⟩ := h
    exact ih prev

theorem Image.blocks (image : Image c old ps ks sums i page)
    (atKey : ks[i]? = some key) (atChild : ps[i + 1]? = some child)
    (failure : Failed c.keyWidth ks i page key child (sums (i + 1))) :
    ¬ Through c old ps ks sums (i + 1) m := by
  intro h
  rw [Through] at h
  let ⟨_, _, _, prev, row, found, out, ran, _⟩ := h
  cases Option.some.inj (row.symm.trans atKey)
  cases Option.some.inj (found.symm.trans atChild)
  let ⟨bs, enc, prior⟩ := image
  let ⟨width, _, _, _, _, before, _, exec⟩ := failure
  rw [width] at enc
  cases Except.ok.inj (before.symm.trans enc)
  rw [(prior _).mp prev] at ran
  cases exec.exactResult.2.2.2 (.returned out) ran

end BranchCast
