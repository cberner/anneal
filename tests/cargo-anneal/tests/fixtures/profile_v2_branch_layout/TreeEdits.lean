-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeExample

namespace TreeEdit.Example
open Spec Tree.Sample PageLog TreeFlow TreeFlow.RemovePath

noncomputable def job : Job :=
  ⟨⟨config, page 1, firstPage, [0], page 3⟩, left.rows, true, true, false, []⟩

noncomputable def parent : Repair.Parent := ⟨branch, 0⟩
def survivor : Child := (page 2, 0)

theorem opened : job.Open directory data := by
  refine ⟨rfl, rfl, ?_, LeafErase.legal_single (by decide),
    fun _ => ⟨0, rfl⟩, ?_⟩
  · intro empty
    cases empty
  · intro build
    change Disposition.delete = .rebuild at build
    cases build

theorem frame : Frame parent directory data (page 1) [page 1] := by
  refine ⟨rfl, rfl, rfl, keys, ?_, ?_⟩
  · intro m
    cases List.eq_of_mem_singleton m
  · intro i q ne atQ
    cases i with
    | zero => exact False.elim (ne rfl)
    | succ i =>
      cases i with
      | zero =>
        cases atQ
        refine ⟨⟨_, rfl⟩, ?_, ?_⟩
        · intro h
          cases h
        · intro m
          cases List.eq_of_mem_singleton m
      | succ => cases atQ

noncomputable def dropped := job.requests ++ releases [parent.parent]

theorem collapse : Erase (byteSeparator none) job directory data
    (above parent job.start (.child survivor)) [save parent (.child survivor)]
    (.child survivor) dropped [page 1, page 0] :=
  .step parent rfl frame (.start opened)
    (.simple (.drop (.child survivor rfl)))

-- Deleting the left leaf promotes the original right leaf. The new
-- root has one row, its old contents and one less level.
def Promoted : Prop :=
    ∃ db ys, PageLog.execute config data dropped = some db ∧
      db (page 2) = data (page 2) ∧ ys.length = 1 ∧
      Stored config (final directory dropped) db 0 (page 2) ys

theorem promote (law : TreeCheck.Production) : Promoted := by
  let ⟨_, _, _, _, _, _, _, _, db, run, _, _, keeps, ys, _, size, h, height, live⟩ :=
    (law.2.2.2 cfg).2.2.2.2 job directory data 1 root _ _ _ _ _ 0 _ _
      before rfl rfl (by decide) collapse (.child survivor)
  have off : page 2 ∉ [page 1, page 0] := by
    intro mem
    cases mem with
    | tail _ h => cases List.eq_of_mem_singleton h
  have len : ys.length = 1 := Nat.succ.inj size
  have eq := (keeps (page 2) ⟨_, rfl⟩ off).1
  rw [List.append_nil] at run live
  rcases height with rfl | shorter
  · obtain ⟨v, loc, _, ⟨ws, ks, buf, ⟨stored, valid⟩, _⟩, _⟩ := live
    obtain ⟨_, _, _, ⟨_, _, _, addr, _⟩, _, _, _, _, _, fmt⟩ := valid
    rw [loc, fmt] at addr
    change db (page 2) = _ at addr
    rw [eq] at addr
    have tag := congrArg (fun (s : Option Bytes) => s.bind List.head?) addr
    change some (1 : BitVec 8) = some 2 at tag
    contradiction
  · cases Nat.succ.inj shorter
    exact ⟨db, ys, run, eq, len, live⟩

end TreeEdit.Example
