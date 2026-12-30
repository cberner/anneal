-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UndoRunClient
import TagRunProof
import NativeWitness

namespace MVCC.UndoRun
open TypedCalls MirEvidenceFinishMir
open TagRun (proved)

theorem latch (io) : (checkLatch io).Proven :=
  proved (c := checkLatch io) Links.law.allFinishMir.link_checkLatch (Client.latch _)

theorem shape (current original failed) : (growth current original failed).Proven :=
  proved (c := growth current original failed) Links.law.allFinishMir.link_rollGrowth
    (Client.arbitrary _ _ _)

theorem checked (io failed) : (work io failed).Proven :=
  proved (c := work io failed) Links.law.allFinishMir.link_rollback (Client.checked _ _)

theorem repairFlag (old failed) : (repair old failed).Proven :=
  proved (c := repair old failed) Links.law.allFinishMir.link_repair (Client.repaired _ _)

theorem unique {a b} (eq : UndoCalls.adjust a = UndoCalls.adjust b) : a = b := by
  cases a with
  | none => cases b <;> cases eq; rfl
  | some v =>
    cases b with
    | none => cases eq
    | some w => cases v <;> cases w <;> cases eq <;> rfl

theorem same (r t) : Uses body_rollGrowth (UndoCalls.adjust r) t ↔
    ∀ current original failed,
      (growth current original failed).Seen t ↔ resize current original failed = r := by
  constructor
  · intro call x y bad
    have one := (shape x y bad).2.1 t
    change Uses body_rollGrowth (UndoCalls.adjust (resize x y bad)) t ↔ _ at one
    exact ⟨fun ran => unique ((one.mpr ran).2.symm.trans call.2),
      fun eq => one.mp (by rw [eq]; exact call)⟩
  · intro all
    cases r with
    | none => exact ((shape 0 0 false).2.1 _).mpr ((all 0 0 false).mpr rfl)
    | some err => exact ((shape 1 0 err).2.1 _).mpr ((all 1 0 err).mpr rfl)

theorem drain (ps r io d) : UndoCalls.Drained ps r io d ↔ Released ps r io d := by
  cases io <;> cases d <;> first | exact Iff.rfl | exact and_congr Iff.rfl (same _ _)

theorem bound (old io r ps s) : UndoCalls.Bound old io r ps s ↔ Completed old io r ps s := by
  have read := (latch io).2.1 s.check
  have pages := (checked io (r.getD false)).2.1 s.work
  have final := (repairFlag old (io || r.getD false)).2.1 s.repair
  have rollback : (work io (r.getD false)).path = UndoCalls.rollback io r := by
    cases io <;> rfl
  have flag : (repair old (io || r.getD false)).path = UndoCalls.flag old io r := by
    simp [repair, UndoCalls.flag]
  rw [rollback] at pages
  rw [flag] at final
  exact ⟨fun h => ⟨read.mp h.check, pages.mp h.work, final.mp h.repair,
    (drain _ _ _ _).mp h.drain⟩, fun h => ⟨read.mpr h.read, pages.mpr h.checked,
      final.mpr h.marked, (drain _ _ _ _).mpr h.released⟩⟩

theorem law : Law := ⟨latch, shape, checked, repairFlag, bound⟩

end MVCC.UndoRun
