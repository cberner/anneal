-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicDriverClient
import CloseEventsProof
import SideWritesProof
import RangeLogProof

namespace MVCC.PublicDriver
open Reclaim Isolation PublicMap DirectoryHeads
open GuardOps (State)

variable {f : File} {x y : State} {s t : ServiceOps.State} {i : Driver.Input Rows}

theorem invoke (readers : ReaderEvents.Law) (edits : StagedEdits.Law)
    (dirs : DirectoryHeads.Law) (closes : CloseEvents.Law)
    (ok : Ready f x s) (op : Invoke f x s i y t) :
    PhysicalDriver.Invoke (api f) x s i y t ∧ Local f x i y ∧ Head f y := by
  have read := readers f x ok.valid
  have step := (dirs f).2 x ok.valid ok.roots
  have admin := step.2.2.2.1
  have draft := step.2.2.2.2 s
  have done := closes f x s ok.valid ok.service ok.roots
  cases op with
  | read call =>
    let ⟨access, effects⟩ := read.2.1 _ _ call
    exact ⟨.read access, effects, step.2.2.1 _ _ access⟩
  | start slot => exact ⟨.start slot, trivial, step.1⟩
  | failedStart b slot => exact ⟨.failedStart b slot, trivial, admin _ (.failedStart b slot)⟩
  | inspect q v active seen =>
    have checked := (edits _ _ _ _ ok.valid ok.service active).1 q v seen
    exact ⟨.inspect q v active checked.2, trivial, step.2.1⟩
  | openTable active found => exact ⟨.openTable active (read.2.2 _ _ found), trivial, step.2.1⟩
  | forget table active => exact ⟨.forget table active, trivial, admin _ (.forget table active)⟩
  | save b active clean => exact ⟨.save b active clean, trivial, admin _ (.save b active clean)⟩
  | drop n => exact ⟨.drop n, trivial, admin _ (.drop n)⟩
  | delete active mem kept =>
    exact ⟨.delete active mem kept, trivial, admin _ (.delete active mem kept)⟩
  | paginate rows active _ _ sorted =>
    exact ⟨.paginate rows active sorted, trivial, admin _ (.paginate _ active)⟩
  | system root active ops =>
    let ⟨calls, same⟩ := SideWrites.law _ _ _ _ _ _ ops
    have link := (ok.service (ok.valid.writer _ active).issued.2.2.2.2).aligned.memory
    have effects := (calls.actions ok.valid.sound link).1
    exact ⟨.system root active calls same, trivial, admin _ (.system root active effects same)⟩
  | change active edit =>
    exact ⟨StagedEdits.Client.stage edits ok.valid ok.service active edit, trivial,
      (draft _ ok.service active).1 _ _ _ edit⟩
  | restore p root active live reset copy ops =>
    exact ⟨.restore p root active live reset copy ops, trivial,
      (draft _ ok.service active).2 p root _ _ _ _ _ live reset ops⟩
  | commit call =>
    let ⟨commit, head, effects⟩ := done.1 _ _ _ _ _ call
    exact ⟨.commit commit, effects, head⟩
  | cancel call =>
    let ⟨head, effects⟩ := done.2 _ _ _ _ call
    exact ⟨.cancel call, effects, head⟩

theorem law (readers : ReaderEvents.Law) (edits : StagedEdits.Law)
    (dirs : DirectoryHeads.Law) (closes : CloseEvents.Law) : Law := by
  intro f
  have laws := PublicMap.laws f
  constructor
  · intro pool bits init
    have base := (PublicMap.law f).2.1 pool bits init
    exact ⟨base.1, fun _ => base.2, (dirs f).1 pool⟩
  intro x s ok
  have one : ∀ x s, Ready f x s → ∀ i y t, Invoke f x s i y t →
      PhysicalDriver.Invoke (api f) x s i y t ∧ Local f x i y ∧ Ready f y t := by
    intro v a valid input u b op
    let ⟨actual, effects, head⟩ := invoke readers edits dirs closes valid op
    let ⟨step, next⟩ := actual.refine laws valid.valid valid.service
    exact ⟨actual, effects, (step.step.valid laws valid.valid).1, next, head⟩
  refine ⟨one x s ok, ?_⟩
  intro xs y t c d path
  have refined : PhysicalDriver.Run (api f) x s xs y t ∧ Ready f y t ∧
      RangeLog.Trace c (xs.map Driver.Input.event) d ∧
      (RangeLog.Beyond c x → RangeLog.Beyond d y) := by
    induction path with
    | nil => exact ⟨.nil, ok, .nil, fun h => h⟩
    | snoc _ op tick ih =>
      let ⟨actual, _, next⟩ := one _ _ ih.2.1 _ _ _ op
      have step := (actual.refine laws ih.2.1.valid ih.2.1.service).1.step
      rw [List.map_append, List.map_cons, List.map_nil]
      exact ⟨ih.1.snoc actual, next, ih.2.2.1.snoc tick,
        fun h => RangeLog.freshEnd ih.2.1.valid step tick (ih.2.2.2 h)⟩
  have log := (refined.1.refine laws ok.valid ok.service).1.history
  have finish := refined.2.1
  exact ⟨refined.1, log, historyLaw _ _ _ _ _ laws ok.valid log, finish,
    refined.2.2.1, refined.2.2.2, fun _ empty => RangeLog.law _ _ _ _ _ _ _ empty refined.2.2.1 log,
    fun _ => PhysicalDriver.protect laws finish.valid finish.service,
    (GuardOps.law f y finish.valid).2.2⟩

theorem Run.append {z u xs ys c d r} (first : Run f x s xs y t c d)
    (last : Run f y t ys z u d r) : Run f x s (xs ++ ys) z u c r := by
  induction last with
  | nil => rw [List.append_nil]; exact first
  | snoc _ op tick ih => rw [← List.append_assoc]; exact .snoc (ih first) op tick

theorem Run.last {xs c r} (path : Run f x s (xs ++ [i]) y t c r) :
    ∃ z u d, Run f x s xs z u c d ∧ Invoke f z u i y t ∧ RangeLog.Tick d i.event r := by
  generalize eq : xs ++ [i] = rest at path
  cases path with
  | nil => cases (List.append_eq_nil_iff.mp eq).2
  | snoc past op tick =>
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
    exact ⟨_, _, _, past, op, tick⟩

-- No single handle can successfully return two rows at the same
-- prefix. This holds for any choice of bounds at attachment.
theorem Run.progress {xs c r j h l u rev prior back item l' u' rev' side other}
    (path : Run f x s ((xs ++ [.client (.read (.owned j h
        (.row l u rev prior back item)))]) ++ [.client (.read (.owned j h
        (.row l' u' rev' prior side other)))]) y t c r) : False := by
  obtain ⟨_, _, _, before, _, second⟩ := path.last
  obtain ⟨_, _, _, _, _, first⟩ := before.last
  change RangeLog.Tick _ (.read (.owned j h (.row l u rev prior back item))) _ at first
  change RangeLog.Tick _ (.read (.owned j h (.row l' u' rev' prior side other))) _ at second
  cases first with
  | quiet no => cases no
  | other _ no => cases no
  | @row _ _ p _ _ _ _ _ _ =>
    have longer : p.prior ≠ (p.push back item).prior := by
      intro eq
      have equal := congrArg List.length eq
      rw [RangeLog.Position.push, List.length_append, List.length_singleton] at equal
      exact Nat.ne_of_lt (Nat.lt_succ_self _) equal
    exact RangeLog.Client.stale (by
      rw [RangeLog.put, ite_eq_left ⟨rfl, rfl⟩]) longer second

end MVCC.PublicDriver
