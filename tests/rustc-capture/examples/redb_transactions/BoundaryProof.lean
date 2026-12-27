-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Boundary
import LifetimeProof
import GatesProof
import OutcomeProof

namespace MVCC.Isolation
open Reclaim

variable {M : Type} {a : Api M} {x y : World M} {r : Log M}
  {inc : Increment} {s : Snapshot M}

theorem protectedView (ok : Valid a x) (pin : Protects x s) :
    Backed a x.disk s ∧ Protected x.window (userView s) := by
  rcases pin with localView | fallback | guard
  · subst s
    exact ⟨ok.current.backed, .inl rfl⟩
  · subst s
    exact ⟨ok.base.backed, .inr (.inl rfl)⟩
  · exact ⟨(ok.pins _ guard).backed, Witness.protected guard ok.readers⟩

theorem Valid.permissions (ok : Valid a x) (laws : Laws a) (pin : Protects x s) :
    Permissions a x s := by
  let ⟨backed, live⟩ := protectedView ok pin
  let ⟨decisions, route, deletion⟩ := Gates.law.2 _ _ (ok.sound.cow backed.image)
  refine ⟨laws.result backed.tree, decisions, route, deletion, ?_⟩
  intro method freed d run
  exact (run.safe ok.ready ok.sound.inventory).2.2.2.2 _ _ live backed.image

theorem Reading.guard {op : Access} (step : Reading a x op y)
    (ok : Valid a x) (ref : Reflects a x r) : Guard a x y r op := by
  cases step with
  | begin =>
    refine ⟨rfl, Readers.opened _ _, ?_⟩
    rw [← ref.visible]
    exact Readers.installed ok.readers _
  | failed why => exact ⟨rfl, fun n => Readers.failed n why⟩
  | reject => rfl
  | attach _ k atI has _ found =>
    exact ⟨_, atI, has, found, rfl, Readers.attached ok.readers atI k⟩
  | owned _ action atI has kind _ =>
    refine ⟨_, atI, has, kind, ?_, ?_, Readers.delivered ok.readers atI action.output⟩
    · rw [kind]
      cases action <;> rfl
    · rw [kind]
      cases action with
      | otherGet | otherRow =>
        simp [Take.output, Take.parent, Readers.Output.kinds, dependent]
      | _ => exact Readers.atomic _
  | drop h atI has => exact ⟨_, atI, has, Readers.released ok.readers atI h⟩
  | answer _ _ has _ _ => exact ⟨rfl, _, has, ref.guard has⟩

theorem Exit.fitsExtra {w : Draft M} {e : Writers.End} (op : Exit a x w e y)
    (laws : Laws a) (ok : Valid a x) {system failed} (eq : e = .epilogue system failed) :
    fits (w.version.user.id + 1) := by
  induction op with
  | flush data _ _ ih => exact ih (data.stable laws ok).1 eq
  | epilogue _ _ _ active first room _ =>
    rw [extraId (ok.writer _ active) (first.installed laws ok active)] at room
    exact room
  | _ => cases eq

theorem allowed.clean (h : allowed x .deferred) : x.changed = false := by
  let ⟨created, deleted⟩ := h rfl
  rw [World.changed, created, deleted]
  rfl

theorem Exit.permitted {w : Draft M} {e : Writers.End} (op : Exit a x w e y) :
    Outcome.Permitted x.changed e := by
  induction op with
  | flush _ _ _ ih => exact ih
  | early mode _ allow | before mode _ _ allow
  | refused mode _ _ allow | installed mode _ _ _ allow =>
    cases mode with
    | immediate => exact ⟨True.intro, True.intro⟩
    | deferred => exact ⟨True.intro, allow.clean⟩
  | cancel _ _ _ legal => exact ⟨legal, True.intro⟩
  | _ => exact ⟨True.intro, True.intro⟩

theorem History.refusal {es} (path : History a x es y) : Refusal a x es y := by
  intro w live modified
  refine ⟨?_, ?_, .snoc path (.read .reject), ?_⟩
  · rw [CommitCode.changed.2.2, ← World.changed, modified]
  · rw [CommitCode.dispatch.2.1, modified]
    rfl
  · intro u z
    constructor
    · intro op
      have clean : y.changed = false := op.permitted.2
      rw [modified] at clean
      cases clean
    · intro failed op
      have clean : y.changed = false := op.permitted.2
      rw [modified] at clean
      cases clean

theorem Exit.completion {w : Draft M} {e : Writers.End} (op : Exit a x w e y)
    (next : ∀ n, fits (n + 1) → inc n (n + 1))
    (laws : Laws a) (ok : Valid a x) : Completion inc x y w e := by
  let ⟨_, _, _, db, transition, returned⟩ := op.ended laws ok
  refine ⟨?_, ?_, returned, transition, ?_⟩
  · rw [db]
    exact fun err shrink two shrunk => Writers.memory _ _ err shrink two shrunk _
  · rw [db]
    exact Outcome.realized _ _ _ _ op.permitted
  intro system failed eq
  subst e
  rw [db]
  exact next _ (op.fitsExtra laws ok rfl)

theorem Step.checked {e : Event M} (step : Step a x e y)
    (next : ∀ n, fits (n + 1) → inc n (n + 1))
    (laws : Laws a) (ok : Valid a x) (ref : Reflects a x r) :
    Checked inc a x y r e := by
  cases step with
  | read op => exact op.guard ok ref
  | inspect q v active seen => exact ⟨rfl, _, active, rfl, seen, ref.busy active⟩
  | start free => exact ⟨_, rfl, Writers.draft _, next _ free.2.2.1⟩
  | admin job =>
    let ⟨effect, _, same⟩ := job.stable laws ok
    exact ⟨effect.2.2, same⟩
  | change edit =>
    let ⟨effect, readers, privateEdit⟩ := edit.stable laws ok
    refine ⟨privateEdit, ?_⟩
    rw [effect.2.2, readers, ← ref.visible]
    exact Readers.opened _ _
  | finish op => exact op.completion next laws ok

theorem retained {db : Database M} (leaked : db.leak ≠ .clear) : Retained db := by
  have held : Writers.occupied db = true := by
    unfold Writers.occupied
    cases h : db.leak with
    | clear => exact False.elim (leaked h)
    | dependent | openTable => cases db.writer <;> rfl
  rw [Retained, Writers.tryResult, held]
  exact ⟨leaked, rfl, rfl, fun ok => leaked ok.2.2.2⟩

theorem leak_add (l : Leak) (b : Bool) : l.add b ≠ .clear := by
  cases l <;> cases b <;> intro bad <;> cases bad

theorem Step.leaked {e} (step : Step a x e y) (laws : Laws a) (ok : Valid a x)
    (old : x.db.leak ≠ .clear) : y.db.leak ≠ .clear := by
  cases step with
  | start | inspect => exact old
  | read access => cases access <;> exact old
  | change edit => cases edit <;> exact old
  | admin job =>
    cases job with
    | forget table => exact leak_add _ _
    | failedStart issued => cases issued <;> exact old
    | _ => exact old
  | finish done =>
    rw [(done.ended laws ok).2.2.2.1]
    exact old

theorem Publication.closed {w pass b failed} (done : Publication a x w pass b failed y) :
    x.db.leak ≠ .openTable := by
  cases done with
  | done ready => exact ready.closed

theorem Exit.noPublication {w e} (done : Exit a x w e y)
    (leak : x.db.leak = .openTable) : Writers.writes e = false := by
  cases done with
  | flush data => exact False.elim (data.closed leak)
  | installed _ _ _ _ _ first | interrupted _ _ _ first | epilogue _ _ _ _ first =>
    exact False.elim (first.closed leak)
  | _ => rfl

theorem slotLaw : SlotLaw := by
  intro M a x es y laws ok path
  refine ⟨?_, fun _ _ table => retained (leak_add _ table),
    fun h _ _ _ exit => exit.noPublication h⟩
  intro leak
  induction path with
  | nil => exact retained leak
  | snoc prefixPath next ih =>
    exact retained (next.leaked laws (prefixPath.verify laws ok).1 ih.1)

theorem boundaryLaw (next : ∀ n, fits (n + 1) → inc n (n + 1)) :
    BoundaryLaw inc := by
  intro M a x es y laws ok path
  let ⟨current, _, _, ref, _⟩ := path.verify laws ok
  exact ⟨fun _ => current.permissions laws, path.refusal, fun _ _ step =>
    ⟨step.checked next laws current ref, step.record laws current ref⟩⟩

end MVCC.Isolation
