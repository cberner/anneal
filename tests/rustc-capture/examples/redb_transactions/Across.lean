-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import History
import ExitProof

namespace MVCC.Isolation

variable {M : Type} {a : Api M} {x y z : World M}
  {e : Event M} {es fs : List (Event M)}

theorem Across.same (readers : y.db.readers = x.db.readers)
    (kept : ∀ s, x.db.readers.Holds s →
      Frame a.config.links (seed s.root) x.store y.store) :
    Across a x es y := by
  constructor
  · rw [readers]
    exact Nat.le_refl _
  · intro i g _ atI
    rw [readers] at atI
    exact ⟨g, atI, rfl, kept _ ⟨i, g, atI, rfl⟩, fun _ h _ => h⟩
  · intro i h s has _
    rw [World.owns, readers]
    exact has

theorem Across.trans (first : Across a x es y) (second : Across a y fs z) :
    Across a x (es ++ fs) z := by
  refine ⟨Nat.le_trans first.growth second.growth, ?_, ?_⟩
  · intro i g before atI
    let ⟨mid, entry, same, later, users⟩ :=
      second.earlier i g (Nat.lt_of_lt_of_le before first.growth) atI
    let ⟨old, mem, eq, frame, earlier⟩ := first.earlier i mid before entry
    rw [same] at frame
    exact ⟨old, mem, eq.trans same, frame.trans later, fun h active past =>
      earlier h (users h active (Nat.lt_of_lt_of_le past first.growth)) past⟩
  · intro i h s has keep
    have live := first.onward i h s has
      (fun _ mem => keep _ (List.mem_append.mpr (.inl mem)))
    exact second.onward i h s live
      (fun _ mem => keep _ (List.mem_append.mpr (.inr mem)))

-- The event list is arbitrary here because collecting handles keeps
-- *all* prior handles, including handles with unrelated registrations.
theorem Across.collect {i : Nat} {g : Registration M} (ks : List Kind)
    (ok : x.db.readers.Valid) (atI : x.db.readers.active i = some g) :
    Across a x es (x.readers (x.db.readers.collect i g ks)) := by
  induction ks generalizing x g with
  | nil => exact Across.same rfl (fun _ _ => Frame.refl _ _ _)
  | cons k ks ih =>
    have more := Readers.attached ok atI k
    have first : Across a x [] (x.readers (x.db.readers.attach i g k)) := by
      refine ⟨Nat.le_succ _, ?_, fun _ _ _ has _ => more.2.2.1 _ _ _ has⟩
      intro j u _ atJ
      change (x.db.readers.attach i g k).active j = some u at atJ
      dsimp only [Readers.attach] at atJ
      cases Nat.decEq j i with
      | isFalse ne =>
        rw [Readers.write_else _ _ ne] at atJ
        exact ⟨_, atJ, rfl, Frame.refl _ _ _, fun _ m _ => m⟩
      | isTrue eq =>
        subst j
        rw [Readers.write_here] at atJ
        have same := Option.some.inj atJ
        subst u
        refine ⟨_, atI, rfl, Frame.refl _ _ _, ?_⟩
        intro h live past
        cases live with
        | head => exact False.elim (Nat.lt_irrefl _ past)
        | tail _ m => exact m
    exact first.trans (ih more.1 (Readers.extended_active _ i g k))

theorem Reading.across {op : Access} (step : Reading a x op y) (ok : Valid a x) :
    Across a x [.read op] y := by
  cases step with
  | failed | reject | answer =>
    exact Across.same rfl (fun _ _ => Frame.refl _ _ _)
  | begin =>
    have new := Readers.installed ok.readers x.current.user
    refine ⟨Nat.le_succ _, ?_, fun _ _ _ has _ => new.2.2.2.1 _ _ _ has⟩
    intro i g past atI
    cases new.2.2.2.2.2.2 i g atI with
    | inl added => exact False.elim (Nat.ne_of_lt past added.1)
    | inr held => exact ⟨g, held.2, rfl, Frame.refl _ _ _, fun _ m _ => m⟩
  | @attach i g parent k atI _ _ _ =>
    exact Across.collect [k] ok.readers atI
  | owned parent action atI _ _ _ =>
    exact Across.collect action.output.kinds ok.readers atI
  | @drop i g h atI _ =>
    have done := Readers.released ok.readers atI h
    refine ⟨Nat.le_refl _, ?_, ?_⟩
    · intro j u _ atJ
      change (x.db.readers.release i g h).active j = some u at atJ
      cases Nat.decEq j i with
      | isFalse ne =>
        rw [Readers.at_other ne] at atJ
        exact ⟨_, atJ, rfl, Frame.refl _ _ _, fun _ m _ => m⟩
      | isTrue eq =>
        subst j
        have left := Readers.after_release atJ
        refine ⟨_, atI, left.1.symm, Frame.refl _ _ _, ?_⟩
        intro k mem _
        rw [left.2.1] at mem
        exact (Readers.remaining.mp mem).1
    · intro j k s has survives
      apply done.2.1 _ _ _ has
      cases Nat.decEq j i with
      | isFalse ne => exact .inl ne
      | isTrue eq => exact .inr (fun he => survives _ (.head _) ⟨eq, he⟩)

theorem Step.valid (step : Step a x e y) (laws : Laws a) (ok : Valid a x) :
    Valid a y ∧ Across a x [e] y := by
  have privateStep : ∀ {y : World M}, Stable a x y →
      y.db.readers = x.db.readers → Valid a y ∧ Across a x [e] y :=
    fun stable readers => ⟨stable.1, Across.same readers
      (fun _ h => (stable.2.1 _ (.inl h)).1)⟩
  cases step with
  | read access => exact ⟨(access.stable ok).1.1, access.across ok⟩
  | inspect => exact ⟨ok.opened, Across.same rfl (fun _ _ => Frame.refl _ _ _)⟩
  | start free => exact privateStep (ok.start free).1 rfl
  | admin work =>
    have next := work.stable laws ok
    exact privateStep next.1 next.2.1
  | change edit =>
    have next := edit.stable laws ok
    exact privateStep next.1 next.2.1
  | finish exit =>
    let ⟨valid, stays, _, db, _⟩ := exit.ended laws ok
    have same : _ := congrArg Database.readers db
    refine ⟨valid, Across.same same ?_⟩
    intro s guard
    rw [← show _ = x.db.readers from same] at guard
    exact (stays s (.inl guard)).2.1

end MVCC.Isolation
