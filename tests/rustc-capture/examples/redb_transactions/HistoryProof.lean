-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LogProof

namespace MVCC.Isolation

variable {M : Type} {a : Api M} {x y z : World M} {w : Draft M}
  {e : Event M} {es : List (Event M)} {r : Log M}

theorem Log.finish_idle (r : Log M) (w : Draft M) (endTx : Writers.End) :
    (r.finish w endTx).born = r.born ∧ (r.finish w endTx).pending = none := by
  cases endTx with
  | installed m _ => cases m <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

theorem Exit.record {outcome : Writers.End} (op : Exit a x w outcome y)
    (laws : Laws a) (ok : Valid a x) (ref : Reflects a x r) :
    Log.agrees a r (.finish w outcome) ∧
      Reflects a y (r.record a.table (.finish w outcome)) := by
  let ⟨_, _, ⟨draft, live, same⟩, eq, transition, _⟩ := op.ended laws ok
  have issued := (ok.writer draft live).issued
  have idle := r.finish_idle w outcome
  have header := transition.2.2.2.2.2.2
  have result :
      y.current.user = (r.finish w outcome).visible ∧
      y.base.user = (r.finish w outcome).fallback := by
    rw [World.current, World.base, eq]
    cases outcome with
    | installed m failed =>
      cases m with
      | immediate =>
        dsimp only at header
        rw [header.1, header.2.1]
        exact ⟨rfl, rfl⟩
      | deferred =>
        dsimp only at header
        rw [header.1, header.2.1]
        exact ⟨rfl, ref.durable⟩
    | epilogue root failed =>
      dsimp only at header
      rw [header.1, header.2.1]
      exact ⟨rfl, rfl⟩
    | cancel | before | storageDrop | panicDrop => exact ⟨ref.visible, ref.durable⟩
  have readers := congrArg Database.readers eq
  refine ⟨?_, ref.fixed readers idle.1 result.1 result.2 ?_⟩
  · change r.pending = some (w.version.user.data, a.table.lookup w.version.user.data) ∧
      r.visible.id < w.version.user.id
    rw [← same.2.1, ← same.1, ← ref.visible, issued.2.1]
    exact ⟨ref.busy live, issued.2.2.1⟩
  · rw [Log.fromWorld, eq]
    exact idle.2.symm

theorem Step.record (step : Step a x e y) (laws : Laws a)
    (ok : Valid a x) (ref : Reflects a x r) :
    Log.agrees a r e ∧ Reflects a y (r.record a.table e) := by
  cases step with
  | read op => exact op.record laws ok ref
  | @inspect draft q v active seen =>
    have correct := ((laws.inspect (w := draft) (ok.writer draft active).tree q v).mp seen).2
    refine ⟨⟨_, _, ref.busy active, correct, ?_⟩,
      ref.fixed rfl rfl ref.visible ref.durable ref.writer⟩
    intro k eq
    subst q
    exact correct
  | change op => exact op.record laws ok ref
  | finish op => exact op.record laws ok ref
  | start free =>
    refine ⟨ref.idle free.1, ref.fixed rfl rfl ref.visible ref.durable ?_⟩
    exact congrArg (fun s => some (s.data, a.table.lookup s.data)) ref.visible
  | admin op =>
    let ⟨stable, readers, same⟩ := op.stable laws ok
    refine ⟨True.intro, ref.fixed readers rfl ?_ ?_ (ref.same same)⟩
    · rw [World.current, stable.2.2]; exact ref.visible
    · rw [World.base, stable.2.2]; exact ref.durable

theorem Log.snoc (before : Log.correct a r es)
    (last : Log.agrees a (Log.run a.table r es) e) :
    Log.correct a r (es ++ [e]) := by
  induction es generalizing r with
  | nil => exact ⟨last, True.intro⟩
  | cons x xs ih => exact ⟨before.1, ih before.2 last⟩

theorem run_snoc (a : Api M) (x : World M) (es : List (Event M)) (e : Event M) :
    replay a x (es ++ [e]) = (replay a x es).record a.table e := by
  rw [replay, Log.run, List.foldl_append]
  rfl

-- Induct on the prefix, making the writer's private map agree with
-- independent functional replay at *every* intermediate boundary.
-- No bound on the number of live names, commits or recycled pages.
theorem History.verify (path : History a x es y) (laws : Laws a) (ok : Valid a x) :
    Prefix a x es y := by
  induction path with
  | nil =>
    have init := Reflects.initial ok
    refine ⟨ok, Across.same rfl (fun _ _ => Frame.refl _ _ _), True.intro,
      init, ?_⟩
    intro i h s owned
    exact ⟨init.guard owned, ok.read laws (.inl (Readers.Has.holds owned))⟩
  | snoc earlier next ih =>
    let ⟨ready, across, correct, state, _⟩ := ih
    let ⟨valid, through⟩ := next.valid laws ready
    let ⟨right, after⟩ := next.record laws ready state
    refine ⟨valid, across.trans through, Log.snoc correct right, ?_, ?_⟩
    · rw [run_snoc]
      exact after
    · intro i h s owned
      rw [run_snoc]
      exact ⟨after.guard owned, valid.read laws (.inl (Readers.Has.holds owned))⟩

theorem historyLaw : HistoryLaw :=
  fun _ _ _ _ _ laws ok path => path.verify laws ok

theorem Step.dirty (step : Step a x e y) (marked : x.dirty = true)
    (inside : Within e) :
    y.dirty = true ∧ y.tracker.saves.next = x.tracker.saves.next := by
  cases step with
  | start | finish => cases inside
  | read op => cases op <;> exact ⟨marked, rfl⟩
  | inspect => exact ⟨rfl, rfl⟩
  | change op => cases op <;> exact ⟨rfl, rfl⟩
  | admin op =>
    cases op with
    | save _ _ clean => cases clean.symm.trans marked
    | openTable => exact ⟨rfl, rfl⟩
    | forget table _ => exact ⟨by simp [World.forget, marked], rfl⟩
    | _ => exact ⟨marked, rfl⟩

theorem dirtyLaw : DirtyLaw := by
  intro M a x es y path marked inside
  induction path with
  | nil => exact ⟨marked, rfl⟩
  | snoc _ step ih =>
    have old := ih (fun e h => inside e (List.mem_append.mpr (.inl h)))
    have latest := step.dirty old.1 (inside _ (List.mem_append.mpr (.inr (by simp))))
    exact ⟨latest.1, latest.2.trans old.2⟩

theorem draftLaw : DraftLaw := by
  have mark : DraftCode.Mark := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨⟨mark, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, dirtyLaw⟩, ?_⟩
  intro M a x es y laws ok path w live
  let ⟨valid, _, _, ref, _⟩ := path.verify laws ok
  refine ⟨ref.busy live, ?_⟩
  intro q v
  have seen := laws.inspect (w := w) (valid.writer w live).tree q v
  refine ⟨?_, fun h => .inspect q v live (seen.mpr h)⟩
  intro step
  generalize w.version.user.id = id at step
  cases step with
  | @inspect other _ _ active actual =>
    have same := Option.some.inj (live.symm.trans active)
    subst other
    exact seen.mp actual

namespace ByValue
open Readers.Untyped

theorem distinct {xs : List Handle} (names : xs.Pairwise (fun a b => a.name ≠ b.name))
    {tx h : Handle} (owns : tx ∈ xs) (arg : h ∈ xs) (diff : tx ≠ h) :
    tx.name ≠ h.name := by
  induction names with
  | nil => cases owns
  | cons apart tail ih =>
    cases owns with
    | head =>
      cases arg with
      | head => exact False.elim (diff rfl)
      | tail _ mem => exact apart _ mem
    | tail _ held =>
      cases arg with
      | head => exact Ne.symm (apart _ held)
      | tail _ mem => exact ih held mem

theorem law : Law := by
  intro M a x es y laws ok earlier i g tx j b h reply atI own kind atJ arg name found ops
  have valid := (earlier.verify laws ok).1.readers
  have separate : j = i → tx.name ≠ h.name := by
    intro same
    subst j
    have eq := Option.some.inj (atJ.symm.trans atI)
    subst b
    refine distinct (valid _ _ atI).2.2.1 own arg ?_
    intro eq
    subst h
    rw [kind] at name
    exact name
  have alias : j = i → Readers.rest b h ≠ [] := by
    intro same empty
    have eq := Option.some.inj (atJ.symm.trans (same ▸ atI))
    subst b
    have keeps : tx ∈ Readers.rest g h := Readers.remaining.mpr ⟨own, separate same⟩
    rw [empty] at keeps
    cases keeps
  let ⟨t, _, result⟩ := Readers.Untyped.law M _ valid i g j b h reply atI atJ arg alias
  let u := y.readers (Readers.collect y.db.readers i g (kinds reply))
  have first : Reading a y (lookup y.db.readers.next i tx reply) u := by
    cases reply with
    | missing | failed => exact .reject
    | found =>
      exact .attach tx .untyped atI own (by rw [kind]; exact True.intro) (found rfl)
  let ⟨current, now, live, _, eq, _⟩ := result.drop
  have last : Reading a u (.drop j h) (y.readers t) := by
    rw [eq]
    exact .drop h now live
  have path : History a x ops (y.readers t) :=
    .snoc (.snoc earlier (.read first)) (.read last)
  have holds := result.kept i tx g.snap ⟨g, atI, own, rfl⟩
  cases Nat.decEq j i with
  | isTrue eq =>
    exact ⟨_, path, path.verify laws ok, holds (.inr (separate eq)), result⟩
  | isFalse ne =>
    exact ⟨_, path, path.verify laws ok, holds (.inl (Ne.symm ne)), result⟩

end ByValue

end MVCC.Isolation
