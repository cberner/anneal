-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Gap
import GapCodeProof
import LifetimeProof

namespace MVCC.Isolation.Gap
open GapCode

variable {M : Type} {a : Api M} {x y : World M} {t : Snapshot M}
  {s : Seek} {i : Nat}

theorem executed (g : Gap) (m : Motion) :
    g.run m = some (g.entry m, g.move m) := by
  rw [run, (GapCode.law.2.2.2 m).2.2]
  rfl

theorem localLaw : Local := by
  constructor
  · intro g m
    refine ⟨executed _ _, ?_, ?_⟩
    · cases g with
      | mk l r =>
        cases m <;> cases l <;> cases r <;>
          simp [move, rows, List.reverse_cons, List.append_assoc]
    · cases g with
      | mk l r =>
        cases m <;> cases l <;> cases r <;>
          simp [entry, Motion.back, Motion.moves, move]
  · rintro ⟨l, r⟩
    constructor
    · cases r with
      | nil => exact fun h => False.elim (h rfl)
      | cons => exact fun _ => ⟨rfl, rfl⟩
    · cases l with
      | nil => exact fun h => False.elim (h rfl)
      | cons => exact fun _ => ⟨rfl, rfl⟩

theorem observed {g : Gap} {store : Store} {r : Root} {m : M}
    (result : Result a store r m) (seen : read a store r s g) :
    g = start a m s := by
  unfold read at seen
  unfold start
  let ⟨left, right⟩ := seen
  have l : g.left =
      ((bounds s).1.map fun b => a.scan m .unbounded b true).getD [] := by
    cases eq : (bounds s).1 with
    | none => rw [eq] at left; exact left
    | some b =>
      rw [eq] at left
      exact Answer.rows.inj ((result _ _).mp left).2
  have r : g.right =
      ((bounds s).2.map fun b => a.scan m b .unbounded false).getD [] := by
    cases eq : (bounds s).2 with
    | none => rw [eq] at right; exact right
    | some b =>
      rw [eq] at right
      exact Answer.rows.inj ((result _ _).mp right).2
  dsimp only
  rw [← l, ← r]

theorem play_snoc (g : Gap) (ms : List Motion) (m : Motion) :
    g.play (ms ++ [m]) = g.play ms ++ [(ms.foldl move g).entry m] := by
  induction ms generalizing g with
  | nil => rfl
  | cons k ks ih =>
    rw [List.cons_append, play, ih, play]
    rfl

theorem Tour.fixed {cursor h ms out} (tour : Tour a x i cursor s ms out y)
    (laws : Laws a) (ok : Valid a x) (held : x.owns i h t) :
    (∃ es, History a x es y) ∧ out = play (start a t.data s) ms := by
  induction tour with
  | begin => exact ⟨⟨[], .nil⟩, rfl⟩
  | @call ms out prev es z u g result next m earlier between has kind seen exec ih =>
    let ⟨⟨_, before⟩, entries⟩ := ih
    have path := before.append between
    let ⟨same, _, read⟩ := (path.lifetime laws ok i h t held).2 cursor u has
    subst u
    have origin := observed read.2.1 seen
    rw [origin, executed] at exec
    have answer := congrArg Prod.fst (Option.some.inj exec)
    refine ⟨⟨_, path⟩, ?_⟩
    rw [entries, play_snoc]
    exact congrArg (fun v => play (start a t.data s) ms ++ [v]) answer.symm

theorem law : Law := by
  refine ⟨GapCode.law, localLaw, ?_⟩
  intro M a x es y laws ok path
  dsimp only
  intro cursor seek ms out z tour
  have result := path.verify laws ok
  have fresh := (Readers.installed result.1.readers y.current.user).2.2.1
  rw [← result.2.2.2.1.visible]
  exact tour.fixed laws result.1.acquire fresh

end MVCC.Isolation.Gap
