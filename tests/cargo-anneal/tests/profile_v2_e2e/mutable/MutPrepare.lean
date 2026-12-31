-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutEnsure
import MutSearch

namespace MutCursor
open Spec
open Scan (Data ok absent flag)

variable {a : Profile} {i : Image} {pos : Data} {l r : List Entry}

def Prepared (a : Profile) (i : Image) (allow : Permit) (d : Side) (pos : Data)
    (l r : List Entry) (e : Error) :=
  (d.spent l r ∧ ∃ log, Visit a i allow d pos pos (ok (flag false)) log) ∨
  (∃ t x log, i.view = some t ∧ Scan.AtGap a.cfg i.db i.height t x l r ∧
    d.has x ∧ Visit a i allow d pos (position x) (ok (flag true)) log) ∨
  ∃ next log, Visit a i allow d pos next e.result log

private theorem has {d : Side} {x : Scan.Focus} :
    d.has x ↔ Scan.Has d.order x.tip := by cases d <;> exact Iff.rfl

-- The second iteration on a successful advance stays in the new
-- leaf. In particular the mutable loop cannot spin on an empty leaf.
theorem prepare (valid : Valid a i) (path : At a i pos l r)
    (allow : Permit) (d : Side) (e : Error) : Prepared a i allow d pos l r e := by
  cases path with
  | empty => exact .inl ⟨by cases d <;> rfl, _, .empty⟩
  | @live db h t x l r path =>
    let w := a.world db allow
    have small := Nat.le_of_lt (Point.height valid.1 valid.2)
    have depth := Scan.AtGap.depth (w := w) path small
    cases Scan.settle (w := w) a.order (a.route _ _) path d.order with
    | inl stop =>
      obtain ⟨spent, how⟩ := stop
      cases how with
      | endTree no up =>
        refine .inl ⟨?_, _, .edge (fun yes => no (has.mp yes)) (Scan.move_end up depth [])⟩
        cases d <;> exact spent
    | inr ready =>
      obtain ⟨y, how, available, newPath⟩ := ready
      cases how with
      | stay yes => exact .inr (.inl ⟨_, _, _, rfl, path, has.mpr yes, .localRow (has.mpr yes)⟩)
      | cross no step yes =>
        have depth' := Scan.AtGap.depth (w := w) newPath small
        have exhausted : ¬d.has x := fun h => no (has.mp h)
        cases Scan.move_leaf step depth depth' [] with
        | inl ok =>
          obtain ⟨_, trace⟩ := ok
          exact .inr (.inl ⟨_, _, _, rfl, newPath, has.mpr yes,
            .cross exhausted trace (has.mpr yes)⟩)
        | inr fail =>
          obtain ⟨_, _, stack, denied, trace⟩ := fail
          refine .inr (.inr ⟨_, _, .fault (path := stack) exhausted denied ?_ e⟩)
          exact trace

theorem Visit.unreliable {d next log} {e : Error}
    (h : Visit a i reliable d pos next e.result log) : False := by
  generalize eq : e.result = out at h
  cases h with
  | fault _ no => cases no
  | _ => cases eq

end MutCursor
