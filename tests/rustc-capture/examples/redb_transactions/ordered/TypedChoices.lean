-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedCallsClient

namespace MVCC.TypedCalls
open MirView

def Preserved (input : List Nat) : State → Prop
  | .next _ _ ds log => choices log ds = input
  | .returned log _ | .stopped _ log _ => choices log [] = input
  | .refused => True

theorem statements (pc env log ss ds) :
    choices (execute pc env log ss).2 ds = choices log ds := by
  induction ss generalizing env log with
  | nil => rfl
  | cons op ss ih =>
    rw [execute, ih]
    rfl

theorem edge (input pc env log ds dest) (ok : choices log ds = input) :
    Preserved input (transfer pc env ds log none dest) := by
  cases dest with
  | call fn args place target =>
    cases target with
    | none => trivial
    | some => exact ok
  | switch a branches other =>
    dsimp only [transfer]
    split
    · exact ok
    · cases ds with
      | nil => trivial
      | cons k rest =>
        dsimp only
        split
        · exact ok
        · trivial
  | done => cases ds <;> first | exact ok | trivial
  | unreachable => trivial
  | _ => exact ok

theorem single (b input s) (ok : Preserved input s) : Preserved input (advance b none s) := by
  cases s with
  | next pc env ds log =>
    dsimp only [advance, step]
    cases fetch b pc with
    | none => trivial
    | some blk => exact edge _ _ _ _ _ _ ((statements _ _ _ _ _).trans ok)
  | _ => exact ok

theorem twiceKeeps {input} {f : State → State}
    (pres : ∀ s, Preserved input s → Preserved input (f s))
    (s) (ok : Preserved input s) : Preserved input (twice f s) := by
  have next := pres s ok
  rw [twice]
  cases eq : f s <;> rw [eq] at next <;> first | exact next | exact pres _ next

theorem eightKeeps {input} {f : State → State}
    (pres : ∀ s, Preserved input s → Preserved input (f s)) :
    ∀ s, Preserved input s → Preserved input (twice (twice (twice f)) s) :=
  twiceKeeps (twiceKeeps (twiceKeeps pres))

theorem allChunks (b n input s) (ok : Preserved input s) :
    Preserved input (native b n s) := by
  induction n generalizing s with
  | zero => exact ok
  | succ _ ih =>
    exact ih _ (eightKeeps (eightKeeps (eightKeeps (single b input))) s ok)

theorem recovered {n ds b} {t : Call} (ran : native b n (entry 0 ds) = t.exit) :
    t.path = ds ∧ At b t n := by
  have intact := allChunks b n ds (entry 0 ds) rfl
  rw [ran] at intact
  have eq : t.path = ds := intact
  exact ⟨eq, by rw [At, eq, ran]⟩

end MVCC.TypedCalls
