-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Driver
import DispatchProof

namespace MVCC.Isolation.Driver

variable {M : Type} {a : Api M} {x y : World M} {xs : List (Input M)}
  {i : Input M} {inc : Increment}

theorem Invoke.step (op : Invoke a x i y) :
    Step a x i.event y := by
  cases op with
  | client s _ => exact s
  | commit c => exact .finish c.exit.2
  | cancel r => exact .finish r.exit

theorem Run.history (path : Run a x xs y) : History a x (xs.map Input.event) y := by
  induction path with
  | nil => exact .nil
  | snoc _ op ih =>
    rw [List.map_append]
    exact ih.snoc op.step

theorem Invoke.response (op : Invoke a x i y)
    (next : ∀ n, fits (n + 1) → inc n (n + 1))
    (laws : Laws a) (ok : Valid a x) : Response inc a x y i := by
  cases op with
  | client _ ordinary => exact ordinary
  | cancel r => exact ((dispatchLaw _ _ _ _ _ laws ok).2 _ r).2
  | @commit w quick req z c =>
    let ⟨_, effects, seen⟩ := (dispatchLaw _ _ _ _ _ laws ok).1 _ _ c
    refine ⟨effects, seen, ?_⟩
    intro cfg sweep eq
    subst req
    cases c with
    | flush data call =>
      cases call with
      | durable b _ ready _ room post =>
        have valid := (data.stable laws ok).1
        have installed := (Publication.done (failed := false) ready).installed laws valid rfl
        have eq := extraId (valid.writer _ rfl) installed
        apply next
        exact eq ▸ room

theorem law (next : ∀ n, fits (n + 1) → inc n (n + 1)) : Law inc := by
  refine ⟨⟨preLaw, scanLaw, Loops.law⟩, postLaw, dispatchLaw, ?_⟩
  intro M a x xs y laws ok run es r
  have history := run.history
  have prefixOk := history.verify laws ok
  let ⟨lifetime, isolated⟩ := isolationLaw _ _ _ _ _ laws ok history
  let ⟨permissions, _, checked⟩ := boundaryLaw next _ _ _ _ _ laws ok history
  exact ⟨history, prefixOk, lifetime, isolated, permissions,
    fun _ _ op => ⟨op.response next laws prefixOk.1, checked _ _ op.step⟩⟩

end MVCC.Isolation.Driver
