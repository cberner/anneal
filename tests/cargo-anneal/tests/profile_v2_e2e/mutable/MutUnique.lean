-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutRunSpec
import Init.RCases

namespace MutCursor
open Scan (Data Regs)

variable {g : Target} {u : Transition} {log : List Event}

private def Next (g : Target) (t : Regs) (log : List Event) : Exit → Prop
  | .jump pc | .check _ pc => Reached g (step g.method pc t) log
  | .choice p a b =>
    (p → Reached g (step g.method a t) log) ∧
      (¬p → Reached g (step g.method b t) log)
  | .call m f =>
    ∃ out changes mid s,
      Reached (target m f.args out changes mid) (entry m f.args) log ∧
      resume t f out changes = some s ∧ Reached g (step g.method f.pc s) mid
  | .event site f =>
    ∃ out changes tail s,
      log = ⟨site, f.args, out, changes⟩ :: tail ∧
      resume t f out changes = some s ∧ Reached g (step g.method f.pc s) tail
  | .done v => g.out = v ∧ Scan.outputs t g.watch = some g.changes ∧ g.rest = log

private theorem Reached.next {t e} (h : Reached g (some (t, e)) log) : Next g t log e := by
  cases h with
  | jump h | check _ h => exact h
  | yes p h => exact ⟨fun _ => h, fun no => False.elim (no p)⟩
  | no p h => exact ⟨fun yes => False.elim (p yes), fun _ => h⟩
  | call callee back h => exact ⟨_, _, _, _, callee, back, h⟩
  | event back h => exact ⟨_, _, _, _, rfl, back, h⟩
  | done values => exact ⟨rfl, values, rfl⟩

-- A fixed service transcript determines both the result and the unused
-- suffix. In particular a caller cannot choose how many events to hand
-- to a nested call or resume with a different mutated header.
theorem Reached.unique (first : Reached g u log) :
    ∀ {out changes rest}, Reached ⟨g.method, g.watch, out, changes, rest⟩ u log →
      g.out = out ∧ g.changes = changes ∧ g.rest = rest := by
  induction first with
  | jump _ ih | check _ _ ih => exact fun h => ih h.next
  | yes p _ ih => exact fun h => ih (h.next.1 p)
  | no p _ ih => exact fun h => ih (h.next.2 p)
  | call _ back _ callee ih =>
    intro _ _ _ h
    obtain ⟨_, _, _, _, run, back', tail⟩ := h.next
    obtain ⟨rfl, rfl, rfl⟩ := callee run
    cases Option.some.inj (back.symm.trans back')
    exact ih tail
  | event back _ ih =>
    intro _ _ _ h
    obtain ⟨_, _, _, _, same, back', tail⟩ := h.next
    cases same
    cases Option.some.inj (back.symm.trans back')
    exact ih tail
  | done values =>
    intro _ _ _ h
    obtain ⟨v, vs, rest⟩ := h.next
    exact ⟨v.symm, Option.some.inj (values.symm.trans vs), rest.symm⟩

theorem Run.returns {m args out changes} (h : Run m args out changes log) :
    Returns m args out changes log := by
  refine ⟨h, fun v vs other => ?_⟩
  have same := (other []).unique (h [])
  exact ⟨same.1, same.2.1⟩

end MutCursor
