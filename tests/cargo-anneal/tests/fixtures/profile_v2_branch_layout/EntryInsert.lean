-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryUnique

namespace Direct
open Dispatch Spec TreeFlow TreeFlow.Grow PageLog PlanDelete

-- The two monomorphizations each use the same type for K and V.
-- The four width calls on the empty path agree for that reason.
theorem created {b : Instance} (code : b.code = Calls.insertCode)
    (c : Config) (q : Page) (k v page : Bytes)
    (widths : c.keyWidth = c.valueWidth) : create b c q k v page := by
  cases c with
  | mk size kw vw lt =>
    change kw = vw at widths
    subst vw
    apply returns
    rw [code]
    exact .jump rfl (.jump rfl (.call rfl (.call rfl (.call rfl (
      .call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl (
      .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .call rfl (.jump rfl (.call rfl (.call rfl (.jump rfl (
      .jump rfl (.done rfl)))))))))))))))))))))

-- A missing old guard takes the checked increment, even when
-- splitting. A replacement retains the length on both paths.
theorem keep {b : Instance} (code : b.code = Calls.insertCode)
    (a : Source) (x : Child) (g : Data) (old : Option Data)
    (size : old = none → a.n + 1 < 2 ^ 64) :
    promote b a ⟨x, none, g, old⟩ x := by
  apply returns
  rw [code]
  cases old with
  | none =>
    have positive := Nat.not_le_of_lt (size rfl)
    exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
      .jump rfl (.check rfl positive (.jump rfl (.jump rfl (.call rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.done rfl)))))))))))))))))))
  | some _ =>
    exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.done rfl))))))))))))))))))

theorem split {b : Instance} (code : b.code = Calls.insertCode)
    (a : Source) (x y : Child) (k : Bytes) (g : Data) (old : Option Data)
    (q : Page) (size : old = none → a.n + 1 < 2 ^ 64) :
    promote b a ⟨x, some (k, y), g, old⟩ (q, stale) := by
  apply returns
  rw [code]
  cases old with
  | none =>
    have positive := Nat.not_le_of_lt (size rfl)
    exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
      .jump rfl (.check rfl positive (.jump rfl (.jump rfl (.jump rfl (
      .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .call rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
      .call rfl (.drop rfl (.drop rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.done rfl)))))))))))))))))))))))))))))))))
  | some _ =>
    exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.call rfl (
      .call rfl (.call rfl (.call rfl (.call rfl (.call rfl (
      .jump rfl (.jump rfl (.jump rfl (.call rfl (.call rfl (
      .drop rfl (.drop rfl (.jump rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.done rfl))))))))))))))))))))))))))))))))

end Direct
