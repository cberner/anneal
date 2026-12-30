-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableReadSpec
import FlowVerify
import Init.Data.List.Lemmas

namespace TableRead
open Spec Dispatch Trusted.MirAst

theorem uniqueRun {p i ask args x y} (det : Point.Functional ask)
    (a : RunAt p i ask args x) (b : RunAt p i ask args y) : x = y := by
  obtain ⟨_, atSlot, _, _, run⟩ := a
  obtain ⟨_, same, _, _, other⟩ := b
  cases Option.some.inj (atSlot.symm.trans same)
  exact Point.Full.unique det run other

private theorem bind {ask} (det : Point.Functional ask) (p : Program) (i : Nat) :
    Point.Functional (call p i ask) :=
  fun _ _ _ _ a b => uniqueRun det a.2 b.2

private theorem single (p : Program) (fixed : Bool) :
    Point.Functional (lengthCalls p fixed) :=
  bind (bind (fun _ _ _ _ f => False.elim f) p _) p _

private theorem returnsLength {p fixed n} {fields : List Data} (name : Data)
    (run : lengthCalls (program p) fixed (if fixed then 31 else 30)
      [.fields fields] (Point.ok (.word n))) :
    Length (program p) fixed (table name (.fields fields))
      (Point.ok (.word n)) := by
  cases p <;> cases fixed <;>
    exact ⟨_, rfl, rfl, rfl, [Event.call _ _ _],
      .tick rfl .call (.done rfl rfl), .cons run .nil⟩

private theorem returnsEmpty {tb fixed n} {xs : List Data}
    (run : Length (program tb) fixed (.fields xs) (Point.ok (.word n))) :
    IsEmpty (program tb) fixed (.fields xs) (Point.ok (.test (n = 0))) := by
  cases tb <;> cases fixed <;>
    exact ⟨_, rfl, rfl, rfl, [Event.call _ _ (Point.ok (.word n))],
      .tick rfl .call (.tick rfl .jump (.tick rfl .jump
        (.tick rfl .jump (.tick rfl .jump (.done rfl rfl))))),
      .cons ⟨rfl, run⟩ .nil⟩

private theorem metadata {tb fixed} {t : List Data} (xs : List Entry)
    (run : Length (program tb) fixed (.fields t) (Point.ok (.word xs.length))) :
    Metadata (program tb) fixed (.fields t) xs := by
  have det := single (program tb) fixed
  have empty := returnsEmpty run
  rw [List.length_eq_zero_iff] at empty
  exact ⟨fun _ => ⟨fun r => uniqueRun det r run, fun eq => eq.symm ▸ run⟩,
    fun _ => ⟨fun r => uniqueRun (bind det _ _) r empty, fun eq => eq.symm ▸ empty⟩⟩

theorem empty (tb fixed : Bool) (name hint : Data) :
    Metadata (program tb) fixed
      (table name (Point.receiver hint Point.absent Point.absent)) [] := by
  apply metadata
  apply returnsLength
  cases tb <;> cases fixed <;>
    exact ⟨rfl, _, rfl, rfl, rfl, [], .tick rfl .jump (.done rfl rfl), .nil⟩

theorem live (tb fixed : Bool) (name : Data) (req : Point.ReadArgs)
    (r : Point.Snapshot) (xs : List Entry) :
    Metadata (program tb) fixed
      (table name (Point.cached req r xs.length)) xs := by
  apply metadata
  apply returnsLength
  cases tb <;> cases fixed <;>
    exact ⟨rfl, _, rfl, rfl, rfl, [Event.call _ _ (.word xs.length)],
      .tick rfl .call (.done rfl rfl),
      .cons ⟨rfl, _, rfl, rfl, rfl, [], .done rfl rfl, .nil⟩ .nil⟩

end TableRead
