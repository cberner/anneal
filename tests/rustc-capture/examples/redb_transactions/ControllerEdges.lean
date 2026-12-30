-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ControllerPath

namespace ControllerPath
open MirView

variable {Mem : Type} {m : Machine Mem} {holds : Flow.Env → Mem → Prop}
  {x y : Mem} {e : Flow.Env}

def position (pc : Option Nat) (ds : List Nat) (e : Flow.Env) (log : Trail) :=
  match pc with
  | some i => State.next i e ds log
  | none => State.returned log e

theorem constant (arms : List (Nat × Nat)) (other n : Nat)
    (one : arms.all (fun kv => kv.2 == other) = true) :
    Flow.select n other arms = other := by
  induction arms with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨same, later⟩ := Bool.and_eq_true_iff.mp one
    rw [Flow.select]
    split
    · exact beq_iff_eq.mp same
    · exact ih later

theorem possible (model : Models m holds) (env : holds e x) {a n}
    (read : m.scalar x a = some n) : Flow.possible (operand e a) n = true := by
  cases origin : operand e a with
  | lit k => exact beq_iff_eq.mpr (model.literal _ _ _ _ _ env origin read)
  | _ => rfl

theorem successor (model : Models m holds) (env : holds e x) {edge value next}
    (go : Successor m x edge value next) (pc log ds)
    (last : next = none → ds = []) :
    transfer pc e ((fork edge value).toList ++ ds) log none edge =
      position next ds (bindResult e pc edge) (.snoc log pc e (.transfer edge (fork edge value))) := by
  cases go with
  | done => rw [last rfl]; rfl
  | branch read =>
    rename_i a arms other n
    dsimp only [transfer, fork]
    cases flag : arms.all (fun kv => kv.2 == other) with
    | true => rw [constant _ _ n flag]; rfl
    | false =>
      change (if Flow.possible (operand e a) n then
        State.next (Flow.select n other arms) e ds
          (.snoc log pc e (.transfer (.switch a arms other) (some n)))
        else .refused) = _
      rw [possible model env read]
      rfl
  | _ => rfl

theorem nil {b vs z} (tail : Run b m none x vs z) : vs = [] := by
  cases tail
  rfl

theorem edge (model : Models m holds) (env : holds e x)
    {edge value next pc} (go : Successor m x edge value next)
    (performed : m.perform pc (.edge edge) x y) :
    holds (bindResult e pc edge) y ∧
      action m holds pc e (.transfer edge (fork edge value)) x y :=
  ⟨model.transfer _ _ _ _ _ env performed, env, performed, value, next, go, rfl⟩

end ControllerPath
