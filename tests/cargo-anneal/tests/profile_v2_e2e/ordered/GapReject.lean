-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GapCalls

namespace InsertRun
open Spec Dispatch Trusted.MirAst Trusted.MirSemantics

def low (order : Compare) (q : Bytes) : Option Entry → Bool
  | none => false
  | some e => match order q e.1 with
    | .greater => false
    | _ => true

def high (order : Compare) (q : Bytes) : Option Entry → Bool
  | none => false
  | some e => match order q e.1 with
    | .less => false
    | _ => true

-- An absent predecessor goes straight to the upper test. A failed
-- lower comparison returns without asking for the next key.
private theorem run (tb fixed : Bool) (s : State) (k : Bytes)
    (f : Invoke)
    (order : ∀ y, Point.typed fixed y →
      f (if fixed then 8 else 6) [.bytes k, .bytes y] =
        some (Point.comparison (cmp fixed k y)))
    (a b : Option Entry)
    (ha : ∀ e, a = some e → Point.typed fixed e.1)
    (hb : ∀ e, b = some e → Point.typed fixed e.1)
    (next : f 7 [s.receiver a] = some (key b)) :
    call (program tb) f (if fixed then 3 else 2)
      [s.receiver a, .bytes k] =
      some (flag (low (cmp fixed) k a || high (cmp fixed) k b)) := by
  cases a with
  | none =>
    cases b with
    | none => cases tb <;> cases fixed <;> exact resume next rfl
    | some y =>
      have upper := order y.1 (hb _ rfl)
      simp only [high]
      cases h : cmp fixed k y.1 <;> rw [h] at upper <;>
        cases tb <;> cases fixed <;> exact resume next (resume upper rfl)
  | some x =>
    have lower := order x.1 (ha _ rfl)
    simp only [low]
    cases h : cmp fixed k x.1 <;> rw [h] at lower
    · cases tb <;> cases fixed <;> exact resume lower rfl
    · cases tb <;> cases fixed <;> exact resume lower rfl
    · cases b with
      | none => cases tb <;> cases fixed <;> exact resume lower (resume next rfl)
      | some y =>
        have upper := order y.1 (hb _ rfl)
        simp only [high]
        cases u : cmp fixed k y.1 <;> rw [u] at upper <;>
          cases tb <;> cases fixed <;> exact resume lower (resume next (resume upper rfl))

theorem rejects (tb fixed : Bool) (s : State) (k : Bytes)
    (hk : Point.typed fixed k)
    (ok : ∀ e, e ∈ s.rows → Point.typed fixed e.1) :
    Rejects (program tb) fixed s k
      (low (cmp fixed) k s.before.getLast? || high (cmp fixed) k s.after.head?) :=
  run tb fixed s k (services (program tb))
    (fun y => compared tb fixed k y hk) _ s.after.head?
    (fun _ h => ok _ (List.mem_append_left _ (List.mem_of_getLast? h)))
    (fun _ h => ok _ (List.mem_append_right _ (List.mem_of_head? h)))
    (peeks tb s).2.2

end InsertRun
