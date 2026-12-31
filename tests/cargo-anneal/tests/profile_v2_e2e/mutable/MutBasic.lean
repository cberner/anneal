-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutWrapperSpec
import MutUnique
import Init.Data.List.Lemmas

namespace MutCursor
open Spec
open Scan (Data unit ok err absent present query flag)

theorem both : Both :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem lengths : Lengths := by
  intro k v
  apply Run.returns
  intro rest
  unfold invalid
  by_cases value : 3221225472 < v
  · rw [ite_eq_left value]
    exact .event rfl (.event rfl (.yes value (.done rfl)))
  rw [ite_eq_right value]
  by_cases key : 3221225472 < k
  · rw [ite_eq_left key]
    exact .event rfl (.event rfl (.no value (.yes key (.done rfl))))
  rw [ite_eq_right key]
  have fits : ¬ 2 ^ 64 ≤ v + k :=
    Nat.not_le_of_gt (Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.le_of_not_lt value) (Nat.le_of_not_lt key)) (by decide))
  by_cases total : 4026531840 < v + k
  · rw [ite_eq_left total]
    exact .event rfl (.event rfl (.no value (.no key
      (.check fits (.yes total (.check fits (.done rfl)))))))
  rw [ite_eq_right total]
  exact .event rfl (.event rfl (.no value (.no key
    (.check fits (.no total (.done rfl))))))

theorem usable (s : State) : Run .usable [.shared s.live] accepted [] [] :=
  fun _ => .done rfl

theorem blocked (s : State) : Blocked s := by
  have failed : Run .usable [.shared s.failed] prior.result [] [] := fun _ => .done rfl
  constructor
  · intro m h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply Run.returns <;> intro rest <;>
      exact .call (failed rest) rfl (.done rfl)
  · intro m h k v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      apply Run.returns <;> intro rest <;>
      exact .call (failed rest) rfl (.done rfl)

theorem poisoned (s : State) :
    Run .poisoned [.shared s.inner] (flag s.poisoned) [] [] :=
  fun _ => .done rfl

theorem latch (s : State) (e : Error) :
    Run .latch [.mutable s.live, e.value] e.value [s.failed] (poisonLog s) := by
  cases s with
  | mk r p b k bad =>
    let t : State := ⟨r, p, b, k, true⟩
    let u : State := ⟨r, p, b, k, false⟩
    intro rest
    cases bad
    · exact .call (poisoned u rest) rfl (.done rfl)
    · exact .call (poisoned t (poisonTx :: rest)) rfl (.event rfl (.done rfl))

end MutCursor
