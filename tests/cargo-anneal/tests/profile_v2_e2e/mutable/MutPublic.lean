-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutBasic

namespace MutCursor
open Spec
open Scan (Data ok unit flag)

theorem inspection : Inspect := by
  intro d s t log
  constructor
  · intro v read
    apply Run.returns
    intro rest
    cases d <;> exact .call (usable s _) rfl (.call (read rest) rfl (.done rfl))
  · intro e read
    apply Run.returns
    intro rest
    cases d <;> exact .call (usable s _) rfl (.call (read rest) rfl (.done rfl))

theorem changeGap : Change := by
  intro b d s t log
  constructor
  · intro u next flush
    constructor
    · intro v action
      apply Run.returns
      intro rest
      rw [List.append_assoc]
      cases b <;> cases d <;> exact .call (usable s _) rfl
        (.call (flush _) rfl (.call (action rest) rfl (.done rfl)))
    · intro e action
      apply Run.returns
      intro rest
      rw [List.append_assoc]
      cases b <;> cases d <;> exact .call (usable s _) rfl
        (.call (flush _) rfl (.call (action rest) rfl (.done rfl)))
  · intro e flush
    apply Run.returns
    intro rest
    rw [List.append_assoc]
    cases b <;> cases d <;> exact .call (usable s _) rfl
      (.call (flush _) rfl (.call (latch t e rest) rfl (.done rfl)))

theorem insertEntry : Insert := by
  intro d s e
  have test := (lengths e.1.length e.2.length).1
  constructor
  · intro why bad
    rw [bad] at test
    apply Run.returns
    intro rest
    cases d <;> exact .call (usable s _) rfl (.call (test rest) rfl (.done rfl))
  · intro good t log
    rw [good] at test
    constructor
    · intro b addRow
      apply Run.returns
      intro rest
      cases d <;> cases b <;> exact .call (usable s _) rfl
        (.call (test _) rfl (.call (addRow rest) rfl (.done rfl)))
    · intro why error
      apply Run.returns
      intro rest
      rw [List.append_assoc, List.append_assoc]
      cases d <;> exact .call (usable s _) rfl
        (.call (test _) rfl (.call (error _) rfl (.call (latch t why rest) rfl (.done rfl))))

private def Finalize (s : State) (failed : Bool) (out : Data) (t : State) (log : List Event) :=
  ∀ closed, Run .finish [.mutable (s.publicValue failed closed)] out
    [t.publicValue failed closed] log

private theorem finishes {s failed out t log} (finish : Finalize s failed out t log) :
    Finished s failed out t log := by
  have closed : Run .dropCursor [.mutable (t.publicValue failed true)] unit
      [t.publicValue failed true] [] := fun _ => .done rfl
  have drop : Run .dropCursor (publicArgs s failed []) unit
      [t.publicValue failed false] log :=
    fun rest => .call (finish false rest) rfl (.done rfl)
  refine ⟨Run.returns ?_, ?_, drop.returns⟩ <;>
    exact fun rest => .call (finish true rest) rfl (.call (closed rest) rfl (.done rfl))

theorem finalization : Finish := by
  intro s failed t log
  constructor
  · intro finish
    apply finishes
    intro closed rest
    rw [List.append_assoc]
    cases t with
    | mk r p b k bad =>
      cases bad
      · exact .call (finish _) rfl
          (.call (poisoned ⟨r, p, b, k, false⟩ rest) rfl (.done rfl))
      · exact .call (finish _) rfl
          (.call (poisoned ⟨r, p, b, k, true⟩ _) rfl (.event rfl (.done rfl)))
  · intro e finish
    apply finishes
    intro closed rest
    rw [List.append_assoc]
    exact .call (finish _) rfl (.event rfl (.done rfl))

theorem wrappers : Wrappers :=
  ⟨both, fun _ _ _ _ _ h => h.returns, lengths, blocked,
    inspection, changeGap, insertEntry, finalization⟩

end MutCursor
