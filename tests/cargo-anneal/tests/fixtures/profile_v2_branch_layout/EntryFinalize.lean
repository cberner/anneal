-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryRepairSpec
import Init.Data.List.Nat.TakeDrop

namespace Direct.Repair
open Spec Dispatch TreeFlow TreeFlow.RemovePath
open PageLog PlanDelete BuilderBudget

theorem linked (b : Bool) :
    Linked b (if b then ByteProgram.program else WordProgram.program) := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem finished (b : Bool) {c d a r rs} (h : Finalize c d a r rs) :
    Finished b c a r := by
  cases h with
  | child x only =>
    cases b <;> exact .call rfl (.jump rfl (.jump rfl
      (.jump rfl (.jump rfl (.done rfl rfl)))))
  | save under =>
    have div : ¬(3 : Nat) = 0 := by decide
    cases b <;> exact .call rfl (.jump rfl (.call rfl (.check rfl div
      (.yes rfl under.2 (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.done rfl rfl)))))))))
  | build _ big g _ =>
    have div : ¬(3 : Nat) = 0 := by decide
    have large := Nat.not_lt_of_ge big
    cases b <;> exact .call rfl (.jump rfl (.call rfl (.check rfl div
      (.no rfl large (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.call rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
      (.done rfl rfl))))))))))))))

-- Use two shorter reductions for a lookup near the end of this
-- 484-block function. Keep the original pc and captured statements.
theorem late {b : Trusted.MirAst.Body} {s t : Regs} {next} (i : Nat)
    (h : (do
      let block ← (b.basicBlocks.drop 256)[i]?
      Dispatch.finish (← statements s block.statements) block.terminator) =
        some (t, Exit.jump next)) :
    Dispatch.step b (256 + i) s = some (t, Exit.jump next) := by
  rw [List.getElem?_drop] at h
  exact h

theorem lateCall {b : Trusted.MirAst.Body} {s t : Regs} {id args dst next} (i : Nat)
    (h : (do
      let block ← (b.basicBlocks.drop 256)[i]?
      Dispatch.finish (← statements s block.statements) block.terminator) =
        some (t, Exit.invoke id args dst next)) :
    Dispatch.step b (256 + i) s = some (t, Exit.invoke id args dst next) := by
  rw [List.getElem?_drop] at h
  exact h

private theorem kept (b : Bool) (q : Page) (x : Data) :
    Run (repair b) x 446
      (pack [(0, x), (4, subtree q), (852, .word 0)]) [] := by
  cases b <;> exact .jump rfl (.jump rfl
    (.jump (late 226 rfl) (.done rfl rfl)))

theorem updated (b : Bool) (r : Redirect) (own : Bool)
    (call : Replace b r own) : Updated b r own := by
  refine ⟨call, ?_⟩
  unfold Redirect.answer
  cases flag : r.copied own
  · cases b <;> refine .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.jump rfl (.jump rfl (.trim [0, 4, 852] ?_)))))))))
    · exact kept false r.child _
    · exact kept true r.child _
  · cases b <;> refine .call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (
      .jump rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl (.trim [0, 4, 852] ?_))))))))))
    · exact kept false r.child _
    · exact kept true r.child _

end Direct.Repair
