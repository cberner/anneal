-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryReplaySpec
import Init.Data.List.Lemmas

namespace Direct.Replay
open Spec Dispatch TreeFlow PlanDelete TreeFlow.RemovePath

-- An arbitrary execution using the same primitive replies must
-- return the cell found by the checked execution.
theorem Ended.unique {byte b es x} (h : Ended byte b es x) :
    ∀ {y}, Ended byte b es y → y = x := by
  induction h with
  | jump _ ih => intro y other; cases other with | jump next => exact ih next
  | call _ ih => intro y other; cases other with | call next => exact ih next
  | check _ _ ih => intro y other; cases other with | check _ next => exact ih next
  | yes ok _ ih =>
    intro y other
    cases other with
    | yes _ next => exact ih next
    | no bad _ => exact False.elim (bad ok)
  | no bad _ ih =>
    intro y other
    cases other with
    | no _ next => exact ih next
    | yes ok _ => exact False.elim (bad ok)
  | done x =>
    intro y other
    cases other with
    | done z => exact Option.some.inj (z.symm.trans x)

theorem empty (byte : Bool) (c : Config) (n : Nat) (g : Page) (old : Data) :
    Stored byte c n .empty g old absent := by
  cases byte <;> exact .jump (.jump (.jump (.done rfl)))

theorem keep (byte : Bool) (c : Config) (n : Nat) (g q : Page) (old : Data) :
    Stored byte c n (.tree q) g old (present (header q 999 n)) := by
  cases byte <;> exact .jump (.call (.jump (.jump (.done rfl))))

theorem promote (byte : Bool) (c : Config) (n : Nat) (g : Page) (x : Child) (old : Data) :
    Stored byte c n (.child x) g old (present (header x.1 x.2.toNat n)) := by
  cases byte <;> exact .jump (.call (.jump (.jump (.done rfl))))

open Direct.Publish (complete leaf read push build branch)

private abbrev At (byte : Bool) (root : Data) (i : Nat) (s : Regs) (es : List Event) :=
  Ended byte (tick byte i s) es root

private abbrev BuildAt (byte : Bool) (root : Data) (ts : List Event) (i : Nat)
    (s : Regs) (es : List Event) :=
  Ended byte (tick byte i s) (es ++ ts) root

-- The second count and subtraction occur after the builder returns.
-- The branch that checks the resulting length has to agree with the
-- earlier capacity calculation before the helper can publish a root.
private theorem checked (byte : Bool) (a : Cut) (tag : Nat) (u old : Data)
    (pos : ¬a.n < a.ids.length) :
    let sel := Data.tagged tag [u]
    Ended byte (stepAt byte 68 (pack [(1, helper a.c), (2, pendingLeaf a.page sel),
        (3, .word a.kept), (10, .bytes a.page), (11, sel), (12, a.rd),
        (39, writable a.q), (1000, old)]))
      ([.call 50 [a.rd] (.word a.n),
        Event.call 115 [sel] (.word a.ids.length)] ++
        complete byte a.q a.kept ++ [.call 20 [.bytes a.page] unit]) (present (header a.q 999 a.kept)) := by
  cases byte <;> exact .call (.call (.check pos (.yes rfl
    (.call (.call (.call (.jump (.call (
    .jump (.jump (.done rfl)))))))))))

private theorem builder (byte : Bool) (a : Cut) (tag : Nat) (u old : Data)
    (pos : ¬a.n < a.ids.length) :
    let sel := Data.tagged tag [u]
    Ended byte (stepAt byte 11 (pack [(1, helper a.c), (2, pendingLeaf a.page sel),
        (3, .word a.kept), (10, .bytes a.page), (11, sel), (12, a.rd),
        (1000, old)])) (leaf byte a sel) (present (header a.q 999 a.kept)) := by
  cases byte <;> refine .jump (.call (.call (.check pos (.call (.call (
      .call (.call (.call (.jump (.jump
      (.jump ?_)))))))))))
  · exact checked false a tag u old pos
  · exact checked true a tag u old pos

theorem retained (byte : Bool) (a : Cut) (tag : Nat) (u old : Data)
    (fit : a.ids.length ≤ a.n) :
    let sel := Data.tagged tag [u]
    BuildAt byte (present (header a.q 999 a.kept)) (leaf byte a sel) 0
      (Finish.initial a.c old (pendingLeaf a.page sel) a.kept)
      (read byte a) := by
  have pos := Nat.not_lt_of_ge fit
  cases byte <;> refine .jump (.call (.call (.call (.call ?_))))
  · exact builder false a tag u old pos
  · exact builder true a tag u old pos

private def loop (b : Parts) (c : Config) (n : Nat) (old : Data)
    (localId : Nat) (remaining : List Data) :=
  pack [(1, helper c), (2, b.result), (3, .word n), (79, b.keysArg),
    (80, branchBuilder), (localId, .vector remaining), (1000, old)]

-- Iterate over the borrowed keys only after consuming every child.
-- Preserve the vector of keys across both loops. The owning
-- iterator is empty when its drop is reached.
private theorem keys (byte : Bool) (b : Parts) (c : Config)
    (n : Nat) (q : Page) (old : Data) (xs : List Bytes) :
    At byte (present (header q 999 n)) 47
      (loop b c n old 108 (xs.map Data.bytes))
      (xs.map (pushKey 34) ++ build byte q n) := by
  induction xs with
  | nil =>
    cases byte <;> exact .jump (.jump (.call (.jump (.jump
      (.jump (.call (.call (.call (.jump
      (.jump (.jump (.done rfl))))))))))))
  | cons x xs ih =>
    cases byte <;> exact .jump (.jump (.call (.jump
      ih)))

private theorem nodes (byte : Bool) (b : Parts) (c : Config)
    (n : Nat) (q : Page) (old : Data) (xs : List Child) :
    At byte (present (header q 999 n)) 40
      (loop b c n old 91 (xs.map entryChild))
      (xs.map push ++ (b.keys.map (pushKey 34) ++ build byte q n)) := by
  induction xs with
  | nil =>
    cases byte <;> refine .jump (.jump (.jump (.jump
      (.jump ?_))))
    · exact keys false b c n q old b.keys
    · exact keys true b c n q old b.keys
  | cons x xs ih =>
    cases byte <;> exact .jump (.jump (.call (.jump
      ih)))

theorem rebuilt (byte : Bool) (c : Config) (b : Parts) (q : Page) (n : Nat) :
    ∀ old, Stored byte c n (.branch b) q old (present (header q 999 n)) := by
  intro old
  change BuildAt byte (present (header q 999 n)) (branch byte c b q n) 0
    (Finish.initial c old b.result n) []
  unfold Publish.branch
  simp only [List.append_assoc]
  have len : b.children.length = b.nodes.length := List.length_map _
  cases byte <;> refine .jump (.jump ?_)
  all_goals
    refine .jump (.call ?_)
    rw [← len]
    refine .call (.jump (.jump
      ?_))
  · exact nodes false b c n q old b.nodes
  · exact nodes true b c n q old b.nodes

end Direct.Replay
