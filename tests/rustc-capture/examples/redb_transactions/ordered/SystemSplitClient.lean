-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SystemSplit

namespace MVCC.SystemSplit.Client
open Reclaim Isolation ServiceOps

def inherited (x : MemoryOps.State) (p : Nat) (hit : Bool) : State :=
  ⟨{ x with metadata := [p] }, { Unpersisted.clear with pages := fun _ => hit }⟩

-- Even an empty service log must push the inherited page on a hit.
-- Keep both the page and the log unchanged for the miss.
theorem check (law : Law) (c : Config) (g : Stage) (h : Work)
    (x : MemoryOps.State) (p : Nat) (hit : Bool) (normal : g.irreversible = none) :
    let s := inherited x p hit
    Turns c g h s h s [] [p] (if hit then 1 else 0) ∧
      ¬Turns c g h s h s [] [] 0 ∧
      ∀ ps n, Turns c g h s h s [] ps n → n = if hit then 1 else 0 := by
  let s := inherited x p hit
  have start : owns g s [] := by rw [owns, normal]
  have count : (s.alloc.metadata.filter s.pending.pages).length = if hit then 1 else 0 := by
    cases hit <;> rfl
  refine ⟨⟨⟨h, s, .start [] start, rfl, .nil⟩, count.symm⟩, ?_, ?_⟩
  · intro lost
    have eq := (law.1 _ _ _ _ _ _ _ _ lost.1).same rfl
    cases eq
  · intro ps n ok
    exact ((law.2.1 _ _ _ _ _ _ _ _ _ ok).2 rfl).trans count

end MVCC.SystemSplit.Client
