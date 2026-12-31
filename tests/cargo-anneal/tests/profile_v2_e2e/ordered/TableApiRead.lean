-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiReadSpec
import OwnedRead
import EndpointRows
import TableReadLaws

namespace TableApi
open Spec Dispatch Point

private theorem failure (h : Handles) (root key e : Data) :
    OpenError h root key e := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem count {tb fixed h root tree xs}
    (len : TableRead.lengthCalls (TableRead.program tb) fixed (if fixed then 35 else 34)
      [tree] (ok (.word (List.length (xs : List Entry))))) :
    Count tb fixed h root tree xs := by
  refine ⟨len, rfl, ?_⟩
  rw [← List.length_eq_zero_iff]
  rfl

private theorem liftReply {tb fixed c cmp s k fault xs} {tree : Nat → Data}
    (h : Handles) (root : Data) (reply : Reply)
    (run : ∀ hint, Execution fixed c cmp s fault (tree hint) k reply.result)
    (result : Correct fixed fault (lookup k xs) reply) :
    LookupAt tb fixed c cmp s h root tree xs k fault reply := by
  refine ⟨run, result, rfl, ?_, ?_⟩
  · intro hint; cases reply <;> rfl
  · rintro g rfl
    obtain ⟨v, found, field⟩ := result
    have law := TableRead.Owned.law
    exact ⟨v, found, (law.build _ _ _ _ _).mpr rfl,
      fun b held => law.read tb _ _ _ field _ _ held⟩

private theorem liftEdge {tb fixed last c s h root tree fault out}
    (run : TableRead.RunAt (TableRead.program tb) (TableRead.Edge.start fixed last)
      (TableRead.Edge.calls (TableRead.program tb) fixed last
        (TableRead.Edge.raw c s fault) 128) [tree] out) :
    Edge tb fixed last c s h root tree fault out := by
  refine ⟨run, ?_⟩
  cases last <;> rfl

theorem readLaw : ReadLaw := by
  intro tb fixed c cmp types order s d root valid small h sum
  let req := request sum
  have point := Point.lookupLaw types order
  cases root with
  | none =>
    have empty (hint : Nat) := point.2.1 ⟨hint, sum⟩
    refine ⟨empty, count ?_, ?_, ?_⟩
    · cases tb <;> cases fixed <;>
        exact ⟨rfl, _, rfl, rfl, rfl, [], .tick rfl .jump (.done rfl rfl), .nil⟩
    · intro k _ fault
      exact ⟨.miss, liftReply h absent .miss
        (fun hint => (((empty hint).2 k).2 c cmp s fault _).mpr rfl) rfl⟩
    · intro last fault
      apply liftEdge
      cases tb <;> cases fixed <;> cases last <;>
        exact ⟨_, rfl, rfl, rfl, [], .tick rfl .jump
          (.tick rfl .jump (.done rfl rfl)), .nil⟩
  | some t =>
    rw [Update.singleton] at small
    obtain ⟨room, _, image, stored, _, get⟩ := point.2.2 s d t valid small req
    let r : Snapshot := ⟨t.root, image⟩
    let slot := present (header req t.root t.rows.length)
    have other (hint : Nat) : Created ⟨hint, sum⟩ fixed r t.rows.length ∧
        ∀ k, typed fixed k → ∀ fault, ∃ reply,
          Outcome ⟨hint, sum⟩ fixed c cmp s r t.rows.length k fault reply := by
      obtain ⟨_, _, bs, same, created, read⟩ := point.2.2 s d t valid small ⟨hint, sum⟩
      cases Option.some.inj (stored.symm.trans same)
      refine ⟨created, ?_⟩
      intro k typed fault
      obtain ⟨reply, _, _, outcome⟩ := read k typed fault
      exact ⟨reply, outcome⟩
    refine ⟨image, stored, fun hint => (other hint).1, failure h slot, count ?_, ?_, ?_⟩
    · cases tb <;> cases fixed <;>
        exact ⟨rfl, _, rfl, rfl, rfl, [.call _ _ (.word t.rows.length)],
          .tick rfl .call (.done rfl rfl),
          .cons ⟨rfl, _, rfl, rfl, rfl, [], .done rfl rfl, .nil⟩ .nil⟩
    · intro k typed fault
      obtain ⟨reply, _, correct, outcome⟩ := get k typed fault
      refine ⟨reply, liftReply h slot reply ?_ correct⟩
      intro hint
      obtain ⟨answer, read⟩ := (other hint).2 k typed fault
      -- Both lookups follow the same hint-independent page decisions.
      have same := (read.1 reply).1.mp ((outcome.1 reply).1.mpr rfl)
      exact (read.2.1 _).mpr (congrArg Reply.result same)
    · intro last fault
      obtain ⟨reply, path, correct, run⟩ :=
        TableRead.Edge.visit tb last req (present r.handle) slot fault types
          valid stored (d := 0) (by rw [Nat.zero_add]; exact room)
          (m := 127) (Nat.le_of_lt_succ room)
      refine ⟨reply, path, correct, liftEdge ?_⟩
      cases tb <;> cases fixed <;> cases last <;>
        exact ⟨_, rfl, rfl, rfl,
          [.call 26 [r.handle] r.handle, .call _ _ reply.result],
          .tick rfl .jump (.tick rfl .call (.tick rfl .call
            (.tick rfl .jump (.done rfl rfl)))),
          .cons rfl (.cons run .nil)⟩

end TableApi
