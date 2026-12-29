-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DescentWorkerSpec

namespace Update.Descent
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
open Public Machine.Caller
open Machine.Publications (Arrived)
variable {fixed : Bool} {k : Bytes} {d : Subcall}
variable {e : Engine σ} {a : Adapter σ τ} {db : Direct.Backend τ}
    {c : Config} {id : Nat} {b : Direct.Instance} {init : Regs}
    {q : Schedule} {input : σ → Prop} {pc : Nat} {s : Regs}
    {es : List Event} {ds : List Data} {x : σ}
    {m : Call.Method} {before : τ} {pages : Memory.Pages}
    {reply : Handler σ} {query : Query}

theorem remains
    (atStep : Arrived e a c id b init q input pc s es ds x)
    {ev : Event} (inside : ev ∈ es) : ev ∈ q.events := by
  induction atStep with
  | first => exact inside
  | step _ _ take _ _ ih =>
    apply ih
    cases take with
    | jump | check | drop => exact inside
    | call | finish => exact List.Mem.tail _ inside

private theorem recover {t u : Regs} {z y : σ} {path : List (σ × σ)}
    {op : Direct.Transfer} {j : Nat} {tail : List Event} {rest : List Data}
    (h : Explains fixed c k q d)
    (reached : Arrived e a c id b init q input pc s es ds x)
    (take : Take c q.effect t op es ds j u tail rest)
    (ok : Checked fixed c k d e a q z y path t u op) :
    Received e a c q z y path t u op ∧ path.flatMap a.published = q.due op := by
  cases take with
  | jump | check | drop | finish => exact ok
  | @call f xs dst j v es ds =>
    cases test : recursive f with
    | false =>
      simp only [Checked, test, Bool.false_eq_true, ite_false] at ok
      exact ok
    | true =>
      rw [Checked, test] at ok
      obtain ⟨incoming, ys, _, returned, ran⟩ := ok
      have law := h f xs v (remains reached (List.Mem.head _)) test
      obtain ⟨head, paid⟩ := law.2.2 ys _ ran
      refine ⟨⟨incoming, ?_⟩, ?_⟩
      · rw [returned, head, Direct.set, Nat.beq_refl]
      · unfold recursive at test
        rw [Schedule.due, test]
        exact paid

theorem toWorker (law : Explains fixed c k q d)
    (h : Worker fixed k d e a db c id b init q input) :
    Publications.Worker e a db c id b init q input := by
  refine ⟨?_, h.close⟩
  intro pc s es ds x t op j u tail rest z reached step take lead
  obtain ⟨stays, all⟩ := h.advance _ _ _ _ _ _ _ _ _ _ _ _ reached step take lead
  refine ⟨stays, ?_⟩
  intro y path segment
  obtain ⟨ok, eq, pays, next⟩ := all _ _ segment
  obtain ⟨received, paid⟩ := recover law reached take ok
  exact ⟨received, eq, pays, paid, next⟩

theorem full (law : Explains m.fixed m.config k q d)
    (h : Aligned k d e id m b init db before q a pages reply query) :
    Publications.Aligned e id m b init db before q a pages reply query := by
  unfold Aligned at h
  unfold Publications.Aligned
  cases start : e.boot query with
  | error _ => rw [start] at h; exact h
  | ok x =>
    rw [start] at h
    obtain ⟨state, owner, args, root, outer, inner, work⟩ := h
    exact ⟨state, owner, args, root, outer, inner, toWorker law work⟩

end Update.Descent
