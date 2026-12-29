-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicationsSite
import Init.Data.List.TakeDrop

namespace Update.Machine.Publications
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog Caller

variable {σ τ : Type}
variable {e : Engine σ} {a : Adapter σ τ} {db : Direct.Backend τ}
    {c : Config} {id : Nat} {b : Direct.Instance} {init : Regs}
    {q : Schedule} {input : σ → Prop} {pc : Nat} {s : Regs}
    {es : List Event} {ds : List Data} {x : σ} {rs : List Request}
    {m : Call.Method} {before : τ} {pages : Memory.Pages}
    {reply : Handler σ} {query : Query}

theorem stepWrites {t u : Regs} {op : Direct.Transfer} {j : Nat}
    {tail : List Event} {rest : List Data}
    (act : Direct.step b.code pc s = some (t, op))
    (take : Take c q.effect t op es ds j u tail rest) :
    es.flatMap (writes q) = q.due op ++ tail.flatMap (writes q) := by
  cases take with
  | jump | check | drop | finish => rfl
  | call =>
    rw [List.flatMap_cons, writes, site act]
    rfl

-- The remaining requests at every prefix follow from the
-- unconsumed events, even when several calls publish nothing.
theorem remaining (total : Complete q)
    (p : Spent e a c id b init q input pc s es ds rs x) :
    Arrived e a c id b init q input pc s es ds x ∧
    rs = es.flatMap (writes q) := by
  induction p with
  | first start => exact ⟨.first start, total⟩
  | step _ act take pre path ih =>
    refine ⟨.step ih.1 act take pre path, ?_⟩
    rw [ih.2, stepWrites act take, List.drop_left]

theorem worker (total : Complete q) (h : Worker e a db c id b init q input) :
    WorkerABI e a db c id b init q input := by
  constructor
  · intro pc s es ds rs x t op j u tail rest z reached step take lead
    obtain ⟨localStep, left⟩ := remaining total reached
    obtain ⟨stays, all⟩ := h.advance _ _ _ _ _ _ _ _ _ _ _ _ localStep step take lead
    refine ⟨stays, ?_⟩
    intro y path segment
    obtain ⟨received, eq, pays, paid, next⟩ := all _ _ segment
    refine ⟨received, ⟨eq, pays, paid, ?_⟩, next⟩
    rw [left, stepWrites step take, List.drop_left]
  · intro pc s rs x t v root z reached step lead
    obtain ⟨localStep, left⟩ := remaining total reached
    obtain ⟨back, valid, reg, cell, eq⟩ := h.close _ _ _ _ _ _ _ localStep step lead
    exact ⟨back, valid, reg, cell, left, eq⟩

theorem prefixOf (h : Arrived e a c id b init q input pc s es ds x) :
    ∃ rs, Spent e a c id b init q input pc s es ds rs x := by
  induction h with
  | first start => exact ⟨_, .first start⟩
  | step _ act take pre path ih =>
    obtain ⟨_, old⟩ := ih
    exact ⟨_, .step old act take pre path⟩

-- A caller already checked against the more detailed worker
-- contract can forget its request arithmetic.
theorem project (h : WorkerABI e a db c id b init q input) :
    Worker e a db c id b init q input := by
  constructor
  · intro pc s es ds x t op j u tail rest z reached step take lead
    obtain ⟨_, old⟩ := prefixOf reached
    obtain ⟨stays, all⟩ := h.advance _ _ _ _ _ _ _ _ _ _ _ _ _ old step take lead
    refine ⟨stays, ?_⟩
    intro y path segment
    obtain ⟨received, ⟨eq, pays, paid, _⟩, next⟩ := all _ _ segment
    exact ⟨received, eq, pays, paid, next⟩
  · intro pc s x t v root z reached step lead
    obtain ⟨_, old⟩ := prefixOf reached
    obtain ⟨back, valid, reg, cell, _, eq⟩ := h.close _ _ _ _ _ _ _ _ old step lead
    exact ⟨back, valid, reg, cell, eq⟩

theorem forget
    (h : Caller.Aligned e id m b init db before q a pages reply query) :
    Aligned e id m b init db before q a pages reply query := by
  unfold Caller.Aligned at h
  unfold Aligned
  cases start : e.boot query with
  | error _ => rw [start] at h; exact h
  | ok x =>
    rw [start] at h
    obtain ⟨state, owner, args, root, outer, inner, work⟩ := h
    exact ⟨state, owner, args, root, outer, inner, project work⟩

end Update.Machine.Publications
