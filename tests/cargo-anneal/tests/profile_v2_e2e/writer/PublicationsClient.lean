-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicationsPrefix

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

-- For a complete schedule the table relation retains all information
-- needed to resume the detailed worker proof. Check both directions.
theorem full (total : Complete q)
    (h : Aligned e id m b init db before q a pages reply query) :
    Caller.Aligned e id m b init db before q a pages reply query := by
  unfold Aligned at h
  unfold Caller.Aligned
  cases start : e.boot query with
  | error _ => rw [start] at h; exact h
  | ok x =>
    rw [start] at h
    obtain ⟨state, owner, args, root, outer, inner, work⟩ := h
    exact ⟨state, owner, args, root, outer, inner, worker total work⟩

example (total : Complete q) :
    Aligned e id m b init db before q a pages reply query ↔
      Caller.Aligned e id m b init db before q a pages reply query :=
  ⟨full total, forget⟩

end Update.Machine.Publications
