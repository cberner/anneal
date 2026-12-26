-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeFlowSpec

namespace TreeFlow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

-- A controller produces the requests. Check them before any write.
-- The proof of each call starts at its own current store, including
-- preceding writes, and preserves readability even across several calls.
def Verified (c : Config) (d : Directory) (s : Store) (rs : List Request) :=
  Prepared c d rs ∧ Checked Enables c d s rs ∧
  ∃ db, PageLog.execute c s rs = some db ∧
    Present c db (final d rs) ∧ Disjoint (final d rs) ∧
    (∀ p node, final d rs p = some node → Reads c db p node) ∧
    ∀ p, Untouched rs p → db p = s p ∧ final d rs p = d p

-- The store grants a page for a successful allocation. Every byte in
-- the buffer is arbitrary. No assumption mentions the writer's output.
def Storage (c : Config) (d : Directory) (p : Page) (old : Bytes) (size : Nat) :=
  Fresh d p ∧ BuilderBudget.Buffer c p old size

end TreeFlow
