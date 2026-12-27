-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.List.Lemmas
import Init.Data.List.TakeDrop
import MutatorTypes

open Trusted.MirAst Trusted.MirSemantics

-- Keep kernel reduction local to a bounded prefix of the blocks.
-- The second premise covers the entire suffix, including any tail
-- shorter than a batch.
private theorem batch {α : Type} {xs : List α} {test : α → Bool} (n : Nat)
    (front : (xs.take n).all test = true)
    (rest : (xs.drop n).all test = true) :
    xs.all test = true := by
  rw [← List.take_append_drop n xs, List.all_append, front, rest, Bool.and_self]

private theorem opaqueBlocks {b : Body}
    (signature : (!b.isExternal &&
      !tyListHasStructV2 isOwningIteratorV2 (b.locals.take (b.argumentCount + 1)) &&
      !tyListHasStructV2 isCountingIteratorV2
        ((b.locals.drop 1).take b.argumentCount)) = true)
    (blocks : b.basicBlocks.all (fun bb =>
      bb.statements.all (stmtIteratorsOpaqueV2 b.locals) &&
        termIteratorsOpaqueV2 b.locals bb.terminator) = true) :
    bodyIteratorsOpaqueV2 b = true := by
  rw [bodyIteratorsOpaqueV2, blocks, signature, Bool.and_self, Bool.or_true]
