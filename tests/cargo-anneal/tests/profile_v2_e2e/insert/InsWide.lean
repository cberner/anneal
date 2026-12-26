-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsWideJoin

@[expose] public section

namespace Insert.Tail

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {n : Nat}

theorem guard32 (e : Tail) (s : StateTb) (h : Fits (n + e.extra)) :
    Steps prog (e.seen s n) (e.endGuard s (decide (4294967295 < n + e.extra))) := by
  have branch : ∀ yes, Steps prog (e.high s yes) (e.endGuard s yes) := by
    intro yes
    cases yes <;> exact Steps.one rfl
  refine (e.checkedTotal s h).thenDo (Steps.move ?_ (branch _))
  exact assignAt rfl rfl rfl rfl rfl rfl
    (Insert.compare (.inr (.inl rfl)) rfl rfl (excessive h)) rfl rfl rfl rfl rfl

end Insert.Tail
