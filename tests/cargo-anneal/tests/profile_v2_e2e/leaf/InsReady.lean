-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsFrame

@[expose] public section

namespace Insert.Make

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search

variable {a : Make} {s : StateTb} {raw : Bytes}

theorem ready (a : Make) :
    initLocalsLoop leafConstructorBody a.args 0 leafConstructorBody.locals =
      a.slots unset dead dead dead dead dead dead dead dead dead dead dead dead ∧
    tbInitCallLocalTags 3 [a.loan,a.kt,a.vt] 0 leafConstructorBody.locals = a.clean := ⟨rfl,rfl⟩

end Insert.Make
