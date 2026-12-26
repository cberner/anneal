-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsEnter2
public import InsReady

@[expose] public section

namespace Insert.Make

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search

variable {a : Make} {s : StateTb} {raw : Bytes}

theorem lend (page : View s a.page a.loan raw) :
    ∃ u t, Steps prog (a.initial s) (a.lent u t) ∧ Stable s u ∧ View u a.page t raw := by
  have loan : ∃ u t, Steps prog (a.atBuf s 9 unset dead .none)
      (a.atBuf u 10 (live a.page) dead t) ∧ Stable s u ∧ Ref u bytes a.page t := by
    exact borrow (src := 1) (dst := 34) (ts' := fun t => a.tags .none .none .none t .none .none .none)
      page.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,step,keep,shared⟩ := loan
  exact ⟨u,t,(a.enter s).thenDo (step.thenDo (Steps.move rfl (Steps.one rfl))),
    keep,page.retag keep.mem shared.live⟩

end Insert.Make
