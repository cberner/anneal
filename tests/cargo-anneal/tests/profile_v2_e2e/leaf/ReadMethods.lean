-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadFrame

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

-- Dot notation used by the stand-alone capture tests. Keep their extension
-- methods out of receipt inputs, which reserve the Anneal namespace.
variable {s u : StateTb} {id size : Nat} {off : UInt64} {v : Val} {ty : MirTy}
    {p : PtrVal} {t : TbTagVal}

theorem _root_.Anneal.MirWp.ReadState.Shared.grow (h : Shared s ty v t)
    (g : Grows s u) : Shared u ty v t := g.shared h

theorem _root_.Anneal.Redb.LeafField.Field.grow {d extent : Nat} (h : Field s.mem id off d size ty v extent)
    (g : Grows s u) : Field u.mem id off d size ty v extent := by
  let ⟨b,base,rest⟩ := h.backing
  exact ⟨h.layout,h.fits,b,g.inMemory base,rest⟩

end Search
