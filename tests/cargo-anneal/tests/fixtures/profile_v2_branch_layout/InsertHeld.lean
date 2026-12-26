-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertLayout

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open EditTail (blank)

variable {d : Data} {page : Bytes}

-- The value-table write is conditional. Only that branch initializes
-- the cached page reference in local 470.
abbrev valCache (d : Data) :=
  if d.vw.isNone then slot (view d.page) else blank

abbrev valCacheTag (d : Data) :=
  if d.vw.isNone then tag 2 else TbTagVal.none

abbrev heldViews (d : Data) (n : Nat) :=
  List.replicate 6 (slot (view d.page)) ++
    (valCache d :: List.replicate n (slot (view d.page)) ++
      List.replicate (12 - n) blank)

abbrev heldTags (d : Data) (n : Nat) : TbTrace.Tags :=
  .none :: tag 5 :: .none :: tag 6 :: tag 7 :: List.replicate 459 .none ++
    List.replicate 6 (tag 2) ++ (valCacheTag d ::
      (List.replicate n (tag 2) ++ List.replicate (12 - n) .none))

end InsertTail
