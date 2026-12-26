-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemoveTailSpec
import EditBlit
import EditSlice
import WriterSource
import WriterSlots

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop}

abbrev run (post : TerminalOut → Prop) (s : StateTb) (x : Heap)
    (bb stmt : Nat) (ls : Slots) (ts : TbTrace.Tags) :=
  Runs (entryProgForBody program 0) tbProgramMeta post
    (atFrame s {id := 1} x 0 bb stmt ls ts)

theorem runEq {ls ls' : Slots} {ts ts' : TbTrace.Tags} {bb stmt : Nat}
    (next : run post s x bb stmt ls' ts')
    (slotsEq : ls = ls') (tagsEq : ts = ts') :
    run post s x bb stmt ls ts := by
  rw [slotsEq, tagsEq]
  exact next

end RemoveTail
