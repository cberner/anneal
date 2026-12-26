-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertTailSpec
import EditBlit
import EditSlice
import WriterSource
import WriterSlots

-- Check both space tests, the offset calls and the replacement path
-- before elaborating the 483-local insertion suffix. A failed guard or
-- loop proof can then stop the build before any of the large moves.
import SpaceProofs
import SpaceRouteInsert
import EditUpdate
import TailProofs
import EditReplace
import InsertRouteProofs

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {a : Plan}

abbrev src (a : Plan) := EditInput.Sources.two a.key a.val

abbrev run (post : TerminalOut → Prop) (s : StateTb) (x : Heap)
    (bb stmt : Nat) (ls : Slots) (ts : TbTrace.Tags) :=
  Runs (api 1) tbProgramMeta post (atFrame s {id := 1} x 1 bb stmt ls ts)

theorem runEq {ls ls' : Slots} {ts ts' : TbTrace.Tags} {bb stmt : Nat}
    (next : run post s x bb stmt ls' ts')
    (slotsEq : ls = ls') (tagsEq : ts = ts') :
    run post s x bb stmt ls ts := by
  rw [slotsEq, tagsEq]
  exact next

end InsertTail
