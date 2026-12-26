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

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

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

-- The insertion frame has 483 slots. Comparing the lists directly can
-- exhaust Lean's recursion limit. Grouping four slots at a time bounds
-- the depth and avoids reducing the same prefix for each comparison.
private def quartets {α : Type} : List α → List (List α)
  | a :: b :: c :: d :: xs => [a, b, c, d] :: quartets xs
  | xs => [xs]

private theorem flattenQuartets {α : Type} (xs : List α) :
    (quartets xs).flatten = xs := by
  induction xs using quartets.induct with
  | case1 a b c d xs ih =>
    rw [quartets, List.flatten_cons, ih]
    rfl
  | case2 xs h =>
    rw [quartets.eq_2 xs h, List.flatten_cons, List.flatten_nil, List.append_nil]

-- The empty append gives the two sides different heads so rfl compares
-- the groups before trying the original lists as arguments to quartets.
theorem grid {α : Type} {xs ys : List α}
    (h : quartets xs = quartets ys ++ []) : xs = ys := by
  rw [List.append_nil] at h
  rw [← flattenQuartets xs, h, flattenQuartets]

-- Pure scalar steps repeatedly clear an already empty tag. Keep the
-- other tags shared when chaining the individual instructions.
theorem skipNone {ts us : TbTrace.Tags} {i : Nat}
    (noneAt : Trusted.MirSemantics.getElem? ts i = some .none)
    (eq : ts = us) : ts.set i .none = us :=
  (TbTrace.unchanged noneAt).trans eq

end InsertTail
