-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafStart

namespace LeafPanicking
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)
open LeafState LeafStart

variable {d : Data} {s : StateTb} {x : Heap} {postcond : TerminalOut → Prop}

private abbrev empty := LocalSlot.immediate none

abbrev slots :=
  [slot .unit, slot (.ptr builder), slot (.bool false)] ++
    List.replicate 9 LocalSlot.dead ++ [empty, slot .unit, empty] ++
    List.replicate 6 (slot .unit) ++ List.replicate 7 .dead ++
    [empty] ++ List.replicate 5 .dead ++ [empty] ++
    List.replicate 5 .dead ++ [empty, slot .unit, empty] ++
    List.replicate 6 (slot .unit) ++ List.replicate 4 empty

abbrev tags : TbTrace.Tags :=
  [.none, tag 3] ++ List.replicate 51 .none

-- The release capture includes the non-unwinding implementation of
-- panicking(). It opens a frame without registering any protectors.
theorem run (h : Running d none d.page s x)
    (next : ∀ y, Running d none d.page s y → Preserves x y →
      Runs (api 2) tbProgramMeta postcond
        (atFrame s {id := 1} y 2 1 0 slots tags)) :
    Runs (api 2) tbProgramMeta postcond (dropStart s x) := by
  let y := beginHeap x
  let ⟨start, good⟩ := beginFrame h.valid
  let ⟨tree, exit, frames, valid, fresh⟩ :=
    WriterExit.exit (x := y) (tags := []) rules good rfl h.valid.frames
      (fun _ _ hp => nomatch hp)
  let z := {y with tree}
  have kept : Preserves x z :=
    ⟨frames, Nat.le_succ _, fun _ => rfl, fun _ _ w => w,
      fun _ _ r => r, fresh⟩
  refine steps 1 rfl ?_
  refine .step (SharedCall.dispatch (x := loans x) (y := loans y)
    (calleeIdx := 6) (callee := body_6) (actuals := []) (after := [])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl start rfl) ?_
  refine steps 1 rfl ?_
  refine SharedReturn.transfer (x := loans x) (w := loans y)
    (s := s) (callee := body_6) (calleeIdx := 6) (v := .bool false)
    (tv := .none) (ty := .bool) (callerBody := body_2)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    0 1 _ _ _ rfl rfl rfl rfl rfl rfl (fun _ => rfl)
  exact ⟨loans z, exit, rfl, rfl, fun st _ =>
    ⟨loans z, .none, slots, tags, rfl, rfl,
      next z (h.extend valid kept) kept⟩⟩

end LeafPanicking
