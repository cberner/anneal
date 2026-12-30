-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FinishFeed
import CutPrepare
import CallPause
import EditSteps

namespace FinishFeed
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Memory.Finish (Logs)
open SplitEdit (target branchBytes)
open Hit (c)

-- Run the captured u64 finisher from its actual argument layout.
-- Carry the controller and page-protocol observations together.
-- A failed read is absorbing, even on the last edge.
noncomputable def append (acc : Option Logs)
    (edge : State × State) : Option Logs := do
  let (r, w) ← acc
  let (rs, ws) ← observe edge
  some (r ++ rs, w ++ ws)

def leafBytes : Bytes :=
  [1, 0, 2, 0] ++ [0, 2, 8, 9].flatMap (little 8) ++ List.replicate 28 0
def replacement := target 4

noncomputable def close (s : State) (logs : Option Logs) :
    Option (Memory.Root × Bytes × Logs) := do
  let .done (.returned out) := engine.tick s | none
  let .adtVal 0 (.tuple [.unit]) := out.ret | none
  let some h ← Memory.root WriteSeq.program 11 Hit.input out.callerMem | none
  let bs ← Memory.buffer out.callerMem (EmptyEdit.ptr 13) 64
  some (h, bs, ← logs)

noncomputable def walk (leaf : Bool) : Nat → State → Option Logs →
    Option (Memory.Root × Bytes × Logs)
  | 0, _, _ => none
  | k + 1, s, a =>
    match EditCheck.proceed engine (resume leaf) s with
    | some t => walk leaf k t (append a (s, t))
    | none => close s a

-- Construct the expected logs from the two existing protocols.
-- For the partial leaf, the snapshot release appears only in replay.
def parts : Parts := ⟨[(target 2, 999), (target 3, 999)], [little 8 1]⟩
noncomputable def cut : Cut := ⟨c, WriterPage.page, Hit.image, [1], replacement⟩
noncomputable def replay (leaf : Bool) :=
  if leaf then
    Direct.Publish.read false cut ++ Direct.Publish.leaf false cut (one 1)
  else Direct.Publish.branch false c parts replacement 2
noncomputable def writes (leaf : Bool) :=
  if leaf then (EditCheck.stampLeaf cut (one 1)).writes
  else parts.construct c replacement ++ [setRoot replacement 999 2]
noncomputable def expected (leaf : Bool) : Memory.Root × Bytes × Logs :=
  (⟨replacement, 999, 2⟩, if leaf then leafBytes else branchBytes,
    replay leaf, writes leaf)

def Completes (leaf : Bool) (s : State) (a : Option Logs) :=
  ∃ n, walk leaf n s a = some (expected leaf)

def Fulfilled (leaf : Bool) :=
  ∃ s, engine.boot (query leaf) = .ok s ∧ Completes leaf s (some ([], []))

-- At a checkpoint the evaluator only proposes a machine state.
-- Each segment proves equality of that state and both accumulated
-- lists. Reassemble the segments into an ordinary walk from boot.
private noncomputable def trial (leaf : Bool) : EditCheck.Case State :=
  ⟨engine, 144, true, c, query leaf, resume leaf, resolve, none, [], .installed⟩

noncomputable def part (leaf : Bool) :=
  CallPause.collectUntil (trial leaf) 0 append

theorem before {leaf stop n s t a b}
    (partOk : part leaf stop n s a = some (t, b))
    (done : Completes leaf t b) : Completes leaf s a := by
  unfold part at partOk
  induction n generalizing s a with
  | zero => cases partOk
  | succ n ih =>
    rw [CallPause.collectUntil] at partOk
    split at partOk
    · cases partOk
      exact done
    · split at partOk
      · cases partOk
      · rename_i y step
        split at partOk
        · obtain ⟨k, rest⟩ := ih partOk
          refine ⟨k+1, ?_⟩
          change EditCheck.proceed engine (resume leaf) s = some y at step
          rw [walk, step]
          exact rest
        · cases partOk

noncomputable def prepare (leaf : Bool) :=
  match engine.boot (query leaf) with
  | .ok s => some s
  | .error _ => none

-- These are the exact prefixes just before the builder. The two
-- projections next record its result, after the call returns.
noncomputable def building (leaf : Bool) :=
  some ((replay leaf).take (if leaf then 10 else 5),
    (writes leaf).take (if leaf then 9 else 5))

end FinishFeed
