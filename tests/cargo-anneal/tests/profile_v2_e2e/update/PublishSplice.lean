-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishInsertSpec
import Init.Data.List.Lemmas
import Init.Data.BitVec.Lemmas

namespace Update.Publish
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog
open Direct
open Rebuild (Grant)

private def part (a : Branch) : Lift.Item → Part
  | .node x => .node x
  | .keep i p => .node (p, a.sum i)
  | .key k | .copy _ k => .key k

private theorem child (x : Child) :
    branchCall (.event (Direct.Publish.push x)) = some (.node x) := by
  obtain ⟨p, sum⟩ := x
  exact congrArg (fun n => some (Part.node (p, n)))
    (show BitVec.ofNat 128 sum.toNat = sum by simp)

private theorem emitted (a : Branch) (xs : List Lift.Item) :
    (Frame.events (Splice.emit a xs)).filterMap branchCall = xs.map (part a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | node c =>
      rw [Splice.emit, Frame.events, List.map_cons, List.filterMap_cons, child]
      exact congrArg (Part.node c :: ·) ih
    | keep i p =>
      have eq := child (p, a.sum i)
      rw [Splice.emit, Frame.events, List.map_cons, List.map_cons, List.map_cons,
        List.filterMap_cons, List.filterMap_cons, List.filterMap_cons, eq]
      exact congrArg (Part.node (p, a.sum i) :: ·) ih
    | key k | copy _ k => exact congrArg (Part.key k :: ·) ih

private theorem sequence (xs ys : List Event) :
    (Frame.events (xs ++ ys)).filterMap branchCall =
      (Frame.events xs).filterMap branchCall ++ (Frame.events ys).filterMap branchCall := by
  rw [Frame.events, List.map_append, List.filterMap_append]
  rfl

private theorem ready (byte : Bool) (x : Lift.Add) (start : Splice.Prepared byte x) :
    (Frame.preparing byte x).filterMap branchCall = x.plan.map (part x.a) := by
  obtain ⟨p, ps, head, _⟩ := start
  have emittedAll :
      (Frame.preparing byte x).filterMap branchCall =
        (Frame.events (Splice.emit x.a (x.emit 0 p []) ++
          Direct.Repair.count x.a :: Splice.emit x.a (x.tail 0 ps x.a.ks))).filterMap
            branchCall := by
    rw [Frame.preparing, head]
    cases byte <;> rfl
  rw [emittedAll, sequence, emitted]
  change _ ++ (Frame.events (Splice.emit x.a (x.tail 0 ps x.a.ks))).filterMap
    branchCall = _
  have parts : x.plan = x.emit 0 p (x.tail 0 ps x.a.ks) := by
    rw [Lift.Add.plan, head]
  rw [emitted, ← List.map_append, parts]
  rw [Lift.Add.emit, Lift.Add.emit]
  split <;> rfl

private theorem stream (a : Branch) (xs : List Lift.Item) (e : Build) (es : List Part) :
    assembled (xs.map (part a) ++ .result e :: es) =
      (⟨Lift.nodes a xs, Lift.keys xs⟩, .result e :: es) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.map_cons, List.cons_append, part, assembled, ih,
      Lift.nodes, Lift.keys]

theorem wholeParts (byte : Bool) (x : Lift.Add) (g : Grant)
    (start : Splice.Prepared byte x) :
    builtBranch [g.buf] (Frame.built byte x g).inputs =
      some [Lift.single x.parts g, retire x.l] := by
  have log : (Frame.built byte x g).inputs.filterMap branchCall =
      x.plan.map (part x.a) ++ [.result (.one (writable g.p)),
        .result (.retire (num x.l.p))] := by
    rw [Frame.built, List.filterMap_append, ready byte x start]
    cases byte <;> rfl
  rw [builtBranch, log, stream]
  rfl

theorem splitParts (byte : Bool) (x : Lift.Add) (g h : Grant)
    (start : Splice.Prepared byte x) :
    builtBranch [g.buf, h.buf] (Frame.split byte x g h).inputs =
      some [Lift.left x.parts g, Lift.right x.parts h, retire x.l] := by
  have log : (Frame.split byte x g h).inputs.filterMap branchCall =
      x.plan.map (part x.a) ++ [.result (.two (writable g.p) (writable h.p)),
        .result (.retire (num x.l.p))] := by
    simp only [Frame.split, List.filterMap_append, ready byte x start]
    cases byte <;> rfl
  rw [builtBranch, log, stream]
  rfl

end Update.Publish
