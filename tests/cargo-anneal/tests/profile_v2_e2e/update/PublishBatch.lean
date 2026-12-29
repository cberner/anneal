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

namespace Update.Publish
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog
open Direct Direct.AtLeaf Frame
open Rebuild (Grant)

private theorem collected (a : Source) (i : Nat) (xs : List Entry) :
    (events (AtLeaf.collect a i xs)).filterMap observe = xs.map Build.push := by
  induction xs generalizing i with
  | nil => rfl
  | cons kv xs ih =>
    change Build.push kv :: (events (AtLeaf.collect a (i + 1) xs)).filterMap observe =
      Build.push kv :: xs.map Build.push
    rw [ih]

private theorem sequence (xs ys : List Event) :
    (events (xs ++ ys)).filterMap observe =
      (events xs).filterMap observe ++ (events ys).filterMap observe := by
  rw [events, List.map_append, List.filterMap_append]
  rfl

private theorem filled (byte : Bool) (t : Tip) (last : t.x.i = LeafCall.n t.a → t.r = []) :
    (filling byte t.a t.x t.l t.r).filterMap observe = t.rows.map Build.push := by
  have dropCalls : (filling byte t.a t.x t.l t.r).filterMap observe =
      (events (feed t.a t.x t.l t.r)).filterMap observe := by cases byte <;> rfl
  rw [dropCalls, feed, sequence, collected, Tip.rows, Rebuild.update, List.map_append,
    List.map_cons]
  split
  · next h =>
      rw [last h]
      rfl
  · change _ ++ (Build.push (t.a.k, t.a.v) ::
      (events (AtLeaf.collect t.a (Rebuild.advance t.x) t.r ++
        [AtLeaf.count t.a])).filterMap observe) = _
    rw [sequence, collected]
    exact congrArg (_ ++ ·) (congrArg (Build.push (t.a.k, t.a.v) :: ·)
      (List.append_nil _))

private theorem retired (prior : Data) (a : Source) (x : LeafCall.Slot) :
    (disposal prior a x).filterMap observe = [.retire (num a.p)] := by
  unfold disposal
  split
  · split <;> rfl
  · rfl

private theorem protectedValue (b : Bool) (a : Source) (x : LeafCall.Slot)
    (p q : Page) (l r : Bytes) :
    (events (guarded b a x p q l r)).filterMap observe = [] := by
  unfold guarded
  dsimp only
  split <;> cases b <;> rfl

private theorem rows (xs : List Entry) (tail : List Build)
    (stop : pushed tail = ([], tail)) :
    pushed (xs.map Build.push ++ tail) = (xs, tail) := by
  induction xs with
  | nil => exact stop
  | cons x xs ih =>
    rw [List.map_cons, List.cons_append, pushed, ih]

theorem wholeWrites (byte : Bool) (prior : Data) (t : Tip) (g : Grant)
    (last : t.x.i = LeafCall.n t.a → t.r = []) :
    leafWrites t [g.buf] (wholeLeaf byte prior t g) =
      some [g.make t.rows, t.oldRetired] := by
  have log : (wholeLeaf byte prior t g).inputs.filterMap observe =
      t.rows.map Build.push ++ [.one (writable g.p), .retire (num t.a.p)] := by
    simp only [wholeLeaf, List.filterMap_append, filled byte t last, retired]
    cases byte <;> rfl
  change builtAt [g.buf] (wholeLeaf byte prior t g).inputs = _
  rw [builtAt, log, rows _ _ rfl]
  rfl

private theorem skipCopy (k : Bytes) (es : List Frame.Input) :
    (Frame.Input.core (.vec (.fromSlice (.int .i8 false) true)) [.bytes k] (.bytes k) :: es).filterMap
      observe = es.filterMap observe := rfl

theorem splitWrites (byte : Bool) (prior : Data) (t : Tip) (g h : Grant) (k : Bytes)
    (last : t.x.i = LeafCall.n t.a → t.r = []) :
    leafWrites t [g.buf, h.buf] (splitLeaf byte prior t g h k) =
      some [g.make t.left, h.make t.rightRows, t.oldRetired] := by
  have log : (splitLeaf byte prior t g h k).inputs.filterMap observe =
      t.rows.map Build.push ++ [.two (writable g.p) (writable h.p), .retire (num t.a.p)] := by
    simp only [splitLeaf, List.filterMap_append, skipCopy,
      filled byte t last, retired, protectedValue]
    cases byte <;> rfl
  change builtAt [g.buf, h.buf] (splitLeaf byte prior t g h k).inputs = _
  rw [builtAt, log, rows _ _ rfl]
  rfl

-- Hold the context and both leases fixed. Changing one byte string
-- changes the decoded publication even if its length stays the same.
theorem changedPair (t : Tip) (p : Page) (buf k old new : Bytes) (ne : new ≠ old) :
    let calls := [AtLeaf.push (k, new), Event.call 162 [leafBuilder]
      (success (writable p))]
    let close := Direct.Repair.close t.a.c t.a.p
    let read := fun es => leafWrites t [buf] ⟨168, AtLeaf.init t.a t.x, events es⟩
    read (calls ++ [close]) = some [⟨p, .buildLeaf buf [(k, new)]⟩, t.oldRetired] ∧
    read (calls ++ [close]) ≠ some [⟨p, .buildLeaf buf [(k, old)]⟩, t.oldRetired] ∧
    read calls = none ∧ read (calls ++ [close, close]) = none := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  intro h
  change some [Request.mk p (.buildLeaf buf [(k, new)]), t.oldRetired] =
    some [Request.mk p (.buildLeaf buf [(k, old)]), t.oldRetired] at h
  cases h
  exact ne rfl

end Update.Publish
