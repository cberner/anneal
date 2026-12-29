-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReadbackSpec
import WriteCalls
import UpdateBuild

namespace Update.Readback
open Spec Dispatch TreeFlow

private theorem openTree (fixed : Bool) (c : Config) (i : Nat) (xs : List Data)
    {es out} (made : Trace (newBody fixed) (args (.tagged i xs)) es out) :
    Open fixed c (.tagged i xs) es out := by
  refine ⟨?_, made, ?_⟩
  · cases fixed <;> exact .done rfl rfl
  · cases fixed <;> exact .call rfl (.call rfl (.call rfl (.call rfl (.done rfl rfl))))

private theorem failed (fixed : Bool) (c : Config) (p : Page) (sum n : Nat) :
    Failure fixed c (present (header p sum n)) p := by
  intro e out calls
  refine ⟨openTree fixed c _ _ ?_, ?_, fun k => ?_⟩
  · cases fixed <;>
      exact .jump rfl (.call rfl (.jump rfl (.jump rfl (.jump rfl
        (.jump rfl (.call rfl (.call rfl (.done rfl rfl))))))))
  all_goals
    cases fixed <;>
      exact .call rfl (.jump rfl (.jump rfl (.jump rfl
        (.jump rfl (.jump rfl (.done rfl rfl))))))

private theorem size (fixed : Bool) (c : Config) (slot cached : Data) (n : Nat)
    (len : Count fixed slot n) : Size fixed c slot cached n := by
  refine ⟨len, ?_⟩
  cases fixed <;>
    exact .call rfl (.jump rfl (.jump rfl (.call rfl (.cut
      ⟨_, rfl, rfl, rfl, .call rfl (.call rfl (.jump rfl (.jump rfl
        (.jump rfl (.done rfl rfl)))))⟩))))

private theorem forward (fixed : Bool) (c : Config) (slot cached : Data)
    (k : Bytes) (out : Data) : Get fixed c slot cached k out := by
  cases fixed <;>
    exact .call rfl (.jump rfl (.jump rfl (.call rfl (.cut
      ⟨_, rfl, rfl, rfl, .call rfl (.call rfl (.jump rfl (.jump rfl
        (.jump rfl (.done rfl rfl)))))⟩))))

private theorem empty (fixed : Bool) (c : Config) (point : Point.Empty ⟨0, 0⟩ fixed) :
    Empty fixed c := by
  refine ⟨point, openTree fixed c _ _ ?_, ?_, size fixed c _ _ _ (emptyCount fixed),
    fun k _ => forward fixed c _ _ k _⟩
  · cases fixed <;> exact .jump rfl (.jump rfl (.jump rfl (.done rfl rfl)))
  · cases fixed <;> exact .jump rfl (.cut ⟨_, rfl, rfl⟩)

private theorem load (fixed : Bool) (c : Config) (r : Point.Snapshot) (sum n : Nat) :
    let slot := present (header r.page sum n)
    let cache := present r.handle
    Open fixed c slot [resolve r.page (success r.handle)]
      (success (readTable cache slot)) ∧
    Dropped fixed slot cache [.call 14 [r.handle] unit] := by
  refine ⟨openTree fixed c _ _ ?_, ?_⟩
  · cases fixed <;> exact .jump rfl (.call rfl (.jump rfl (.jump rfl
      (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl)))))))
  · cases fixed <;> exact .jump rfl (.call rfl (.cut ⟨_, rfl, rfl⟩))

theorem law {fixed c cmp} (point : Point.Lookup fixed c cmp) :
    Law fixed c cmp := by
  intro s h root valid bound
  cases root with
  | none => exact empty fixed c (point.2.1 _)
  | some t =>
    rw [singleton] at bound
    intro sum n slot req
    obtain ⟨_, _, image, stored, created, lookup⟩ := point.2.2 s h t valid bound req
    let r : Point.Snapshot := ⟨t.root, image⟩
    have ⟨opened, dropped⟩ := load fixed c r sum.toNat n
    refine ⟨failed fixed c _ _ _, image, stored, created, opened, dropped,
      size fixed c _ _ n (count fixed _ _ _), ?_⟩
    intro k key fault
    obtain ⟨answer, path, correct, unique⟩ := lookup k key fault
    refine ⟨answer, path, forward fixed c _ _ k _, correct, unique, ?_⟩
    intro g hit
    have live := (unique.2.2 g hit).1
    obtain ⟨_, used, _, _, source, _, _, _, _, _, _, _, _, history⟩ := live
    refine ⟨dropped, ?_⟩
    intro n
    have h := history n
    have held := h.2.2.2.2
    refine ⟨?_, held, fun _ read => read.2 _ held⟩
    cases used with
    | true =>
      exact .inr ⟨fun eq => Bool.false_ne_true (source.mpr eq).symm, h.2.2.1⟩
    | false =>
      have eq := source.mp rfl
      refine .inl ⟨eq, ?_⟩
      rw [← eq]
      exact h.2.2.1

end Update.Readback
