-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameInsertSpec
import FrameRun

namespace Update.Frame
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog Direct
open Rebuild (Grant)
open AtLeaf LeafCall

variable {b : Trusted.MirAst.Body} {pc target : Nat} {s : Regs} {regs : List (Nat × Data)}
  {xs : List Input} {out : Data} {byte : Bool} {t : Tip} {prior : Data}

-- Continue from the actual registers reached by the prefix. Every
-- register read by the suffix agrees with its saved value.
private theorem restore (h : Saved b target 0 regs pc s)
    (later : Determines b target (pack regs) xs out) : Determines b pc s xs out := by
  obtain ⟨eq, block, z, _, step, live⟩ := h
  cases step
  subst pc
  rw [← live] at later
  exact untrim later

private theorem beginLeaf (filled : Filled byte t.a t.x t.l t.r)
    (later : Determines (Direct.Path.insert byte) 199 (pack (values t.a t.x)) xs out) :
    Determines (Direct.Path.insert byte) 168 (AtLeaf.init t.a t.x)
      (filling byte t.a t.x t.l t.r ++ xs) out :=
  primitive .tracker filled fun _ _ path =>
    forward path fun _ _ saved => restore saved later

private theorem dispose {a : Source} {x : Slot}
    (saved : AtLeaf.release prior byte a x
      (Saved (Direct.Path.insert byte) target 0 regs) pc s)
    (later : Determines (Direct.Path.insert byte) target (pack regs) xs out) :
    Determines (Direct.Path.insert byte) pc s (disposal prior a x ++ xs) out := by
  unfold disposal
  unfold AtLeaf.release at saved
  dsimp only at saved ⊢
  cases h : x.found with
  | false =>
    rw [h] at saved
    exact forward saved fun _ _ kept => restore kept later
  | true =>
    rw [h] at saved
    cases k : x.own with
    | false =>
      rw [k] at saved
      exact forward saved fun _ _ queue => primitive .retire queue fun _ _ previous =>
        forward previous fun _ _ kept => restore kept later
    | true =>
      rw [k] at saved
      exact forward saved fun _ _ borrow => primitive .tracker borrow fun _ _ previous =>
        forward previous fun _ _ kept => restore kept later

theorem wholeRun {g : Grant} (filled : Refilled byte t)
    (built : Whole byte t.a t.x t.rows g.p)
    (ran : Single prior byte t.a t.x g.p (g.image t.a.c t.rows)) :
    (wholeLeaf byte prior t g).serves (Direct.Path.insert byte)
      (success (withPrior prior t.x g.p none).arg) := by
  exact beginLeaf filled.2.2.2 (forward built fun _ _ made =>
    restore made (dispose ran.1 (run ran.2)))

theorem splitRun {g h : Grant} {k : Bytes} (filled : Refilled byte t)
    (built : Halves byte t.a t.x t.rows g.p h.p k)
    (ran : Double prior byte t.a t.x g.p h.p k (g.image t.a.c t.left)
      (h.image t.a.c t.rightRows)) :
    (splitLeaf byte prior t g h k).serves (Direct.Path.insert byte)
      (success (withPrior prior t.x g.p (some (k, h.p, stale))).arg) := by
  exact beginLeaf filled.2.2.2 (forward built fun _ _ copy =>
    primitive .bytes copy fun _ _ before => forward before fun _ _ made =>
      restore made (dispose ran.1 (run ran.2)))

theorem prepareBranch {x : Lift.Add} (packed : Splice.Prepared byte x)
    (later : Determines (Direct.Path.insert byte) 386 (pack (Splice.state x)) xs out) :
    Determines (Direct.Path.insert byte) 362 (Rise.start x.l x.sibling)
      (preparing byte x ++ xs) out := by
  obtain ⟨p, ps, head, begun⟩ := packed
  rw [preparing, head]
  exact primitive .tracker begun fun _ _ actions =>
    forward actions fun _ _ made => restore made later

end Update.Frame
