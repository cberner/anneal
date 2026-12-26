-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CascadeStepSpec
import SpliceLog

namespace TreeFlow.Cascade
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget
open Rebuild (Grant)

variable {c : Config} {d : Directory} {s : Store} {p q : Page} {node : Node}
  {r : Result} {ts : List Request} {cells : List Page} {a : Source} {h : Grant}
  {k : Bytes} {y : Child}

variable {op op' : Op}

theorem valid (base : Present c s d) (h : Held d p) : p.valid := by
  obtain ⟨nd, found⟩ := h
  have ok := base _ _ found
  cases nd with
  | leaf xs =>
    let ⟨_, _, _, _, _, _, good, _⟩ := ok
    exact good
  | branch ps ks =>
    obtain ⟨_, _, _, _, _, _, stored, _⟩ := ok
    exact stored.1

theorem Held.ne (h : Held d p) (fresh : Fresh d q) : p ≠ q := by
  obtain ⟨_, found⟩ := h
  exact different fresh found

theorem Held.stays {step : Request} (h : Held d p) (ne : p ≠ step.target) :
    Held (PageLog.advance d step) p := by
  obtain ⟨_, found⟩ := h
  exact ⟨_, (away _ _ ne).trans found⟩

theorem written (d : Directory) (p : Page) (out : expected op = some node) :
    Held (PageLog.advance d ⟨p, op⟩) p :=
  ⟨_, (here _ _ _).trans out⟩

theorem self (d : Directory) (p : Page) (op : Op) :
    Protect d [⟨p, op⟩] [p] := by
  intro q _ _ off step m
  cases List.eq_of_mem_singleton m
  exact fun eq => off (eq ▸ .head _)

theorem add (fresh : Fresh d q) (next : Protect (PageLog.advance d ⟨q, op⟩) ts cells) :
    Protect d (⟨q, op⟩ :: ts) cells := by
  intro p _ found off step m
  have ne := different fresh found
  cases m with
  | head => exact ne
  | tail _ later => exact next p _ ((away _ _ ne).trans found) off _ later

theorem freshOnly (fresh : Fresh d q) :
    Protect d [⟨q, op⟩] cells :=
  add fresh (fun _ _ _ _ _ m => nomatch m)

theorem one (old : Held d p) (fresh : Fresh d q) (out : expected op = some node) :
    let steps := [Request.mk q op, ⟨p, .retire⟩]
    Protect d steps [p] ∧ Held (final d steps) q :=
  ⟨add fresh (self _ _ _), (written d q out).stays (Ne.symm (old.ne fresh))⟩

theorem two {q' : Page} {node' : Node} (old : Held d p) (first : Fresh d q)
    (second : Fresh (PageLog.advance d ⟨q, op⟩) q')
    (a₁ : expected op = some node) (a₂ : expected op' = some node') :
    let steps := [Request.mk q op, ⟨q', op'⟩, ⟨p, .retire⟩]
    Protect d steps [p] ∧ Held (final d steps) q ∧ Held (final d steps) q' := by
  have before := written d q a₁
  have ne := old.ne first
  have keep := old.stays (step := ⟨q, op⟩) ne
  exact ⟨add first (add second (self _ _ _)),
    (before.stays (step := ⟨q', op'⟩) (before.ne second)).stays (Ne.symm ne),
    (written _ q' a₂).stays (Ne.symm (keep.ne second))⟩

theorem single {dir : Directory} (ok : Held dir p)
    (left : r.left.1 = p) (none : r.sibling = none) :
    Rooted c dir r := by
  refine ⟨left.symm ▸ ok, ?_⟩
  intro _ _ eq
  cases none.symm.trans eq

theorem both {dir : Directory} (ok : Held dir p) (other : Held dir q)
    (key : Key c k) (left : r.left.1 = p) (some : r.sibling = Option.some (k, y))
    (page : y.1 = q) : Rooted c dir r := by
  refine ⟨left.symm ▸ ok, ?_⟩
  intro _ _ eq
  cases Option.some.inj (some.symm.trans eq)
  exact ⟨key, page.symm ▸ other⟩

end TreeFlow.Cascade
