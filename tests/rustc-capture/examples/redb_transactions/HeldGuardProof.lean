-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HeldGuardClient

namespace MVCC.HeldGuard
open Isolation PhysicalDriver
open ServiceOps (State)

variable {M : Type} {a : Api M} {x y : World M} {s t : State}
  {p : Nat} {xs : List (Driver.Input M)}

theorem Wait.interval (wait : Wait a x s p xs y t) (laws : Laws a)
    (ok : Valid a x) (link : NativeDispatch.Usable a x s) :
    Run a x s xs y t ∧ Delayed.Interval a p x (xs.map Driver.Input.event) y := by
  induction wait with
  | nil => exact ⟨.nil, .nil⟩
  | @snoc xs y t e z u past op other ih =>
    refine ⟨ih.1.snoc op, ?_⟩
    let ⟨_, valid, last⟩ := ih.1.refine laws ok link
    have step : Step a y e z := (op.refine laws valid last).1.step
    rw [List.map_append]
    cases step with
    | read access => exact .read ih.2 access
    | admin job => exact .admin ih.2 job other
    | change edit => exact .sibling ih.2 edit other.1 other.2
    | _ => cases other

theorem law : Law := by
  intro M a x s p xs y t w laws ok link live test wait
  let ⟨run, interval⟩ := wait.interval laws ok link
  let ⟨_, valid, last⟩ := run.refine laws ok link
  let ⟨_, _, _, v, active, _⟩ := interval.kept laws ok live
  have start := link (ok.writer w live).issued.2.2.2.2
  have finish := last (valid.writer v active).issued.2.2.2.2
  let ⟨_, bytes, allowed, write, draft, current, id, contents, release⟩ :=
    GuardDrop.law _ _ _ _ _ _ _ _ _ laws ok live start.aligned.memory
      finish.aligned.memory test interval
  refine ⟨interval, bytes, allowed, draft, current, id, contents, ?_⟩
  intro raw len j k old directory table system m found effect c z input
  have update : ChangeOf a y draft j c :=
    .update k none (some old) directory table m system found effect
  have next : Run a x s input z t :=
    run.snoc (.change current (.step .nil (write raw len)) update)
  exact ⟨next, (next.refine laws ok link).1,
    (release raw len k old directory table system m found effect).2.2.2⟩

end MVCC.HeldGuard
