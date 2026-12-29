-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanInit
import ScanBounds

namespace Scan
open Spec

variable {w : World} {d : Side} {input output answer : Data}
variable {before after : History} {past done : List Page}
variable {h : Nat} {source : Option View} {a b lo hi : Endpoint Bytes}
variable {xs rest : List Entry} {e : Entry} {p : Page} {s : Slots}

def Healthy (v : Data) := ∃ s : Slots, v = s.value false

theorem healthy (p : Page) (a b : Endpoint Bytes) (f g : End) :
    Healthy (opened p a b f g) :=
  ⟨⟨present (.number p), bound a, bound b, slot p f, slot p g⟩, rfl⟩

private theorem iterator_call
    (proof : Trace w .nextFrom [.mutable input, side d] before after answer [output]) :
    Driver w d input before after answer output := by
  refine ⟨?_, proof⟩
  cases d <;> exact .call proof rfl (.done rfl)

theorem report_done (usable : Healthy input) (empty : xs = [])
    (inner : Inner w d input past (.live done) absent (closed (bound lo) (bound hi))) :
    Progress w h source a b d past input xs := by
  let ⟨s, eq⟩ := usable
  subst input
  exact .done empty inner (iterator_call (.call inner rfl (.done rfl)))

theorem report_item {g : Guard} (usable : Healthy input) (pop : Consume d xs e rest)
    (backed : Backed w g e)
    (rem : Remaining w h a b source rest output)
    (inner : Inner w d input past (.live done) (returnedItem g) output) :
    Progress w h source a b d past input xs := by
  let ⟨s, eq⟩ := usable
  subst input
  exact .item pop backed rem inner (iterator_call (.call inner rfl (.done rfl)))

theorem report_error (usable : Healthy input) (denied : w.allow done p = false)
    (inner : Inner w d input past (.failed done p) (returnedError p) (s.value false)) :
    Progress w h source a b d past input xs := by
  let ⟨v, eq⟩ := usable
  subst input
  exact .failed denied inner (iterator_call (.call inner rfl (.done rfl)))

theorem previous_io (w : World) (s : Slots) (log : History) (d : Side) :
    Driver w d (s.value true) log log latched (s.value true) :=
  iterator_call (.done rfl)

theorem closed_inner (w : World) (a b : Endpoint Bytes) (d : Side)
    (past : List Page) :
    let v := closed (bound a) (bound b)
    Inner w d v past (.live past) absent v :=
  .call (prepare_closed d a b past) rfl (.done rfl)

theorem exhausted_driver (w : World) (a b : Endpoint Bytes) (d : Side)
    (past : List Page) :
    let v := closed (bound a) (bound b)
    Driver w d v (.live past) (.live past) absent v :=
  iterator_call (.call (closed_inner w a b d past) rfl (.done rfl))

theorem first_failure (w : World) : FirstFailure w := by
  intro p a b _ _ openBounds d past denied
  let v := opened p a b .pending .pending
  have seek : Trace w .seek [.mutable (fresh p), gap (endpoint d a b)]
      (.live past) (.failed past p) (err (.failure p)) [cursorValue p [] absent true] :=
    .call (.fail denied (.done rfl)) rfl
      (.call (latch_failure p p [] absent) rfl (.done rfl))
  have setup : Trace w .prepare [.mutable v, side d] (.live past) (.failed past p)
      (err (.failure p)) [v] := by
    cases d with
    | front => exact prepare_failed (a := a) (b := b) .front pending seek
    | back => exact prepare_failed (a := a) (b := b) .back pending seek
  have inner : Inner w d v past (.failed past p) (returnedError p) v :=
    .call setup rfl (.done rfl)
  have start := range_bounds (w := w) (log := .live past) p a b
  rw [openBounds] at start
  exact ⟨start, inner, iterator_call (.call inner rfl (.done rfl))⟩

end Scan
