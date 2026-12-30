-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedChoices
import ControllerRunProof

namespace MVCC.TypedCalls
open MirView

variable {b : Body} {name : String} {p : Flow.Body} {ds : List Nat}
  {n : Nat} {t : Call} {events : List Flow.Event}

theorem chunks (link : Matches b name p) (n s) :
    view (native b n s) = projected p n (view s) := by
  induction n generalizing s with
  | zero => rfl
  | succ _ ih =>
    rw [native, ih, projected, link.all]

theorem once (link : Matches b name p) :
    Flow.trace p ds = some events ↔
      ∃ t, Uses b ds t ∧ t.events = events ∧ At b t 1 := by
  rw [complete _ _ _ link]
  constructor
  · intro proof
    obtain ⟨log, env, raw, out⟩ := proof
    let call := Call.mk log env
    have fixed := recovered (b := b) (n := 1) (t := call) (ds := ds) raw
    exact ⟨call, ⟨⟨1, fixed.2⟩, fixed.1⟩, out.symm, fixed.2⟩
  · intro proof
    obtain ⟨call, ⟨_, rfl⟩, rfl, raw⟩ := proof
    exact ⟨_, _, raw, rfl⟩

theorem finalState (n : Nat) (b : Body) (t : Call) :
    native b n t.exit = t.exit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [native, show run b none t.exit = t.exit from rfl, ih]

theorem same (link : Matches b name p) (ok : Flow.trace p ds = some events)
    (use : Uses b ds t) : t.events = events := by
  obtain ⟨first, ⟨_, saved⟩, output, start⟩ := (once link).mp ok
  obtain ⟨⟨n, finished⟩, binding⟩ := use
  rw [At, binding] at finished
  cases n with
  | zero => cases finished
  | succ n =>
    have initial : run b none (entry 0 ds) = first.exit := saved ▸ start
    rw [native, initial, finalState] at finished
    have observation := congrArg view finished
    change Flow.Step.done first.events first.state = .done t.events t.state at observation
    exact (Flow.Step.done.inj observation).1.symm.trans output

-- The same local frame that interprets an individual effect gives the
-- final service state after an arbitrarily long execution. A hidden
-- effect or an event excluded by this service preserves its view.
theorem filtered {Mem S} {op : Primitive Mem} {read : Mem → S} {act : Service S}
    {test} (frame : Frame op read (listen test act)) {initial log final}
    (path : Applies op initial log final) (tail : List Flow.Event) :
    fold act (read initial) ((observe log tail).filter test) =
      fold act (read final) (tail.filter test) := by
  induction path generalizing tail with
  | start => rfl
  | @snoc log pc env effect middle final _ hop ih =>
    have seen := frame pc env effect middle final hop
    unfold observe
    cases ev : visible pc env effect with
    | none =>
      rw [ev] at seen
      exact (ih tail).trans (congrArg (fun x => fold act x (tail.filter test)) seen)
    | some event =>
      rw [ev] at seen
      change listen test act (read middle) event = some (read final) at seen
      refine (ih (event :: tail)).trans ?_
      rw [listen] at seen
      rw [List.filter_cons]
      cases hit : test event with
      | false =>
        rw [hit] at seen
        exact congrArg (fun x => fold act x (tail.filter test)) (Option.some.inj seen)
      | true =>
        rw [hit] at seen
        change fold act (read middle) (event :: tail.filter test) = _
        dsimp only [fold, List.foldl_cons, Option.bind]
        rw [show act (read middle) event = some (read final) from seen]

theorem effect {S} {test : Flow.Event → Bool} {act : Service S} {s y : S}
    (stop : ∀ value, test (.returned value) = false)
    (result : fold act s (t.events.filter test) = some y) : Effect t test act s (fun z => z = y) := by
  intro mem op read frame before after start steps
  have h := filtered frame steps [.returned (t.state 0)]
  rw [start, List.filter_cons, stop] at h
  exact Option.some.inj (h.symm.trans result)

theorem law : Law := by
  intro b name p link
  refine ⟨chunks link, fun _ _ _ h => recovered h, ?_,
    fun _ _ _ ok use => same link ok use, ?_⟩
  · exact fun _ _ => once link
  intro n t raw
  have proof := chunks link n (entry 0 t.path)
  rw [show native b n (entry 0 t.path) = t.exit from raw] at proof
  exact ⟨proof.symm, fun _ _ _ _ _ stop result => effect stop result⟩

theorem issue {b name p ds events} (link : MirView.Matches b name p)
    (ok : Flow.trace p ds = some events) : ∃ t, Uses b ds t := by
  obtain ⟨t, valid, _, _⟩ := (once link).mp ok
  exact ⟨t, valid⟩

theorem bind {α β : Type} {s : Option α} {k : α → Option β} {y}
    (got : s.bind k = some y) : ∃ x, s = some x := by
  cases h : s with
  | none => rw [h] at got; cases got
  | some x => exact ⟨x, rfl⟩

theorem mapped {α β : Type} {s : Option α} {k : α → β} {y}
    (got : s.map k = some y) : ∃ x, s = some x := by
  cases h : s with
  | none => rw [h] at got; cases got
  | some x => exact ⟨x, rfl⟩

theorem played {b name p ds events t} (link : MirView.Matches b name p)
    (ok : Flow.trace p ds = some events) (use : Uses b ds t) :
    Flow.trace p ds = some t.events := by
  rw [same link ok use, ok]

end MVCC.TypedCalls
