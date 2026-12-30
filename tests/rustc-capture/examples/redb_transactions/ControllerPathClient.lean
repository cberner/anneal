-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ControllerPath
import NativeProof

namespace ControllerPath.Client
open MirView MirView.Client

-- The typed operations may have both effects on locals and effects
-- on a shared service. The wrapper below takes its switch from the
-- caller's first argument, then drops the owner on either exit.
structure Memory where
  arg : Nat
  answer : Nat
  pins : Nat
  drops : Nat

def branch := Edge.switch (.copy arg) [(0, 1)] 2
def register := Edge.call ⟨"register", 7⟩ [.copy arg] 0 (some 2)
def assign := Statement.assign ⟨0, []⟩ (.use (.copy arg) false)

inductive Perform : Nat → Instruction → Memory → Memory → Prop where
  | live {x} : Perform 0 (.statement (.live 3)) x x
  | copy {x} : Perform 0 (.statement assign) x { x with answer := x.arg }
  | fork {x} : Perform 0 (.edge branch) x x
  | call {x} : Perform 1 (.edge register) x { x with answer := 17, pins := x.pins + 1 }
  | dead {x} : Perform 2 (.statement (.dead 3)) x x
  | drop {x} : Perform 2 (.edge (.drop arg 3 false)) x { x with drops := x.drops + 1 }
  | done {x} : Perform 3 (.edge .done) x x

def scalar (x : Memory) : Input → Option Nat
  | .copy ⟨1, []⟩ => some x.arg
  | _ => none

def machine : Machine Memory := ⟨scalar, Perform⟩

def holds (e : Flow.Env) (x : Memory) :=
  e 1 = .input 1 ∧
  (e 0 = .input 0 ∨ (e 0 = .input 1 ∧ x.answer = x.arg) ∨
    (e 0 = .result 1 ∧ x.answer = 17))

theorem model : Models machine holds := by
  constructor
  · intro e x a n k state origin read
    change scalar x a = some n at read
    unfold scalar at read
    split at read
    · change e 1 = .lit k at origin
      rw [state.1] at origin
      cases origin
    · cases read
  · intro e pc s x y state change
    cases change with
    | live | dead => exact state
    | copy => exact ⟨state.1, .inr (.inl ⟨state.1, rfl⟩)⟩
  · intro e pc t x y state effect
    cases effect with
    | call => exact ⟨state.1, .inr (.inr ⟨rfl, rfl⟩)⟩
    | fork | drop | done => exact state

def head (n : Nat) : Visit :=
  ⟨0, ⟨[.live 3, assign], branch⟩, some n⟩

def tail : List Visit :=
  [⟨2, ⟨[.dead 3], .drop arg 3 false⟩, none⟩, ⟨3, ⟨[], .done⟩, none⟩]

def accepted := head 0 :: ⟨1, ⟨[], register⟩, none⟩ :: tail

theorem run : Run exampleBody machine (some 0) ⟨0, 0, 0, 0⟩ accepted ⟨0, 17, 1, 1⟩ :=
  .block rfl (.cons .live (.cons .copy .nil)) (.branch rfl) .fork
    (.block rfl .nil .call .call
      (.block rfl (.cons .dead .nil) .drop .drop
        (.block rfl .nil .done .done .endAt)))

theorem skip : Run exampleBody machine (some 0) ⟨1, 0, 0, 0⟩
    (head 1 :: tail) ⟨1, 1, 0, 1⟩ :=
  .block rfl (.cons .live (.cons .copy .nil)) (.branch rfl) .fork
    (.block rfl (.cons .dead .nil) .drop .drop
      (.block rfl .nil .done .done .endAt))

-- The branch list alone would be a legal path for the other input.
theorem swapped {out} : ¬Run exampleBody machine (some 0) ⟨1, 0, 0, 0⟩ accepted out := by
  intro raw
  cases raw with
  | block _ body go =>
    cases body with
    | cons live rest =>
      cases live
      cases rest with
      | cons copied endAt =>
        cases copied
        cases endAt
        cases go with
        | branch read => cases read

def track : Service (Nat × Nat)
  | (i, d), .call 1 _ [.input 1] => some (i+1, d)
  | (i, d), .drop (.input 1) => some (i, d+1)
  | s, _ => some s

def counts (x : Memory) := (x.pins, x.drops)

theorem framed : Frame (action machine holds) counts track := by
  intro pc e effect x y performed
  cases effect with
  | change s =>
    obtain ⟨_, op⟩ := performed
    cases op <;> rfl
  | transfer t k =>
    obtain ⟨env, op, _⟩ := performed
    cases op with
    | fork => cases k <;> rfl
    | done => rfl
    | call =>
      change track (counts _) (.call 1 "register" [e 1]) = _
      rw [env.1]
      rfl
    | drop =>
      change track (counts _) (.drop (e 1)) = _
      rw [env.1]
      rfl

theorem both (law : Law) :
    ∃ log e, Returned exampleBody machine holds ⟨0, 0, 0, 0⟩ accepted
      ⟨0, 17, 1, 1⟩ log e ∧ fold track (0, 0) (observe log []) = some (1, 1) := by
  obtain ⟨log, e, typed, _, observed⟩ :=
    law _ _ _ MirView.client _ _ _ model _ accepted _ ⟨rfl, .inl rfl⟩ run
  exact ⟨log, e, typed, observed _ counts track framed⟩

end ControllerPath.Client
