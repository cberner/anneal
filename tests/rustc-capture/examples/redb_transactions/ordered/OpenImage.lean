-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BuildImage

namespace MVCC.OpenImage
open GuardOps ReaderLive ReadService

-- Only completed calls belong to the acquisition. A failure in the
-- tracker or the snapshot lookup skips the entire constructor.
inductive Nested (M N E : Type) where
  | tracker
  | state (snapshot : TagImage.Invocation M)
  | build (frames : BuildImage.Calls M N E)

structure Calls (M N E : Type) where
  outer : ReaderImage.Calls M
  nested : Nested M N E

abbrev Sample := Calls TagImage.Memory LockImage.Memory EntryImage.Memory

variable {M N E : Type}

def Inside (x : State) : Nested M N E → Attempt → Prop
  | .tracker, .early .tracker => True
  | .state t, .early .snapshot => TagImage.Accepts t (ReaderRun.snapshot true)
  | .build i, .build ok => BuildImage.Started x ok i
  | _, _ => False

def Started (x : State) (i : Calls M N E) (a : Attempt) :=
  ReaderImage.Started i.outer a ∧ Inside x i.nested a

def Linked (x : State) : Nested M N E → Attempt → Stage → Prop
  | .tracker, .early .tracker, .tracker => True
  | .state t, .early .snapshot, .state s => TagImage.Bound t (ReaderRun.snapshot true) s
  | .build i, .build ok, .build s => BuildImage.Bound x ok i s
  | _, _, _ => False

structure Returned (f : PublicMap.File) (x : State) (s : ServiceOps.State)
    (i : Calls M N E) (a : Attempt) (stack : Stack) : Prop where
  outer : ReaderImage.Applied f x s i.outer a stack.stage stack
  inner : Linked x i.nested a stack.stage
  checked : Returns x stack a
  observed : decode stack = some a
  failure : a ≠ .build true → (attempt x a).2 = x ∧
    execute x a = some (none, references x)

-- Supply the primitive replies, interpretations and returning
-- invocations. Recover the complete stack, arithmetic premise and
-- history. No completed read record is part of the premise.
def Law :=
  (∀ x a, (∃ i : Sample, Started x i a) ↔ Possible x a ∧ Fits x a) ∧
  ∀ M N E x (i : Calls M N E) (r : Replies), Started x i (r.attempt x) →
    Fits x (r.attempt x) ∧
    (∀ a, Started x i a → a = r.attempt x) ∧
    ∀ f s, LiveDriver.Ready f x s → ∃ stack, Returned f x s i (r.attempt x) stack

end MVCC.OpenImage
