-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EmptyClient

namespace EmptyEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine

-- Reuse exactly the continuation of the real release-list merge.
-- Substituting another external body, a different return site, or
-- a second copy of the caller frame must invalidate the reply.
private noncomputable def attempt (id : Nat) (change : State → State) :=
  Caller.invoke word.e (fun x => (word.f x).map fun r => (id, change r.2))
    word.q 3600

private def jump (s : State) : State :=
  { s with frames := s.frames.map fun f => { f with blockIdx := 0 } }

private def push (s : State) : State :=
  { s with frames := s.frames ++ s.frames }

example : attempt 15 id = some ⟨success, word.q.callerMem⟩ := by redb_kernel_refl
example : attempt 14 id = none := by redb_kernel_refl
example : attempt 15 jump = none := by redb_kernel_refl
example : attempt 15 push = none := by redb_kernel_refl
example : Caller.invoke word.e word.f word.q 1 = none := by redb_kernel_refl
example : Caller.invoke word.e (fun _ => none) word.q 3600 = none := by
  redb_kernel_refl

-- The return and service checks alone do not test the stack discipline
-- inside a callback. Change only the reported depths. The public
-- invocation still returns the same bytes in both negative controls.
private noncomputable def accountDepth (depth : Nat → Nat) :=
  { word.e with depth := fun x => depth (word.e.depth x) }

private def gap : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => n + 3

example : Caller.heights word.e word.f word.q 3600 = true := by redb_kernel_refl
example : Caller.heights wordTb.e wordTb.f wordTb.q 3600 = true := by redb_kernel_refl
private theorem wrong (g : Nat → Nat)
    (ok : Caller.invoke (accountDepth g) word.f word.q 3600 =
      some ⟨success, word.q.callerMem⟩)
    (bad : Caller.heights (accountDepth g) word.f word.q 3600 = false) :
    ¬ Caller.DepthLaw (accountDepth g) := by
  intro law
  unfold Caller.invoke at ok
  unfold Caller.heights at bad
  cases h : (accountDepth g).boot word.q with
  | error _ => rw [h] at ok; cases ok
  | ok x =>
    rw [h] at ok bad
    have yes := (law word.f 3600 x _ ok).1
    exact Bool.false_ne_true (bad.symm.trans yes)

private theorem endsHigh : Caller.invoke (accountDepth Nat.succ) word.f word.q 3600 =
    some ⟨success, word.q.callerMem⟩ := by redb_kernel_refl
private theorem shifted : Caller.heights (accountDepth Nat.succ) word.f word.q 3600 = false := by
  redb_kernel_refl
private theorem endsRight : Caller.invoke (accountDepth gap) word.f word.q 3600 =
    some ⟨success, word.q.callerMem⟩ := by redb_kernel_refl
private theorem skipped : Caller.heights (accountDepth gap) word.f word.q 3600 = false := by
  redb_kernel_refl

example : ¬ Caller.DepthLaw (accountDepth Nat.succ) := wrong _ endsHigh shifted
example : ¬ Caller.DepthLaw (accountDepth gap) := wrong _ endsRight skipped

end EmptyEdit
