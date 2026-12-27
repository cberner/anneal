-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Captured
import Trusted.MirSemantics.Boundary
import RedbKernel

namespace SeqSeparator
open Trusted.MirAst Trusted.MirSemantics Captured

-- The visible slices start one byte into each allocation. Check both
-- pointer identity and the entire caller memory on every return.
def ptr (i : Nat) : PtrVal := ⟨some i, 1, .isize⟩

def memory (a b : List UInt8) : CallerMemory :=
  let data := fun xs => (55 :: (xs ++ [8])).map fun x => AllocByte.init x none
  ⟨[⟨1, 0, .shared, data a, true⟩, ⟨2, 0, .shared, data b, true⟩]⟩

def args (a b : List UInt8) : Query :=
  ⟨[.slicePtr (ptr 1) (UInt64.ofNat a.length),
    .slicePtr (ptr 2) (UInt64.ofNat b.length)], memory a b⟩

noncomputable def run : Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | i + 1, s =>
    match evalStepV2 program s with
    | .step t => run i t
    | result => result

noncomputable def call (a b : List UInt8) : StepResult State TerminalOut :=
  match initStateV2 program (args a b) with
  | .ok s => run 400 s
  | .error k => .fault k

def result (a b : List UInt8) (id : Nat) (n : UInt64) : StepResult State TerminalOut :=
  .done (.returned ⟨.adtVal 0 (.tuple [.slicePtr (ptr id) n]), memory a b⟩)

theorem admitted : program.bodies.all (BodyStaticAdmittedV2 program) = true :=
  by decide +kernel


-- Short-circuit on the first pair. The suffix bytes need no relation
-- to one another, and neither input may be overwritten by the callback.
theorem stop : ∀ x y : UInt8,
    call [1, x] [2, y] = result [1, x] [2, y] 2 1 := by redb_kernel_refl

-- Count the matching byte and the next, distinguishing byte.
theorem shared : ∀ x y : UInt8, call [9, 3, x] [9, 4, y] =
    result [9, 3, x] [9, 4, y] 2 2 := by redb_kernel_refl

-- A right prefix equal to the whole right key is never a separator.
theorem strict : call [1, 255] [2] = result [1, 255] [2] 1 2 :=
  by redb_kernel_refl

-- Run to the end of the shorter iterator, including an empty left key.
theorem exhausted : call [4, 3] [4, 3, 0] = result [4, 3] [4, 3, 0] 1 2 :=
  by redb_kernel_refl

theorem empty : call [] [8] = result [] [8] 1 0 :=
  by redb_kernel_refl


end SeqSeparator
