-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.List.Nat.TakeDrop
import Init.Omega
import Captured
import Anneal.CallSummaryV2
import Anneal.Framework
import Anneal.MirWp.V2Memory.Unaligned
import Anneal.MirWp.V2ReturnMem
import Anneal.MiriTreeBorrows.Calls
import Anneal.MiriTreeBorrows.Ends
import Anneal.MiriTreeBorrows.Entry
import Anneal.MiriTreeBorrows.Locals
import Anneal.MiriTreeBorrows.Ranges
import Anneal.MiriTreeBorrows.Steps
import Anneal.Simd.X86

/-! The states of `mulassign_scalar_gfni` and what it does to the borrow trees.

`Env.at_` gives the state of the machine at a statement of the kernel. The
scripts list what the kernel does to the trees. Each names the tags in the order
in which the kernel creates them, and Lean runs it for every position that a
byte can have relative to the slice, the scalar, and the range of the loop. The
script of an iteration leads from the state that the script `past` gives a byte
back to such a state, so it holds for any number of iterations. -/

namespace Kernel

open Trusted.Framework Trusted.MirAst Trusted.MirSemantics Anneal.Framework
open Anneal.Generic Anneal.InitLemmas Anneal.MirWp Anneal.MiriTreeBorrows
open Anneal.MiriTreeBorrows.Entry Anneal.MiriTreeBorrows.Ranges
open Anneal.MiriTreeBorrows.Script Anneal.MiriTreeBorrows.Steps

-- The kernel uses raw pointers. So the claims are about runs that end with the
-- check of `tbEndRun` (`ofRunsTb`), and so are all these proofs.
attribute [local instance] watchedRuns

/-- The kernel, on the machine that has the features `has`. -/
noncomputable abbrev prog (has : X86Feature → Bool) : Program :=
  entryProgForBody (onX86Machine Captured.program has) 0

noncomputable abbrev byte : MirTy := .int .i8 false

noncomputable abbrev octet : MirTy := Captured.ty_0

/-- `__m512i` -/
noncomputable abbrev vec : MirTy := .simd (.int .i64 true) 8 6

/-! ## States -/

/-- A local, and the tag of the pointer in it. -/
abbrev Slot := LocalSlot × TbTagVal

/-- Locals that are not dead. -/
abbrev Locals := List (Nat × Slot)

noncomputable abbrev val (i : Nat) (v : Val) (tag : TbTagVal := .none) :
    Nat × Slot := (i, .immediate (some v), tag)

noncomputable abbrev int (i n : Nat) : Nat × Slot := val i (usize n)

/-- Local `i`. The locals `unset` have no value, and those in neither list are
dead. -/
noncomputable def slot (unset : List Nat) : Locals → Nat → Slot
  | [], i => (cond (unset.any (Nat.beq i)) (.immediate none) .dead, .none)
  | (j, s) :: rest, i => cond (Nat.beq j i) s (slot unset rest i)

/-- The borrow trees, the counters of the machine, and the root tags. -/
structure Trees where
  tb : MiriTbState
  fid : Nat
  nt : Nat
  roots : List (AllocId × Nat)

/-- What does not change while the function runs: the arguments with their tags,
and the caller's memory. -/
structure Env where
  has : X86Feature → Bool
  cm : CallerMemory
  aid₁ : Option AllocId
  off₁ : UInt64
  len : UInt64
  tag₁ : TbTagVal
  aid₂ : AllocId
  off₂ : UInt64
  tag₂ : TbTagVal

/-- The numbers from `10 * j` to `10 * j + 9`. -/
def tenOf (j : Nat) : List Nat → List Nat
  | [] => []
  | i :: is => cond (Nat.beq (i / 10) j) (i :: tenOf j is) (tenOf j is)

def tenOfVals (j : Nat) : Locals → Locals
  | [] => []
  | (i, s) :: ps =>
    cond (Nat.beq (i / 10) j) ((i, s) :: tenOfVals j ps) (tenOfVals j ps)

/-- `f` of ten locals or fewer, from local `10 * j` on. -/
noncomputable def ten {α : Type} (f : Slot → α) (unset : List Nat)
    (vals : Locals) (j : Nat) : List Nat → List α
  | [] => []
  | i :: is => f (slot unset vals (10 * j + i)) :: ten f unset vals j is

/-- `f` of all 75 locals. Lean compares two such lists faster in parts, most of
which are the same before and after a step. -/
noncomputable abbrev cells {α : Type} (f : Slot → α) (unset : List Nat)
    (vals : Locals) : List α :=
  let part (j : Nat) (is : List Nat) :=
    ten f (tenOf j unset) (tenOfVals j vals) j is
  let is := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  part 0 is ++ (part 1 is ++ (part 2 is ++ (part 3 is ++ (part 4 is ++
    (part 5 is ++ (part 6 is ++ part 7 [0, 1, 2, 3, 4]))))))

namespace Env

variable (e : Env)

/-- The pointer to the slice. -/
noncomputable abbrev start : PtrVal := ⟨e.aid₁, e.off₁, .isize⟩

noncomputable abbrev octets : Val := .slicePtr e.start e.len

noncomputable abbrev scalar : Val := .ptr ⟨some e.aid₂, e.off₂, .isize⟩

/-- The arguments and their tags, which the end of the run checks again. -/
noncomputable abbrev run : TbRun :=
  { argTys := [.ref .mut (.slice byte), .ref .shared octet]
    args := [e.octets, e.scalar], argTags := [e.tag₁, e.tag₂]
    isUnsafe := true, mayBreakRefs := true, rawPtrsUsed := true }

/-- `f` of the locals. Those without storage statements have no value at
first. -/
noncomputable abbrev locals {α : Type} (f : Slot → α) (unset : List Nat)
    (vals : Locals) : List α :=
  cells f ([8, 20, 27, 28, 49] ++ unset)
    (vals ++ [val 1 e.octets e.tag₁, val 2 e.scalar e.tag₂, val 22 .unit])

/-- The kernel at statement `i` of block `b`. -/
noncomputable def at_ (m : MemoryState) (x : Trees) (b i : Nat)
    (unset : List Nat) (vals : Locals) : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 0, blockIdx := b, stmtIdx := i
        locals := e.locals (·.1) unset vals }
      localTags := e.locals (·.2) unset vals }]
    nextFrameId := x.fid, nextTag := x.nt, tbState := x.tb, memTags := []
    allocRootTags := x.roots, callerMem := e.cm, mem := m, run := e.run }

/-- The run may end with the memory `after` for the caller. Its references must
still be valid. -/
def Ends (post : TerminalOut → Prop) (after : CallerMemory) : Prop :=
  refValidInMem (entryMemoryWithCaller after) .mut (.slice byte) e.octets =
      .ok () ∧
    refValidInMem (entryMemoryWithCaller after) .shared octet e.scalar =
      .ok () ∧
    post (.returned ⟨.unit, after⟩)

end Env

/-! ## The script -/

/-- What the kernel does to the borrow trees until the loop. Range 0 is the
slice, range 1 the scalar, and range 2 the range of the loop. -/
abbrev entryOps : List Op := [
  .enter 1, .reborrow 0 0 1 .mutable (some 1) true,
  .reborrow 1 0 2 .shared (some 1) true,
  -- `scalar.byte()`
  .reborrow 1 2 3 .shared none false, .enter 2,
  .reborrow 1 3 4 .shared (some 2) true, .access 1 4 .read, .exit 2,
  -- `octets.as_mut_ptr()`
  .reborrow 0 1 5 .mutable none false, .enter 3,
  .reborrow 0 5 6 .mutable (some 3) false, .exit 3,
  -- `octets.len()`
  .reborrow 0 1 7 .shared none false, .enter 4,
  .reborrow 0 7 8 .shared (some 4) true, .exit 4,
  -- The first borrow of the range of the loop
  .forget 8 1, .access 2 0 .write, .reborrow 2 0 9 .mutable none false]

/-- What the loop did before, with the bytes of range `done`. -/
abbrev past (done : Nat) : List Op :=
  entryOps ++ [.access done 6 .read, .access done 6 .write]

/-- One iteration, which accesses the bytes of range 4. Range 3 has the bytes of
the iterations before, and range 5 those of both. Range 6 is the start of the
range of the loop, which `next` writes. -/
abbrev iterOps (fid : Nat) : List Op := [
  .reborrow 2 9 10 .mutable none false, .enter fid,
  .reborrow 2 10 11 .mutable (some fid) true, .access 2 11 .read,
  .access 6 11 .write, .exit fid, .access 4 6 .read, .access 4 6 .write,
  .forget 8 3, .reborrow 2 0 9 .mutable none false, .check (since (past 5))]

/-- What the kernel does from the last call of `next` to `octets.len() % 64`,
and then `rest`. -/
abbrev exitOps (fid : Nat) (rest : List Op) : List Op :=
  .reborrow 2 9 10 .mutable none false :: .enter fid ::
    .reborrow 2 10 11 .mutable (some fid) true :: .access 2 11 .read ::
    .exit fid :: .access 2 0 .write ::
    .reborrow 0 1 12 .shared none false :: .enter (fid + 1) ::
    .reborrow 0 12 13 .shared (some (fid + 1)) true :: .exit (fid + 1) :: rest

/-- The return. The kernel used each argument only for its place. -/
abbrev endOps : List Op := [.exit 1, .onlyOwn 0 1, .onlyOwn 1 2]

/-- What it does to the last bytes, which are range 4. -/
abbrev lastOps (fid : Nat) : List Op := [
  .reborrow 0 1 14 .shared none false, .enter fid,
  .reborrow 0 14 15 .shared (some fid) true, .exit fid, .access 4 6 .read,
  .access 4 6 .write] ++ endOps

/-- The kernel permits one allocation for the slice and the scalar, but no byte
in both. That of the range is a new one. -/
def Apart (h0 h1 h2 b0 b1 : Bool) : Bool :=
  !(h0 && h2) && !(h1 && h2) && !((h0 && b0) && (h1 && b1))

theorem entry_runs : ∀ h0 h1 b0 b1 : Bool, ((h0 && b0) && (h1 && b1)) = false →
    run [h0, h1] [h0 && b0, h1 && b1]
      (entryOps ++ [.check (since (past 3))]) [] rootTree rootEntries =
        true := by
  decide +kernel

theorem range_runs : ∀ b : Bool, run [false, false, true] [false, false, b]
    (entryOps.drop 17 ++ [.check (since (past 3))])
      [⟨1, [(0, 1), (1, 2)]⟩] rootTree rootEntries = true := by
  decide +kernel

/-- The state at the head of the loop, from the last iteration to the next. -/
theorem next_runs : ∀ h0 h1 h2 b0 b1 b2 b3 b4 b5 : Bool,
    Apart h0 h1 h2 b0 b1 = true → (b3 && b4) = false →
    follows [h0, h1, h2, h0, h0, h0, h2] [h0 && b0, h1 && b1, h2 && b2,
        h0 && b0 && b3, h0 && b0 && b4, h0 && b0 && (b3 || b4), h2 && b2 && b5]
      (past 5)
      [h0, h1, h2, h0] [h0 && b0, h1 && b1, h2 && b2, h0 && b0 && (b3 || b4)]
      [.check (since (past 3))] = true := by
  decide +kernel

theorem first_runs : ∀ h0 h1 h2 b0 b1 b2 : Bool,
    Apart h0 h1 h2 b0 b1 = true →
    follows [h0, h1, h2] [h0 && b0, h1 && b1, h2 && b2] (past 3)
      [h0, h1, h2, h0] [h0 && b0, h1 && b1, h2 && b2, false]
      [.check (since (past 3))] = true := by
  decide +kernel

theorem iter_runs : ∀ h0 h1 h2 b0 b1 b2 b3 b4 b5 : Bool,
    Apart h0 h1 h2 b0 b1 = true → (b3 && b4) = false →
    follows [h0, h1, h2, h0] [h0 && b0, h1 && b1, h2 && b2, h0 && b0 && b3]
      (past 3) [h0, h1, h2, h0, h0, h0, h2] [h0 && b0, h1 && b1, h2 && b2,
        h0 && b0 && b3, h0 && b0 && b4, h0 && b0 && (b3 || b4), h2 && b2 && b5]
      (iterOps 5) = true := by
  decide +kernel

theorem last_runs : ∀ h0 h1 h2 b0 b1 b2 b3 b4 : Bool,
    Apart h0 h1 h2 b0 b1 = true → (b3 && b4) = false →
    follows [h0, h1, h2, h0] [h0 && b0, h1 && b1, h2 && b2, h0 && b0 && b3]
      (past 3) [h0, h1, h2, h0, h0] [h0 && b0, h1 && b1, h2 && b2,
        h0 && b0 && b3, h0 && b0 && b4] (exitOps 5 (lastOps 7)) = true := by
  decide +kernel

theorem no_rest_runs : ∀ h0 h1 h2 b0 b1 b2 b3 : Bool,
    Apart h0 h1 h2 b0 b1 = true →
    follows [h0, h1, h2, h0] [h0 && b0, h1 && b1, h2 && b2, h0 && b0 && b3]
      (past 3) [h0, h1, h2, h0] [h0 && b0, h1 && b1, h2 && b2, h0 && b0 && b3]
      (exitOps 5 endOps) = true := by
  decide +kernel

end Kernel
