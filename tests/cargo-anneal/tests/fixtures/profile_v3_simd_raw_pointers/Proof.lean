-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.List.Nat.TakeDrop
import Init.Data.UInt.Bitwise
import Init.Omega
import Expected
import Anneal.CallSummaryV2
import Anneal.Framework
import Anneal.MirWp.LeBytesBridge
import Anneal.MirWp.V2Memory.Unaligned
import Anneal.MirWp.V2ReturnMem
import Anneal.MiriTreeBorrows.Claims
import Anneal.MiriTreeBorrows.Ends
import Anneal.MiriTreeBorrows.Entry
import Anneal.MiriTreeBorrows.Steps
import Anneal.Simd.X86

/-!
`xor32` has no undefined behavior under Tree Borrows and has the specified
effect, for every valid entry.

`script` lists what it does to the borrow trees. The kernel evaluates the script
for a byte in neither, one or the other array. The rest of the proof follows the
body, and uses the next operation of the script at each step that has one.
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.Framework Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Unaligned
open Anneal.MiriTreeBorrows Anneal.MiriTreeBorrows.Ends
open Anneal.MiriTreeBorrows.Entry
open Anneal.MiriTreeBorrows.Script Anneal.MiriTreeBorrows.Steps

-- A function of this crate makes a raw pointer from a reference. So the claims
-- are about runs that end with the check of `tbEndRun` (`ofRunsTb`).
attribute [local instance] watchedRuns

/-- Function `i` of the crate on the machine that has the features `has`. -/
noncomputable abbrev prog (has : X86Feature → Bool) (i : Nat) : Program :=
  entryProgForBody (onX86Machine Captured.program has) i

/-! ## States -/

noncomputable abbrev byte : MirTy := .int .i8 false
noncomputable abbrev array : MirTy := .array byte 32
noncomputable abbrev vec : MirTy := .simd (.int .i64 true) 4 5

/-- The pointer to an array, as a reference to the array or a raw pointer. -/
noncomputable abbrev ptr (aid : AllocId) (off : UInt64) : Val :=
  .ptr ⟨some aid, off, .isize⟩

/-- The reference to an array as a slice. -/
noncomputable abbrev slice (aid : AllocId) (off : UInt64) : Val :=
  .slicePtr ⟨some aid, off, .isize⟩ (UInt64.ofNat 32)

/-- What does not change while the body runs. Its tags start at `next`. -/
structure Env where
  features : X86Feature → Bool
  cm : CallerMemory
  roots : List (AllocId × Nat)
  aid₁ : AllocId
  off₁ : UInt64
  aid₂ : AllocId
  off₂ : UInt64
  next : Nat

/-- The locals that are not dead, with their values and tags. -/
abbrev Locals := List (Nat × LocalSlot × TbTagVal)

noncomputable def slot : Locals → Nat → LocalSlot × TbTagVal
  | [], _ => (.dead, .none)
  | (j, s) :: rest, i => if Nat.beq j i then s else slot rest i

namespace Env

variable (e : Env)

noncomputable abbrev a : Val := ptr e.aid₁ e.off₁
noncomputable abbrev b : Val := ptr e.aid₂ e.off₂

/-- The tag with number `i + 1` in the script. -/
noncomputable abbrev names (i : Nat) : Nat := e.next + i

/-- The tag of a pointer that has it. -/
noncomputable abbrev tag (i : Nat) : TbTagVal := .ptrTag (some (e.names i))

/-- The arguments and their tags, which the end of the run checks again. -/
noncomputable abbrev run : TbRun :=
  { argTys := [.ref .shared array, .ref .mut array], args := [e.a, e.b]
    argTags := [e.tag 0, e.tag 1], mayBreakRefs := true
    rawPtrsUsed := true }

/-- The ranges of the script are the two arrays. -/
noncomputable abbrev spans : List Span :=
  [⟨e.aid₁, e.off₁.toNat, 32⟩, ⟨e.aid₂, e.off₂.toNat, 32⟩]

/-- `xor32` at statement `i` of block `b`, with memory `m` and the borrow trees
`tb`. The locals that `live` leaves out are dead. The next frame has the number
`fid`, and `tags` tags have been created. -/
noncomputable def at_ (m : MemoryState) (tb : MiriTbState)
    (fid tags b i : Nat) (live : Locals) : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 1, blockIdx := b, stmtIdx := i
        locals := (List.range 21).map fun i => (slot live i).1 }
      localTags := (List.range 21).map fun i => (slot live i).2 }]
    nextFrameId := fid, nextTag := e.next + tags, tbState := tb, memTags := []
    allocRootTags := e.roots, callerMem := e.cm, mem := m, run := e.run }

/-- The caller's memory after a run that ends with memory `m`. -/
noncomputable abbrev after (m : MemoryState) : CallerMemory :=
  extractCallerMemory e.cm m

end Env

noncomputable abbrev init (i : Nat) (v : Val) (tag : TbTagVal := .none) :
    Nat × LocalSlot × TbTagVal := (i, .immediate (some v), tag)

noncomputable abbrev uninit (i : Nat) : Nat × LocalSlot × TbTagVal :=
  (i, .immediate none, .none)

noncomputable abbrev Env.args (e : Env) : Locals :=
  [init 0 .unit, init 1 e.a (e.tag 0), init 2 e.b (e.tag 1)]

/-! ## The script -/

/-- What the body does to the borrow trees. Range 0 is `a`, and range 1 is `b`.
Tags 1 and 2 are those of the arguments. -/
noncomputable abbrev script : List Op := [
  -- `a.as_ptr()` and the first load
  .reborrow 0 1 3 (kindOf .shared) none false,
  .reborrow 0 3 4 (kindOf .shared) none false,
  .enter 2, .reborrow 0 4 5 (kindOf .shared) (some 2) true, .exit 2,
  .access 0 5 .read,
  -- `b.as_ptr()` and the second load
  .reborrow 1 2 6 (kindOf .shared) none false,
  .reborrow 1 6 7 (kindOf .shared) none false,
  .enter 3, .reborrow 1 7 8 (kindOf .shared) (some 3) true, .exit 3,
  .access 1 8 .read,
  -- `b.as_mut_ptr()` and the store
  .reborrow 1 2 9 (kindOf .mut) none false,
  .reborrow 1 9 10 (kindOf .mut) none false,
  .enter 4, .reborrow 1 10 11 (kindOf .mut) (some 4) false, .exit 4,
  .access 1 11 .write,
  .exit 1,
  -- The run used each argument only for its array.
  .onlyOwn 0 1, .onlyOwn 1 2]

/-- The start of the function and the reborrows of its arguments. -/
noncomputable abbrev entryScript : List Op :=
  .enter 1 :: .reborrow 0 0 1 (kindOf .shared) (some 1) true ::
    .reborrow 1 0 2 (kindOf .mut) (some 1) true :: script

/-- The function's own frame protects its arguments. -/
noncomputable abbrev frames : List MiriFrameProtectors :=
  [⟨1, [(0, 1), (1, 2)]⟩]

/-- The script has no undefined behavior for any byte that is not in both
arrays, wherever they are. -/
theorem script_runs : ∀ here₁ here₂ in₁ in₂ : Bool,
    ((here₁ && in₁) && (here₂ && in₂)) = false →
    run [here₁, here₂] [here₁ && in₁, here₂ && in₂] entryScript [] rootTree
      rootEntries = true := by
  decide +kernel

/-- It has undefined behavior for a byte in both. -/
theorem script_needs_disjoint_arrays :
    run [true, true] [true, true] entryScript [] rootTree rootEntries =
      false := by
  decide +kernel

/-! ## The body -/

section Body

variable (e : Env) {root : AllocId → Nat} {m m' : MemoryState}
  {tb : MiriTbState} {x y z : Val} {post : TerminalOut → Prop}
  {fault : FaultKind → Prop} {n : Nat}

/-- `a.as_ptr()` -/
theorem block0 (h : Runs e.spans root e.names tb frames script)
    (harray : refValidInMem m .shared array e.a = .ok ())
    (hslice : refValidInMem m .shared (.slice byte)
      (slice e.aid₁ e.off₁) = .ok ())
    (hlive : Live m .shared ⟨e.aid₁, e.off₁.toNat, 32⟩)
    (hall : ∀ s, s ∈ e.spans → Live m .shared s)
    (hk : ∀ tb, Runs e.spans root e.names tb frames (script.drop 5) →
      execOutcomeStateTb (prog e.features 1) {} post fault n (e.at_ m tb 3 5 1 0
        (e.args ++ [uninit 3, uninit 4, init 5 e.a (e.tag 4), uninit 6]))) :
    execOutcomeStateTb (prog e.features 1) {} post fault (n + 9)
      (e.at_ m tb 2 2 0 0 e.args) := by
  let l5 := e.args ++ [uninit 3, uninit 4, uninit 5, uninit 6, uninit 7]
  let l6 := e.args ++ [uninit 3, uninit 4, uninit 5, uninit 6,
    init 7 e.a (e.tag 2)]
  let l7 := e.args ++ [uninit 3, uninit 4, uninit 5,
    init 6 (slice e.aid₁ e.off₁) (e.tag 3), uninit 7]
  let l8 := e.args ++ [uninit 3, uninit 4, uninit 5,
    init 6 (slice e.aid₁ e.off₁) (e.tag 3)]
  refine steps (s' := e.at_ m tb 2 2 0 5 l5) 5 rfl ?_
  let ⟨tb1, h1, hr1⟩ := reborrow (st := e.at_ m tb 2 2 0 5 l5)
    (req := .shared) (pt := array) (v := e.a) (vtables := []) (sff := []) h
    rfl rfl ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩ hlive rfl
  refine step (s' := e.at_ m tb1 2 3 0 6 l6) (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (ref_deref rfl rfl rfl rfl harray h1)
      rfl rfl rfl rfl rfl) rfl) ?_
  let ⟨tb2, h2, hr2⟩ := reborrow (st := e.at_ m tb1 2 3 0 6 l6)
    (req := .shared) (pt := .slice byte) (v := slice e.aid₁ e.off₁)
    (vtables := []) (sff := []) hr1
    rfl rfl ⟨_, rfl, rfl, .inr ⟨_, rfl, rfl⟩⟩ hlive rfl
  refine step (s' := e.at_ m tb2 2 4 0 7 l7) (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (unsize rfl rfl rfl harray hslice h2)
      rfl rfl rfl rfl rfl) rfl) ?_
  refine steps (s' := e.at_ m tb2 2 4 0 8 l8) 1 rfl ?_
  let ⟨tb3, h3, hr3⟩ := as_ptr (st := e.at_ m tb2 2 4 0 8 l8)
    (req := .shared) (elem := byte) (vtables := []) (tmeta := {}) (d := 5)
    (i := 0) (parent := 4) (new := 5) hr2 rfl ⟨rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, rfl, .inr ⟨_, rfl, rfl⟩⟩ hlive hall rfl hslice rfl rfl rfl
  exact step (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl h3 rfl rfl rfl) rfl) (hk tb3 hr3)

/-- The load from `a`. -/
theorem block1 (h : Runs e.spans root e.names tb frames (script.drop 5))
    (hload : execCoreCallOpWithMemOutcome m (.ptrReadUnaligned .shared vec)
      [(.rawPtr .shared vec, e.a)] vec = .ok x m)
    (hx : checkValV2 x vec = true)
    (hk : ∀ tb, Runs e.spans root e.names tb frames (script.drop 6) →
      execOutcomeStateTb (prog e.features 1) {} post fault n
        (e.at_ m tb 3 5 2 0 (e.args ++ [init 3 x, uninit 4]))) :
    execOutcomeStateTb (prog e.features 1) {} post fault (n + 4)
      (e.at_ m tb 3 5 1 0
        (e.args ++ [uninit 3, uninit 4, init 5 e.a (e.tag 4), uninit 6])) := by
  let l3 := e.args ++ [uninit 3, init 4 e.a (e.tag 4)]
  refine steps (s' := e.at_ m tb 3 5 1 3 l3) 3 rfl ?_
  let ⟨tb1, h1, hr1⟩ := raw_access (st := e.at_ m tb 3 5 1 3 l3)
    (op := .ptrReadUnaligned .shared vec) (args := [(.rawPtr .shared vec, e.a)])
    (argTags := [e.tag 4]) (tmeta := {}) (d := 3) (recv := {}) (vtables := [])
    h rfl rfl rfl hload rfl
  exact step (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl h1 hx rfl rfl) rfl) (hk tb1 hr1)

/-- `b.as_ptr()` -/
theorem block2 (h : Runs e.spans root e.names tb frames (script.drop 6))
    (harray : refValidInMem m .shared array e.b = .ok ())
    (hslice : refValidInMem m .shared (.slice byte)
      (slice e.aid₂ e.off₂) = .ok ())
    (hlive : Live m .shared ⟨e.aid₂, e.off₂.toNat, 32⟩)
    (hall : ∀ s, s ∈ e.spans → Live m .shared s)
    (hk : ∀ tb, Runs e.spans root e.names tb frames (script.drop 11) →
      execOutcomeStateTb (prog e.features 1) {} post fault n
        (e.at_ m tb 4 8 3 0 (e.args ++ [init 3 x, uninit 8, uninit 9,
          init 10 e.b (e.tag 7), uninit 11]))) :
    execOutcomeStateTb (prog e.features 1) {} post fault (n + 10)
      (e.at_ m tb 3 5 2 0 (e.args ++ [init 3 x, uninit 4])) := by
  let l6 := e.args ++ [init 3 x, uninit 8, uninit 9, uninit 10, uninit 11,
    uninit 12]
  let l7 := e.args ++ [init 3 x, uninit 8, uninit 9, uninit 10, uninit 11,
    init 12 e.b (e.tag 5)]
  let l8 := e.args ++ [init 3 x, uninit 8, uninit 9, uninit 10,
    init 11 (slice e.aid₂ e.off₂) (e.tag 6), uninit 12]
  let l9 := e.args ++ [init 3 x, uninit 8, uninit 9, uninit 10,
    init 11 (slice e.aid₂ e.off₂) (e.tag 6)]
  refine steps (s' := e.at_ m tb 3 5 2 6 l6) 6 rfl ?_
  let ⟨tb1, h1, hr1⟩ := reborrow (st := e.at_ m tb 3 5 2 6 l6)
    (req := .shared) (pt := array) (v := e.b) (vtables := []) (sff := []) h
    rfl rfl ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩ hlive rfl
  refine step (s' := e.at_ m tb1 3 6 2 7 l7) (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (ref_deref rfl rfl rfl rfl harray h1)
      rfl rfl rfl rfl rfl) rfl) ?_
  let ⟨tb2, h2, hr2⟩ := reborrow (st := e.at_ m tb1 3 6 2 7 l7)
    (req := .shared) (pt := .slice byte) (v := slice e.aid₂ e.off₂)
    (vtables := []) (sff := []) hr1
    rfl rfl ⟨_, rfl, rfl, .inr ⟨_, rfl, rfl⟩⟩ hlive rfl
  refine step (s' := e.at_ m tb2 3 7 2 8 l8) (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (unsize rfl rfl rfl harray hslice h2)
      rfl rfl rfl rfl rfl) rfl) ?_
  refine steps (s' := e.at_ m tb2 3 7 2 9 l9) 1 rfl ?_
  let ⟨tb3, h3, hr3⟩ := as_ptr (st := e.at_ m tb2 3 7 2 9 l9)
    (req := .shared) (elem := byte) (vtables := []) (tmeta := {}) (d := 10)
    (i := 1) (parent := 7) (new := 8) hr2 rfl ⟨rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, rfl, .inr ⟨_, rfl, rfl⟩⟩ hlive hall rfl hslice rfl rfl rfl
  exact step (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl h3 rfl rfl rfl) rfl) (hk tb3 hr3)

/-- The load from `b`. -/
theorem block3 (h : Runs e.spans root e.names tb frames (script.drop 11))
    (hload : execCoreCallOpWithMemOutcome m (.ptrReadUnaligned .shared vec)
      [(.rawPtr .shared vec, e.b)] vec = .ok y m)
    (hy : checkValV2 y vec = true)
    (hk : ∀ tb, Runs e.spans root e.names tb frames (script.drop 12) →
      execOutcomeStateTb (prog e.features 1) {} post fault n
        (e.at_ m tb 4 8 4 0 (e.args ++ [init 3 x, init 8 y, uninit 9]))) :
    execOutcomeStateTb (prog e.features 1) {} post fault (n + 4)
      (e.at_ m tb 4 8 3 0 (e.args ++ [init 3 x, uninit 8, uninit 9,
        init 10 e.b (e.tag 7), uninit 11])) := by
  let l3 := e.args ++ [init 3 x, uninit 8, init 9 e.b (e.tag 7)]
  refine steps (s' := e.at_ m tb 4 8 3 3 l3) 3 rfl ?_
  let ⟨tb1, h1, hr1⟩ := raw_access (st := e.at_ m tb 4 8 3 3 l3)
    (op := .ptrReadUnaligned .shared vec) (args := [(.rawPtr .shared vec, e.b)])
    (argTags := [e.tag 7]) (tmeta := {}) (d := 8) (recv := {}) (vtables := [])
    h rfl rfl rfl hload rfl
  exact step (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl h1 hy rfl rfl) rfl) (hk tb1 hr1)

/-- `b.as_mut_ptr()` -/
theorem block4 (h : Runs e.spans root e.names tb frames (script.drop 12))
    (harray : refValidInMem m .mut array e.b = .ok ())
    (hslice : refValidInMem m .mut (.slice byte)
      (slice e.aid₂ e.off₂) = .ok ())
    (hlive : Live m .mut ⟨e.aid₂, e.off₂.toNat, 32⟩)
    (hall : ∀ s, s ∈ e.spans → Live m .shared s)
    (hk : ∀ tb, Runs e.spans root e.names tb frames (script.drop 17) →
      execOutcomeStateTb (prog e.features 1) {} post fault n
        (e.at_ m tb 5 11 5 0 (e.args ++ [init 3 x, init 8 y, init 13 .unit,
          uninit 14, init 15 e.b (e.tag 10), uninit 16]))) :
    execOutcomeStateTb (prog e.features 1) {} post fault (n + 10)
      (e.at_ m tb 4 8 4 0 (e.args ++ [init 3 x, init 8 y, uninit 9])) := by
  let l6 := e.args ++ [init 3 x, init 8 y, init 13 .unit, uninit 14, uninit 15,
    uninit 16, uninit 17]
  let l7 := e.args ++ [init 3 x, init 8 y, init 13 .unit, uninit 14, uninit 15,
    uninit 16, init 17 e.b (e.tag 8)]
  let l8 := e.args ++ [init 3 x, init 8 y, init 13 .unit, uninit 14, uninit 15,
    init 16 (slice e.aid₂ e.off₂) (e.tag 9), uninit 17]
  let l9 := e.args ++ [init 3 x, init 8 y, init 13 .unit, uninit 14, uninit 15,
    init 16 (slice e.aid₂ e.off₂) (e.tag 9)]
  refine steps (s' := e.at_ m tb 4 8 4 6 l6) 6 rfl ?_
  let ⟨tb1, h1, hr1⟩ := reborrow (st := e.at_ m tb 4 8 4 6 l6)
    (req := .mut) (pt := array) (v := e.b) (vtables := []) (sff := []) h
    rfl rfl ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩ hlive rfl
  refine step (s' := e.at_ m tb1 4 9 4 7 l7) (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (ref_deref rfl rfl rfl rfl harray h1)
      rfl rfl rfl rfl rfl) rfl) ?_
  let ⟨tb2, h2, hr2⟩ := reborrow (st := e.at_ m tb1 4 9 4 7 l7)
    (req := .mut) (pt := .slice byte) (v := slice e.aid₂ e.off₂)
    (vtables := []) (sff := []) hr1
    rfl rfl ⟨_, rfl, rfl, .inr ⟨_, rfl, rfl⟩⟩ hlive rfl
  refine step (s' := e.at_ m tb2 4 10 4 8 l8) (Eq.trans
    (assign ⟨rfl, rfl, rfl⟩ rfl rfl (unsize rfl rfl rfl harray hslice h2)
      rfl rfl rfl rfl rfl) rfl) ?_
  refine steps (s' := e.at_ m tb2 4 10 4 9 l9) 1 rfl ?_
  let ⟨tb3, h3, hr3⟩ := as_ptr (st := e.at_ m tb2 4 10 4 9 l9)
    (req := .mut) (elem := byte) (vtables := []) (tmeta := {}) (d := 15)
    (i := 1) (parent := 10) (new := 11) hr2 rfl ⟨rfl, rfl, rfl, rfl⟩
    ⟨_, rfl, rfl, .inr ⟨_, rfl, rfl⟩⟩ hlive hall rfl hslice rfl rfl rfl
  exact step (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl h3 rfl rfl rfl) rfl) (hk tb3 hr3)

/-- The xor. -/
theorem block5 (hx : checkValV2 x vec = true) (hy : checkValV2 y vec = true)
    (hz : checkValV2 z vec = true)
    (hxor : execCoreCallOp m (.simdXor vec) [(vec, x), (vec, y)] vec = .ok z)
    (hk : execOutcomeStateTb (prog e.features 1) {} post fault n
      (e.at_ m tb 5 11 6 0 (e.args ++ [init 3 x, init 8 y, init 13 .unit,
        init 14 e.b (e.tag 10), init 18 z, uninit 19, uninit 20]))) :
    execOutcomeStateTb (prog e.features 1) {} post fault (n + 9)
      (e.at_ m tb 5 11 5 0 (e.args ++ [init 3 x, init 8 y, init 13 .unit,
        uninit 14, init 15 e.b (e.tag 10), uninit 16])) := by
  let l := e.args ++ [init 3 x, init 8 y, init 13 .unit,
    init 14 e.b (e.tag 10), uninit 18]
  refine steps (s' := e.at_ m tb 5 11 5 5 (l ++ [uninit 19])) 5 rfl ?_
  refine step (s' := e.at_ m tb 5 11 5 6 (l ++ [init 19 x]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl hx rfl rfl rfl) rfl) ?_
  refine steps (s' := e.at_ m tb 5 11 5 7 (l ++ [init 19 x, uninit 20]))
    1 rfl ?_
  refine step (s' := e.at_ m tb 5 11 5 8 (l ++ [init 19 x, init 20 y]))
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl hy rfl rfl rfl) rfl) ?_
  have hcall : execCoreCallOpWithVTablesOutcome [] m (.simdXor vec)
      [(vec, x), (vec, y)] vec = .ok z m := by
    have h : execCoreCallOpWithVTablesOutcome [] m (.simdXor vec)
        [(vec, x), (vec, y)] vec =
      match execCoreCallOp m (.simdXor vec) [(vec, x), (vec, y)] vec with
      | .ok v => .ok v m
      | .error k => .fault k := rfl
    rw [h, hxor]
  exact step (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (pure_call rfl hcall) hz rfl rfl) rfl) hk

/-- The store to `b`. -/
theorem block6 (h : Runs e.spans root e.names tb frames (script.drop 17))
    (hstore : execCoreCallOpWithMemOutcome m (.ptrWriteUnaligned vec)
      [(.rawPtr .mut vec, e.b), (vec, z)] .unit = .ok .unit m')
    (hk : ∀ tb, Runs e.spans root e.names tb frames (script.drop 18) →
      execOutcomeStateTb (prog e.features 1) {} post fault n
        (e.at_ m' tb 5 11 7 0 (e.args ++ [init 3 x, init 8 y, init 13 .unit,
          uninit 14, uninit 18]))) :
    execOutcomeStateTb (prog e.features 1) {} post fault (n + 3)
      (e.at_ m tb 5 11 6 0 (e.args ++ [init 3 x, init 8 y, init 13 .unit,
        init 14 e.b (e.tag 10), init 18 z, uninit 19, uninit 20])) := by
  let l2 := e.args ++ [init 3 x, init 8 y, init 13 .unit,
    init 14 e.b (e.tag 10), init 18 z]
  refine steps (s' := e.at_ m tb 5 11 6 2 l2) 2 rfl ?_
  let ⟨tb1, h1, hr1⟩ := raw_access (st := e.at_ m tb 5 11 6 2 l2)
    (op := .ptrWriteUnaligned vec) (args := [(.rawPtr .mut vec, e.b), (vec, z)])
    (argTags := [e.tag 10, .none]) (tmeta := {}) (d := 13) (recv := {})
    (vtables := []) h rfl rfl rfl hstore rfl
  exact step (Eq.trans (core_call ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl h1 rfl rfl rfl) rfl) (hk tb1 hr1)

/-- The return. Both arrays must still be valid. -/
theorem block7 (h : Runs e.spans root e.names tb frames (script.drop 18))
    (hall : ∀ s, s ∈ e.spans → Live m .shared s)
    (hafter : extractReturnMemoryV2 e.cm m
      ((List.range 21).map fun i => (slot e.args i).1) = e.after m)
    (ha : refValidInMem (entryMemoryWithCaller (e.after m)) .shared array e.a =
      .ok ())
    (hb : refValidInMem (entryMemoryWithCaller (e.after m)) .mut array e.b =
      .ok ())
    (hk : post (.returned ⟨.unit, e.after m⟩)) :
    execOutcomeStateTb (prog e.features 1) {} post fault (n + 7)
      (e.at_ m tb 5 11 7 0 (e.args ++ [init 3 x, init 8 y, init 13 .unit,
        uninit 14, uninit 18])) := by
  refine steps (s' := e.at_ m tb 5 11 7 6 e.args) 6 rfl ?_
  let ⟨tb1, h1, h⟩ := exit h rfl rfl hall
  let s := e.at_ m tb1 5 11 7 6 e.args
  let ⟨ha', h⟩ := h.onlyOwn (s := s) rfl rfl
  let ⟨hb', _⟩ := h.onlyOwn (s := s) rfl rfl
  have hsafe : tbCallerSafe (prog e.features 1).vtables
      (e.at_ m tb1 5 11 7 6 e.args) (some (.unit, .unit, .none))
      (extractReturnMemoryV2 e.cm m
        ((List.range 21).map fun i => (slot e.args i).1)) = true := by
    rw [hafter]
    refine caller_safe (uses_kept ((bool_and_iff _ _).mpr
        ⟨(bool_and_iff _ _).mpr ⟨ha', (bool_and_iff _ _).mpr ⟨hb', rfl⟩⟩, rfl⟩)
      rfl) (args_valid rfl rfl (refs_of_list ?_ rfl)) (places_kept rfl rfl)
      rfl rfl
    -- Each array reference passes the additional cursor-loan check
    -- by its type. The two memory checks still have to succeed.
    show (((match refValidInMem (entryMemoryWithCaller (e.after m)) .shared array
        e.a with | .ok () => true | .error _ => false) && true) &&
      (((match refValidInMem (entryMemoryWithCaller (e.after m)) .mut array e.b
        with | .ok () => true | .error _ => false) && true) && true)) = true
    rw [ha, hb]
    rfl
  refine done (Eq.trans (return_ ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    (exit_frame h1 rfl) rfl rfl rfl rfl rfl rfl hsafe) rfl) ?_
  exact (congrArg (fun cm => post (.returned ⟨.unit, cm⟩)) hafter).mpr hk

end Body

/-! ## Bytes -/

def xors (as bs : List UInt8) : List UInt8 :=
  List.zipWith (fun x y => x ^^^ y) as bs

theorem xors_length {as bs : List UInt8} {n : Nat} (ha : as.length = n)
    (hb : bs.length = n) : (xors as bs).length = n := by
  unfold xors
  rw [List.length_zipWith, ha, hb]
  exact Nat.min_self n

private theorem encode_xor : ∀ as bs : List UInt8, as.length = bs.length →
    leBytesOfNat as.length (natOfLeBytes as ^^^ natOfLeBytes bs) = xors as bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    have ih := encode_xor as bs (Nat.succ.inj h)
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hmod : (natOfLeBytes (a :: as) ^^^ natOfLeBytes (b :: bs)) % 256 =
        (a ^^^ b).toNat := by
      rw [show 256 = 2 ^ 8 from rfl, Nat.xor_mod_two_pow, UInt8.toNat_xor]
      unfold natOfLeBytes
      congr 1 <;> omega
    have hdiv : (natOfLeBytes (a :: as) ^^^ natOfLeBytes (b :: bs)) / 256 =
        natOfLeBytes as ^^^ natOfLeBytes bs := by
      rw [show 256 = 2 ^ 8 from rfl, Nat.xor_div_two_pow]
      conv => lhs; unfold natOfLeBytes
      congr 1 <;> omega
    show UInt8.ofNat (_ % 256) :: leBytesOfNat as.length (_ / 256) = _
    rw [hmod, hdiv, ih, UInt8.ofNat_toNat]
    rfl

/-- The xor of the lanes is that of the bytes. -/
theorem pack_xor : ∀ (n : Nat) (as bs : List UInt8),
    as.length = n * 8 → bs.length = n * 8 →
    pack (List.zipWith Anneal.BitVec.xor (unpack n as) (unpack n bs)) =
      xors as bs
  | 0, [], [], _, _ => rfl
  | n + 1, as, bs, ha, hb => by
    have ha1 : (as.take 8).length = 8 := by rw [List.length_take]; omega
    have hb1 : (bs.take 8).length = 8 := by rw [List.length_take]; omega
    have ih := pack_xor n (as.drop 8) (bs.drop 8)
      (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
    have word : ∀ {xs : List UInt8}, xs.length = 8 →
        (BitVec.ofNat 64 (natOfLeBytes xs)).toNat = natOfLeBytes xs :=
      fun {xs} h => by
        have hlt := natOfLeBytes_lt xs
        rw [h] at hlt
        exact Nat.mod_eq_of_lt hlt
    have hx := encode_xor (as.take 8) (bs.take 8) (ha1.trans hb1.symm)
    rw [ha1, ← word ha1, ← word hb1] at hx
    show leBytesOfNat 8 _ ++ pack _ = _
    rw [ih]
    refine (congrArg (· ++ _) hx).trans ?_
    unfold xors
    rw [← List.zipWith_append (ha1.trans hb1.symm), List.take_append_drop,
      List.take_append_drop]

private theorem init_plain : ∀ bs : List UInt8, initBytes? (plain bs) = some bs
  | [] => rfl
  | b :: bs => by
    show (match initBytes? (plain bs) with
      | some bs => some (b :: bs)
      | none => none) = _
    rw [init_plain bs]

/-! ## Arguments -/

/-- An argument of a valid entry points to 32 bytes, with no alignment. -/
structure Arg (m : MemoryState) (req : Mutability) (aid : AllocId)
    (off : UInt64) (alloc : Allocation) (bs : List UInt8) : Prop where
  array : refValidInMem m req array (ptr aid off) = .ok ()
  slice : refValidInMem m req (.slice byte) (slice aid off) = .ok ()
  find : findAllocation aid m.allocations = some alloc
  live : alloc.live = true
  bounds : isInBounds alloc off.toNat (4 * 8) = true
  writable : req = .mut → alloc.mutability = .mut
  bytes : (alloc.bytes.drop off.toNat).take (4 * 8) = plain bs

theorem arg_of {cm : CallerMemory} {tys : List MirTy} {args : List Val}
    {req : Mutability} {v : Val} (hty : checkValV2 v (.ref req array) = true)
    (hplain : callerBytesPlainTb tys args cm = true)
    (hwords : argPtrWordsTb tys args = [])
    (h : refValidInMem (entryMemoryWithCaller cm) req array v = .ok ()) :
    ∃ aid off alloc bs, v = ptr aid off ∧
      Arg (entryMemoryWithCaller cm) req aid off alloc bs := by
  let ⟨p, hp, hw⟩ := (checkValV2_ref_sized_iff rfl rfl).mp hty
  subst hp
  let ⟨aid, alloc, ha, hf, hl, hb, hm, hi, hs⟩ := array_span (n := 4) (a := 5)
    (w := .i8) (k := 32) rfl rfl rfl h
  let ⟨bs, hbs⟩ := plain_of_init _ hi (no_provenance_bytes (no_provenance
    p.offsetBytes.toNat (4 * 8) hplain hwords hf fun _ h => nomatch h))
  have hp : p = ⟨some aid, p.offsetBytes, .isize⟩ := by rw [← ha, ← hw]
  rw [hp] at h hs ⊢
  exact ⟨aid, p.offsetBytes, alloc, bs, rfl, h, hs, hf, hl, hb, hm, hbs⟩

namespace Arg

variable {m : MemoryState} {req : Mutability} {aid : AllocId} {off : UInt64}
  {alloc : Allocation} {bs : List UInt8}

theorem length (h : Arg m req aid off alloc bs) : bs.length = 4 * 8 := by
  have hlen := congrArg List.length h.bytes
  rw [list_drop_take_len _ _ _ (Nat.le_of_ble_eq_true h.bounds)] at hlen
  exact (hlen.trans (List.length_map _)).symm

theorem live_as (h : Arg m req aid off alloc bs) {req' : Mutability}
    (hr : req' = .mut → req = .mut) : Live m req' ⟨aid, off.toNat, 32⟩ :=
  ⟨alloc, h.find, h.live, fun h' _ => h.writable (hr h')⟩

theorem holds (h : Arg m req aid off alloc bs) : Spec.Holds m aid off bs :=
  ⟨_, readBytes_ok_of_alloc (place := ⟨aid, off.toNat⟩) h.find h.live h.bounds
    (isAligned_zero alloc _), by rw [h.bytes]; exact init_plain bs⟩

end Arg

/-! ## Outcomes -/

/-- The function has no undefined behavior, and returns in a way that `post`
permits. -/
def Returns (p : Program) (body : Body) (q : Query)
    (post : Query → Val → CallerMemory → Prop) : Prop :=
  MirProfileV3Tb.wellFormed p q ∧ ¬ MirProfileV3Tb.diverges p q ∧
    ∃ r after,
      (∀ out, MirProfileV3Tb.produces p q out → out = .returned r after) ∧
      ValidMirReturnValTb body r after ∧ post q r after

theorem Returns.of_run {p : Program} {body : Body} {q : Query}
    {post : Query → Val → CallerMemory → Prop} {s : StateTb} (fuel : Nat)
    {r : Val} {after : CallerMemory}
    (hinit : initStateTbWith p {} q = .ok s)
    (hrun : execOutcomeStateTb p {} (fun out => out = .returned ⟨r, after⟩)
      (fun _ => False) fuel s)
    (hret : ValidMirReturnValTb body r after) (hpost : post q r after)
    (hbreaks : programMayBreakRefsTb p = true := by rfl) :
    Returns p body q post :=
  let ⟨hw, hdiv, hout⟩ := Claims.of_run hbreaks hinit hrun
  ⟨hw, hdiv, r, after, fun out h => let ⟨_, h, hm⟩ := hout out h
    by rw [← hm, h]; rfl, hret, hpost⟩

/-! ## `xor32` -/

theorem xor32_run (e : Env) {root : AllocId → Nat} {m : MemoryState}
    {tb : MiriTbState} {al₁ al₂ : Allocation} {as bs : List UInt8}
    {post : TerminalOut → Prop} (hm : m = entryMemoryWithCaller e.cm)
    (h : Runs e.spans root e.names tb frames script)
    (hA : Arg m .shared e.aid₁ e.off₁ al₁ as)
    (hB : Arg m .mut e.aid₂ e.off₂ al₂ bs)
    (hk : post (.returned ⟨.unit, e.after
      (overwrite m al₂ e.off₂.toNat (plain (xors as bs)))⟩)) :
    execOutcomeStateTb (prog e.features 1) {} post (fun _ => False)
      (0 + 7 + 3 + 9 + 10 + 4 + 10 + 4 + 9) (e.at_ m tb 2 2 0 0 e.args) := by
  have hall : ∀ s, s ∈ e.spans → Live m .shared s := fun s hs => by
    cases hs with
    | head => exact hA.live_as fun h => h
    | tail _ hs => cases hs with
      | head => exact hB.live_as fun _ => rfl
      | tail _ hs => cases hs
  have lanes : ∀ {xs : List UInt8},
      checkValV2 (vector (unpack 4 xs)) vec = true :=
    fun {xs} => valid_vector rfl (unpack_length 4 xs)
  have hz : (List.zipWith Anneal.BitVec.xor (unpack 4 as)
    (unpack 4 bs)).length = 4 := rfl
  have hxor : execCoreCallOp m (.simdXor vec)
      [(vec, vector (unpack 4 as)), (vec, vector (unpack 4 bs))] vec =
        .ok (vector (List.zipWith Anneal.BitVec.xor (unpack 4 as)
          (unpack 4 bs))) :=
    have h : ∀ xs ys : List (BitVec 64), xs.length = 4 → ys.length = 4 →
        execCoreCallOp m (.simdXor vec) [(vec, vector xs), (vec, vector ys)]
          vec = .ok (vector (List.zipWith Anneal.BitVec.xor xs ys)) :=
      Anneal.Simd.X86.xorPacked false
    h _ _ (unpack_length 4 as) (unpack_length 4 bs)
  have hstore := store (n := 4) (a := 5) rfl hz hB.find hB.live
    (hB.writable rfl) hB.bounds
  rw [← overwrite_vector, pack_xor 4 as bs hA.length hB.length] at hstore
  refine block0 e h hA.array hA.slice (hA.live_as fun h => h) hall
    fun tb h => ?_
  refine block1 e h (load rfl hA.find hA.live hA.bounds hA.bytes) lanes
    fun tb h => ?_
  refine block2 e h (refValid_shared_of_mut hB.array)
    (refValid_shared_of_mut hB.slice) (hB.live_as fun _ => rfl) hall
    fun tb h => ?_
  refine block3 e h (load rfl hB.find hB.live hB.bounds hB.bytes) lanes
    fun tb h => ?_
  refine block4 e h hB.array hB.slice (hB.live_as fun h => h) hall
    fun tb h => ?_
  refine block5 e lanes lanes (valid_vector rfl hz) hxor ?_
  refine block6 e h hstore fun tb h => ?_
  -- Only the bytes of the second array change, and only to other integers.
  have hids : ∀ a, a ∈ (overwrite m al₂ e.off₂.toNat
      (plain (xors as bs))).allocations →
        a.allocId ∈ allocIdsOf e.cm.allocations := by
    rw [hm]
    exact mem_replaceAllocation_ids (l := e.cm.allocations)
      (fun _ ha => mem_allocIdsOf ha)
  have hkeeps : Keeps m (overwrite m al₂ e.off₂.toNat (plain (xors as bs))) :=
    .overwrite hB.find (by
      rw [show (plain (xors as bs)).length = 32 from
        (List.length_map _).trans (xors_length hA.length hB.length)]
      exact Nat.le_of_ble_eq_true hB.bounds) (plain_init _)
  have hvalid : ∀ {req v}, refValidInMem m req array (.ptr v) = .ok () →
      refValidInMem (entryMemoryWithCaller (e.after (overwrite m al₂
        e.off₂.toNat (plain (xors as bs))))) req array (.ptr v) = .ok () := by
    subst hm
    exact (AnyBytes.array .i8 32 rfl).valid hkeeps.caller
  exact block7 e h (fun s hs => (hall s hs).overwrite hB.find hB.live)
    (extractReturnMemoryV2_of_sub _ hids) (hvalid hA.array) (hvalid hB.array) hk

/-- The arrays do not store pointers. -/
theorem no_pointers (p₁ p₂ : PtrVal) : argPtrWordsTb
    [.ref .shared array, .ref .mut array] [.ptr p₁, .ptr p₂] = [] := by
  let ⟨a₁, _, _⟩ := p₁
  let ⟨a₂, _, _⟩ := p₂
  cases a₁ <;> cases a₂ <;> rfl

/-- The arguments of a valid entry. Their bytes have no provenance, because the
types of the arguments do not store pointers in memory. -/
theorem xor32_args {q : Query} (h : ClaimEntryTb Captured.body_1 q) :
    ∃ aid₁ off₁ al₁ as aid₂ off₂ al₂ bs,
      q.args = [ptr aid₁ off₁, ptr aid₂ off₂] ∧
      Arg (entryMemoryWithCaller q.callerMem) .shared aid₁ off₁ al₁ as ∧
      Arg (entryMemoryWithCaller q.callerMem) .mut aid₂ off₂ al₂ bs ∧
      spanDisjoint (false, aid₁, off₁.toNat, 32) (true, aid₂, off₂.toNat, 32) =
        true := by
  let ⟨args, cm⟩ := q
  let ⟨⟨_, hargs, hrefs, hdisjoint, _⟩, hplain⟩ := h
  let ⟨v₁, v₂, hv, h₁, h₂⟩ := checkArgsMatchV2_pair_inv hargs
  have hv : args = [v₁, v₂] := hv
  subst hv
  let ⟨p₁, hp₁, _⟩ := (checkValV2_ref_sized_iff rfl rfl).mp h₁
  let ⟨p₂, hp₂, _⟩ := (checkValV2_ref_sized_iff rfl rfl).mp h₂
  subst hp₁ hp₂
  have hrefs : (match refValidInMem (entryMemoryWithCaller cm) .shared array
        (.ptr p₁) with | .ok () => true | .error _ => false) = true ∧
      (match refValidInMem (entryMemoryWithCaller cm) .mut array
        (.ptr p₂) with | .ok () => true | .error _ => false) = true := by
    unfold entryRefsValidTb at hrefs
    have h := bool_and_left hrefs
    unfold tbRefsValidList at h
    have h2 := bool_and_right h
    unfold tbRefsValidList at h2
    exact ⟨bool_and_left (bool_and_left h), bool_and_left (bool_and_left h2)⟩
  have ok : ∀ {r : Except FaultKind Unit},
      (match r with | .ok () => true | .error _ => false) = true →
      r = .ok () := fun {r} h => by
    cases r with
    | ok => rfl
    | error => cases h
  have hwords := no_pointers p₁ p₂
  let ⟨aid₁, off₁, al₁, as, he₁, hA⟩ := arg_of h₁ hplain hwords (ok hrefs.1)
  let ⟨aid₂, off₂, al₂, bs, he₂, hB⟩ := arg_of h₂ hplain hwords (ok hrefs.2)
  rw [he₁, he₂] at hdisjoint ⊢
  exact ⟨aid₁, off₁, al₁, as, aid₂, off₂, al₂, bs, rfl, hA, hB,
    bool_and_left (bool_and_left (hdisjoint rfl))⟩

theorem xor32_returns (has : X86Feature → Bool) {q : Query}
    (hq : ClaimEntryTb Captured.body_1 q) :
    Returns (prog has 1) Captured.body_1 q Spec.xored := by
  let ⟨aid₁, off₁, al₁, as, aid₂, off₂, al₂, bs, hargs, hA, hB, hdisjoint⟩ :=
    xor32_args hq
  let ⟨args, cm⟩ := q
  have hargs : args = [ptr aid₁ off₁, ptr aid₂ off₂] := hargs
  subst hargs
  let m := entryMemoryWithCaller cm
  let st := allocated cm m
  let e : Env :=
    ⟨has, cm, st.allocRootTags, aid₁, off₁, aid₂, off₂, st.nextTag⟩
  -- The script starts, and the arguments are reborrowed.
  have hstart : Runs e.spans (rootOf st) e.names st.tbState [] entryScript :=
    start hq.1.1
      (fun s hs => by
        cases hs with
        | head => exact ⟨al₁, hA.find, Nat.le_of_ble_eq_true hA.bounds⟩
        | tail _ hs => cases hs with
          | head => exact ⟨al₂, hB.find, Nat.le_of_ble_eq_true hB.bounds⟩
          | tail _ hs => cases hs)
      fun s _ x => script_runs _ _ _ _ (disjoint_bytes
        (s := ⟨aid₁, off₁.toNat, 32⟩) (t := ⟨aid₂, off₂.toNat, 32⟩) hdisjoint
        rfl s.aid x)
  let entry (tags : Nat) (tb : MiriTbState) : StateTb :=
    { frames := [], nextFrameId := 2, nextTag := st.nextTag + tags
      tbState := tb, memTags := [], allocRootTags := st.allocRootTags
      callerMem := cm, mem := m }
  let ⟨tb1, h1, hr1⟩ := hstart.enter rfl
  let ⟨tb2, h2, hr2⟩ := reborrow (st := entry 0 tb1) (req := .shared)
    (pt := array) (v := e.a) (vtables := []) (sff := []) hr1 rfl rfl
    ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩ (hA.live_as fun h => h) rfl
  let ⟨tb3, h3, hr3⟩ := reborrow (st := entry 1 tb2) (req := .mut)
    (pt := array) (v := e.b) (vtables := []) (sff := []) hr2 rfl rfl
    ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩ (hB.live_as fun h => h) rfl
  have hinit : initStateTbWith (prog has 1) {} ⟨[e.a, e.b], cm⟩ =
      .ok (e.at_ m tb3 2 2 0 0 e.args) := by
    refine (Entry.init (p := prog has 1) (progMeta := {})
      (q := ⟨[e.a, e.b], cm⟩) (body := Captured.body_1) (st := entry 2 tb3)
      (tags := [e.tag 0, e.tag 1]) ⟨rfl, rfl, rfl, rfl, rfl⟩ hq.1 h1
      ?_).trans rfl
    have htags : [e.a, e.b].map (tbStampValFromRoots st.allocRootTags) =
        [.ptrTag (some (rootOf st aid₁)), .ptrTag (some (rootOf st aid₂))] := by
      dsimp only [List.map, tbStampValFromRoots]
      rw [root_tag hA.find, root_tag hB.find]
    show tbRetagParamsLoop {} (entry 0 tb1) (some 1) 1
      [.ref .shared array, .ref .mut array] [e.a, e.b]
      ([e.a, e.b].map (tbStampValFromRoots st.allocRootTags)) [] = _
    rw [htags]
    exact retag h2 (retag h3 rfl)
  -- Only the bytes of the second array change.
  let after := overwrite m al₂ off₂.toNat (plain (xors as bs))
  have hlen : (xors as bs).length = 32 := xors_length hA.length hB.length
  refine .of_run (r := .unit) (after := extractCallerMemory cm after) _ hinit
    (xor32_run e rfl hr3 hA hB rfl) ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩ ?_
  · refine valid_after_write hq.1.1 hB.find ?_
    rw [show (plain (xors as bs)).length = 32 from
      (List.length_map _).trans hlen]
    exact Nat.le_of_ble_eq_true hB.bounds
  · exact ⟨aid₁, aid₂, off₁, off₂, as, bs, after, rfl, hA.holds, hB.holds,
      write_span (size := 32) rfl ((List.length_map _).trans hlen) hB.find
        hB.live (hB.writable rfl) hB.bounds, rfl, rfl⟩

/-! ## The functions without references -/

/-- A frame of its own is all that such a function has in the borrow trees. -/
theorem own_frame {cm : CallerMemory} (h : validCallerMemory cm = true) :
    let st := allocated cm (entryMemoryWithCaller cm)
    ∃ tb tb', miriBeginFrame st.tbState 1 = .ok tb ∧
      miriExitCallFrame (entryMemoryWithCaller cm) tb 1 = .ok tb' := by
  let ⟨tb, h1, hr⟩ := (start (cm := cm) (m := entryMemoryWithCaller cm)
    (spans := []) (ops := [.enter 1, .exit 1]) h (fun _ h => nomatch h)
    fun _ h => nomatch h).enter rfl
  let ⟨tb', h2, _⟩ := exit (m := entryMemoryWithCaller cm) hr rfl rfl
    fun _ h => nomatch h
  exact ⟨tb, tb', h1, h2⟩

theorem tf_avx2_returns (has : X86Feature → Bool) {q : Query}
    (hq : ValidEntryArgsTb Captured.body_0 q) :
    Returns (prog has 0) Captured.body_0 q
      (fun q r after => q.args = [r] ∧ after = q.callerMem) := by
  let ⟨args, cm⟩ := q
  let ⟨v, hv, hty⟩ := checkArgsMatchV2_singleton_inv hq.2.1
  have hv : args = [v] := hv
  subst hv
  let ⟨x, hx, _⟩ := checkValV2_int_iff.mp hty
  subst hx
  let ⟨tb, tb', h1, h2⟩ := own_frame hq.1
  refine .of_run (r := .scalar ⟨.i64, false, x⟩) (after := cm) 2
    (Entry.init (p := prog has 0) (progMeta := {}) (body := Captured.body_0)
      ⟨rfl, rfl, rfl, rfl, rfl⟩ hq h1 rfl) ?_
      ⟨hty, hq.1, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
  refine step (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl hty rfl rfl
    rfl) rfl) ?_
  refine done (Eq.trans (return_ ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    (exit_frame h2 rfl) rfl rfl rfl rfl rfl rfl (caller_safe_of_checked rfl))
      rfl) ?_
  exact congrArg (fun cm => TerminalOut.returned ⟨_, cm⟩)
    (extractReturnMemoryV2_entry_eq _ hq.1)

/-- `det_avx2` on the machine that has the features `has`. -/
noncomputable abbrev det (has : X86Feature → Bool) : Body :=
  { Captured.body_2 with
    basicBlocks := Captured.body_2.basicBlocks.map fun bb =>
      match bb.terminator with
      | .coreCall (.x86Detect f _) args dst target unwind =>
        { bb with
          terminator := .coreCall (.x86Detect f (has f)) args dst target
            unwind }
      | _ => bb }

theorem det_avx2_returns (has : X86Feature → Bool) {q : Query}
    (hq : ValidEntryArgsTb (det has) q) :
    Returns (prog has 2) (det has) q
      (fun q r after => (∃ b, r = .bool b) ∧ after = q.callerMem) := by
  let ⟨args, cm⟩ := q
  have hv : args = [] := checkArgsMatchV2_nil_iff.mp hq.2.1
  subst hv
  let ⟨tb, tb', h1, h2⟩ := own_frame hq.1
  let st := allocated cm (entryMemoryWithCaller cm)
  let last : StateTb :=
    { frames := [{
        frameId := 1
        frame := {
          defId := 2, blockIdx := 3, stmtIdx := 1
          locals := [.immediate (some (.bool (has .avx2))), .dead] }
        localTags := [.none, .none] }]
      nextFrameId := 2, nextTag := st.nextTag, tbState := tb, memTags := []
      allocRootTags := st.allocRootTags, callerMem := cm
      mem := entryMemoryWithCaller cm, run := { argTys := [], args := [] } }
  refine .of_run (r := .bool (has .avx2)) (after := cm) 6
    (Entry.init (p := prog has 2) (progMeta := {}) (body := det has)
      ⟨rfl, rfl, rfl, rfl, rfl⟩ hq h1 rfl) ?_
      ⟨rfl, hq.1, rfl, rfl, rfl, rfl⟩ ⟨⟨_, rfl⟩, rfl⟩
  refine steps (s' := last) 5 rfl ?_
  refine done (Eq.trans (return_ ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
    (exit_frame h2 rfl) rfl rfl rfl rfl rfl rfl (caller_safe_of_checked rfl))
      rfl) ?_
  exact congrArg (fun cm => TerminalOut.returned ⟨_, cm⟩)
    (extractReturnMemoryV2_entry_eq _ hq.1)

/-! ## The envelope -/

theorem satisfies {p : Program} {body : Body} {i : Nat}
    {gaps : List DisclosedGap} {identity : String} {params : List MirTy}
    {ret : MirTy}
    {post : Query → Val → CallerMemory → Prop}
    (hext : body.isExternal = false) (hid : body.identity = identity)
    (hsig : MirProfileV3Tb.bodyMatchesSig body
      (Spec.total identity params ret post).sig = true)
    (hgaps : ∀ g, g ∈ mirProfileV3RequiredGaps body → g ∈ gaps)
    (h : ∀ q, ClaimEntryTb body q →
      Returns (entryProgForBody p i) body q post)
    (hq : ∃ q, ClaimEntryTb body q) :
    BodySatisfiesEntry MirProfileV3Tb p i gaps body
      (Spec.total identity params ret post) := by
  let ⟨q₀, hq₀⟩ := hq
  refine ⟨hext, hid, hsig, hgaps, fun q hq _ => (h q hq).1, fun q hq _ => ?_,
    .inl ⟨rfl, .inl ⟨q₀, hq₀, fun _ => True.intro, True.intro⟩⟩⟩
  let ⟨_, hdiv, r, after, hout, hret, hpost⟩ := h q hq
  refine ⟨fun _ => hdiv, fun r' m h => ?_, fun m h => ?_, fun m h => ?_⟩
  · cases hout _ h
    exact ⟨hret, hpost⟩
  · cases hout _ h
  · cases hout _ h

/-- A caller with one allocation that holds both arrays, at odd offsets. -/
noncomputable def caller : Query :=
  ⟨[ptr 1 1, ptr 1 33], ⟨[
    { allocId := 1, alignLog2 := 0, mutability := .mut
      bytes := List.replicate 65 (.init 0 none) }]⟩⟩

theorem caller_valid : ClaimEntryTb Captured.body_1 caller := by
  refine ⟨⟨?_, ?_, ?_, ?_, rfl⟩, ?_⟩ <;> decide +kernel

/-- The captured crate, on any machine. -/
theorem envelope (has : X86Feature → Bool) :
    let p := onX86Machine Captured.program has
    EnvelopeTheorem (mkEnvelope (mirEnvelopeModel p) p Spec.specs.entries
      Spec.specs.stubs Spec.specs.refutations Spec.specs.claimShapes
      Spec.specs.gaps) := by
  have bodies : ∀ {motive : Nat → Body → Prop}, motive 0 Captured.body_0 →
      motive 1 Captured.body_1 → motive 2 (det has) → ∀ i body,
      Trusted.MirSemantics.getElem? (onX86Machine Captured.program has).bodies i
        = some body → motive i body := by
    intro motive h0 h1 h2 i body h
    match i, h with
    | 0, h => cases h; exact h0
    | 1, h => cases h; exact h1
    | 2, h => cases h; exact h2
    | i + 3, h => cases h
  refine ⟨⟨(by decide : "mir_profile_v3_tb" ≠ ""), rfl, bodies rfl rfl rfl, rfl,
      fun h => (nomatch h), ⟨rfl, .head _⟩, ?_, ?_⟩,
    ?_, ?_, ?_, fun _ h => (nomatch h), fun _ h => (nomatch h), ?_⟩
  · intro cs h
    match cs, h with
    | _, .head _ => exact ⟨rfl, fun _ h => (nomatch h)⟩
    | _, .tail _ (.head _) =>
      exact ⟨rfl, fun g h => .tail _ (.tail _ (.tail _ (match g, h with
        | _, .head _ => .head _)))⟩
  · exact fun g h => .tail _ (.tail _ (.tail _ h))
  · exact fun e h => ⟨.head _, fun _ => ⟨.tail _ (.head _),
      match e, h with
      | _, .head _ | _, .tail _ (.head _) | _, .tail _ (.tail _ (.head _)) =>
        ⟨rfl, rfl⟩⟩⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      True.intro⟩
  · intro e h
    match e, h with
    | _, .head _ =>
      exact ⟨0, Captured.body_0, rfl, satisfies rfl rfl rfl
        (fun g h => .tail _ (match g, h with | _, .head _ => .head _))
        (fun _ => tf_avx2_returns has)
        ⟨⟨[.scalar ⟨.i64, false, 0⟩], ⟨[]⟩⟩, rfl, rfl, rfl, fun _ => rfl, rfl⟩⟩
    | _, .tail _ (.head _) =>
      exact ⟨1, Captured.body_1, rfl, satisfies rfl rfl rfl
        (fun g h => .tail _ (match g, h with
          | _, .head _ => .head _
          | _, .tail _ (.head _) => .tail _ (.head _)))
        (fun _ => xor32_returns has) ⟨_, caller_valid⟩⟩
    | _, .tail _ (.tail _ (.head _)) =>
      exact ⟨2, det has, rfl, satisfies rfl rfl rfl
        (fun g h => .tail _ (match g, h with | _, .head _ => .head _))
        (fun _ => det_avx2_returns has)
        ⟨⟨[], ⟨[]⟩⟩, rfl, rfl, rfl, fun _ => rfl, rfl⟩⟩
  · exact bodies (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))

theorem verify : Expected.claim :=
  have h has := And.intro (envelope has) (And.intro True.intro True.intro)
  ⟨rfl, fun h => (nomatch h), h fun _ => false, h⟩

end Proof
