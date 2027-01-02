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
import Anneal.CallSummaryV2
import Anneal.Framework
import Anneal.MirWp.V2ReturnMem
import Anneal.MiriTreeBorrows.Claims
import Anneal.MiriTreeBorrows.Ends
import Anneal.MiriTreeBorrows.Entry
import Anneal.MiriTreeBorrows.Handles
import Anneal.MiriTreeBorrows.Locals
import Anneal.MiriTreeBorrows.Panic
import Anneal.MiriTreeBorrows.Steps
import Anneal.MiriTreeBorrows.Vectors

/-!
What the proofs about two slices of a vector share: the state of the function,
the steps that many of its statements take, and what the slices do to the borrow
trees.
-/

namespace Slices

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.Framework Anneal.Generic Anneal.InitLemmas Anneal.MirWp
open Anneal.MiriTreeBorrows Anneal.MiriTreeBorrows.Ends
open Anneal.MiriTreeBorrows.Entry
open Anneal.MiriTreeBorrows.Fields Anneal.MiriTreeBorrows.Script
open Anneal.MiriTreeBorrows.Segments Anneal.MiriTreeBorrows.Steps
open Anneal.MiriTreeBorrows.Vectors

-- Both functions use raw pointers. So the claims about them are about runs that
-- end with the check of `tbEndRun` (`ofRunsTb`), and so are all these proofs.
attribute [local instance] watchedRuns

/-! ## States -/

noncomputable abbrev byte : MirTy := .int .i8 false

noncomputable abbrev usizeTy : MirTy := .int .isize false

/-- The type of the result. -/
noncomputable abbrev pairTy : MirTy :=
  .tuple [.ref .mut (.slice byte), .ref .shared (.slice byte)]

/-- What does not change while the function runs. Its arguments are `self`, `i`,
and `j`. The vector is at the start of `self`. Its buffer starts at `start` of
allocation `block`, if it has one. The slices have `n` bytes. The tags of the
function start at `next`, and `roots` are the root tags before that. -/
structure Env where
  cm : CallerMemory
  roots : List (AllocId × Nat)
  memTags : List MemPtrTag
  aid : AllocId
  off : UInt64
  block : Option AllocId
  start : UInt64
  cap : UInt64
  len : UInt64
  n : Nat
  i : Nat
  j : Nat
  next : Nat

/-- Locals with their values and tags. -/
abbrev Locals := List (Nat × Val × TbTagVal)

/-- Local `i`. It is dead if it is in neither list. -/
noncomputable def slot (unset : List Nat) : Locals → Nat → LocalSlot × TbTagVal
  | [], i =>
    (cond (unset.any (Nat.beq i)) (.immediate none) .dead, .none)
  | (j, v, tag) :: rest, i =>
    cond (Nat.beq j i) (.immediate (some v), tag) (slot unset rest i)

namespace Env

variable (e : Env)

/-- The caller's memory, which the function does not change. -/
noncomputable abbrev given : MemoryState := entryMemoryWithCaller e.cm

/-- The allocation of `i`, and that of `j`. Both are in memory after
`assert_ne!(i, j)`, which borrows them. -/
noncomputable abbrev idI : AllocId := e.given.nextAllocId

noncomputable abbrev idJ : AllocId := e.idI + 1

noncomputable abbrev memI : MemoryState := withSlot e.given 3 (usizeBytes e.i)

/-- The memory after `assert_ne!(i, j)`. -/
noncomputable abbrev mem : MemoryState := withSlot e.memI 3 (usizeBytes e.j)

noncomputable abbrev slotI : Allocation := slotOf e.given 3 (usizeBytes e.i)

noncomputable abbrev slotJ : Allocation := slotOf e.memI 3 (usizeBytes e.j)

/-- The memory after the return, which ends the allocations of `i` and `j`. -/
noncomputable abbrev last : MemoryState :=
  Locals.ended (Locals.ended e.mem e.slotI) e.slotJ

/-- `self` -/
noncomputable abbrev self : Val := .ptr ⟨some e.aid, e.off, .isize⟩

noncomputable abbrev buf : PtrVal := ⟨e.block, e.start, .isize⟩

/-- `p.add(k)` -/
noncomputable abbrev ptr (k : Nat) : PtrVal :=
  ⟨e.block, UInt64.ofNat (e.start.toNat + k), .isize⟩

/-- The slice of `n` bytes at `p.add(k)`. -/
noncomputable abbrev slice (k : Nat) : Val :=
  .slicePtr (e.ptr k) (UInt64.ofNat e.n)

/-- What the function returns. -/
noncomputable abbrev pair : Val :=
  .tuple [e.slice (e.i * e.n), e.slice (e.j * e.n)]

/-- The tag with number `k + 1` in the script after `assert_ne!(i, j)`, which
creates eight tags. -/
noncomputable abbrev names : Nat → Nat
  | 0 => e.next
  | k + 1 => e.next + (k + 9)

noncomputable abbrev tag (k : Nat) : TbTagVal := .ptrTag (some (e.names k))

/-- The tag of the buffer pointer. -/
noncomputable abbrev bufTag : TbTagVal :=
  .ptrTag (tbLookupMemTag e.aid (e.off.toNat + vecPtrOffsetV2) e.memTags)

noncomputable abbrev args : Locals := [(1, e.self, .ptrTag (some e.next))]

noncomputable abbrev query : Query := ⟨[e.self, usize e.i, usize e.j], e.cm⟩

/-- What a run of the function, which uses raw pointers, records at its start.
`self` points to a `slab`, and has the tag `next`. -/
noncomputable abbrev started (slab : MirTy) (isUnsafe : Bool) : TbRun :=
  { argTys := [.ref .mut slab, usizeTy, usizeTy], args := e.query.args
    argTags := [.ptrTag (some e.next), .none, .none], memTags := e.memTags
    isUnsafe, mayBreakRefs := true, rawPtrsUsed := true }

/-- The root tags after `assert_ne!(i, j)`. -/
noncomputable abbrev newRoots : List (AllocId × Nat) :=
  (e.idJ, e.next + 3) :: (e.idI, e.next + 1) :: e.roots

/-- Local `k` after `assert_ne!(i, j)`. The locals `unset` have no value, and
`vals` have one. The other locals are dead. -/
noncomputable def later (unset : List Nat) (vals : Locals) (k : Nat) :
    LocalSlot × TbTagVal :=
  cond (Nat.beq k 2) (.indirect ⟨e.idI, 0⟩, .none)
    (cond (Nat.beq k 3) (.indirect ⟨e.idJ, 0⟩, .none)
      (slot unset (vals ++ e.args) k))

/-- The function at statement `i` of block `b` after `assert_ne!(i, j)`, with
the borrow trees `tb`. The next frame has the number `fid`, and the next tag is
`nt`. -/
noncomputable def state (run : TbRun) (locals : List (LocalSlot × TbTagVal))
    (tb : MiriTbState) (fid nt b i : Nat) : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 0, blockIdx := b, stmtIdx := i, locals := locals.map (·.1) }
      localTags := locals.map (·.2) }]
    nextFrameId := fid, nextTag := nt, tbState := tb, memTags := e.memTags
    allocRootTags := e.newRoots
    callerMem := e.cm, mem := e.mem, run }

/-- The borrow trees that a run starts with. -/
noncomputable abbrev first : StateTb := allocated e.cm e.given

/-- The root tags of the allocations. -/
noncomputable abbrev root : AllocId → Nat :=
  withRoot (withRoot (rootOf e.first) e.idI (e.next + 1)) e.idJ (e.next + 3)

/-- The two slices, in the buffer `b`. -/
noncomputable abbrev part₁ (b : AllocId) : Span :=
  ⟨b, e.start.toNat + e.i * e.n, e.n⟩

noncomputable abbrev part₂ (b : AllocId) : Span :=
  ⟨b, e.start.toNat + e.j * e.n, e.n⟩

end Env

noncomputable abbrev int (i n : Nat) : Nat × Val × TbTagVal :=
  (i, usize n, .none)

noncomputable abbrev bool (i : Nat) (b : Bool) : Nat × Val × TbTagVal :=
  (i, .bool b, .none)

noncomputable abbrev unit (i : Nat) : Nat × Val × TbTagVal := (i, .unit, .none)

/-- The result of a checked operator. -/
noncomputable abbrev checked (i x : Nat) (over : Bool) :
    Nat × Val × TbTagVal :=
  (i, .tuple [usize x, .bool over], .none)

theorem checked_valid {x : Nat} {over : Bool} (hx : x < 2 ^ 64) :
    checkValV2 (.tuple [usize x, .bool over])
      (.tuple [.int .isize false, .bool]) = true := by
  show (checkValV2 (usize x) (.int .isize false) && _) = true
  rw [usize_valid hx]
  rfl

/-- The function's own frame protects `self`. -/
abbrev frames : List MiriFrameProtectors := [⟨1, [(0, 1)]⟩]

/-- What the memory `m` has at `self`. It is the caller's memory, or one with
more allocations. -/
structure HasVec (e : Env) (m : MemoryState) (a : Allocation) : Prop where
  memory : validCallerMemory e.cm = true
  frame : MemFrameExt keepAll e.given m
  given : findAllocation e.aid e.given.allocations = some a
  vec : IsVec m e.aid a e.off byte e.buf e.cap e.len
  room : ∀ b, e.buf.allocId = some b → vecIsEmptyTb byte e.cap = false
  i : e.i < 2 ^ 64
  j : e.j < 2 ^ 64
  n : e.n < 2 ^ 64

/-! ## Steps -/

section Steps

variable {prog : Program} {body : Body} {post : TerminalOut → Prop} {n : Nat}
  {fault : FaultKind → Prop}

/-- `k` steps, and then one that has a proof of its own. -/
theorem steps_and {k : Nat} {s s1 s2 : StateTb}
    (h1 : runNStepsTb prog {} k s = some s1)
    (h2 : evalStepTbWith prog {} 0 s1 = .step s2)
    (h : execOutcomeStateTb prog {} post fault n s2) :
    execOutcomeStateTb prog {} post fault (n + 1 + k) s :=
  steps k h1 (step h2 h)

/-- `k` steps, and then the assignment of a `usize` to a local. -/
theorem set_int {k d x : Nat} {s s1 s2 : StateTb} {bb : BasicBlock}
    {f : FrameTb} {rv : Rvalue} {old : Option Val} {ls1 ls2 : List LocalSlot}
    {ts1 ts2 : List TbTagVal} (hx : x < 2 ^ 64)
    (h1 : runNStepsTb prog {} k s = some s1)
    (hc : Cursor prog s1 f [] body bb)
    (hstmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨d, []⟩ rv))
    (hty : placeStaticTyV2 body.locals ⟨d, []⟩ = some (.int .isize false))
    (hrv : evalRvalueTb (lookupBodyTbMeta f.frame.defId body.tbMeta []) (some d)
      body.locals f.frame.locals f.localTags s1 (.int .isize false) rv
        body.vtables = .ok (usize x, .none, ls1, ts1, s1))
    (hslot : Trusted.MirSemantics.getElem? ls1 d = some (.immediate old))
    (hls : Trusted.MirSemantics.setElem? ls1 d (.immediate (some (usize x))) =
      some ls2)
    (hts : Trusted.MirSemantics.setElem? ts1 d .none = some ts2)
    (hcopy : checkAssignCopyHazardV2 body.locals f.frame.locals s1.mem
      (.local d) (.int .isize false) rv = .ok ())
    (hs2 : { s1 with frames := [{ f with
        frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1, locals := ls2 }
        localTags := ts2 }] } = s2)
    (h : execOutcomeStateTb prog {} post fault n s2) :
    execOutcomeStateTb prog {} post fault (n + 1 + k) s :=
  steps k h1 (step (Eq.trans (assign hc hstmt hty hrv hslot (usize_valid hx) hls
    hts hcopy) (congrArg _ hs2)) h)

variable {e : Env} {m : MemoryState} {a : Allocation}

/-- A step that aborts. -/
theorem aborts {s final : StateTb} (hv : HasVec e m a)
    (h : evalStepTbWithState prog {} 0 s = tbEndRun prog s none
      (.aborted (extractCallerMemory e.cm m)) final)
    (hkept : tbUsesKept prog.vtables s = true)
    (habort : post (.aborted e.cm)) :
    execOutcomeStateTb prog {} post fault (n + 1) s := by
  refine done (out := .aborted (extractCallerMemory e.cm m)) ?_ ?_
  · unfold evalStepTbWith
    rw [h]
    unfold tbEndRun
    dsimp only
    rw [hkept]
    rfl
  · rw [Panic.memory_same hv.memory hv.frame]
    exact habort

/-- A panic with a message. -/
theorem panics {s : StateTb} {bytes : List AllocByte} {align : Nat}
    (hv : HasVec e m a)
    (h : evalStepTbWith prog {} 0 s = .done (.aborted (extractCallerMemory e.cm
      (allocRodataMemory m bytes align).1)))
    (habort : post (.aborted e.cm)) :
    execOutcomeStateTb prog {} post fault (n + 1) s :=
  done h (by
    rw [Panic.memory_kept hv.memory hv.frame]
    exact habort)

/-- A checked operator with the exact result `x`. The assertion after it aborts
if the result does not fit. `s2` is the state in between. -/
theorem set_checked {x : Nat} {op : BinOp} {l r : Val} {s1 : StateTb}
    {s2 : Nat → Bool → StateTb} (hv : HasVec e m a)
    (hop : evalBinOp op l r =
      .ok (.tuple [usize (x % 2 ^ 64), .bool (decide (2 ^ 64 ≤ x))]))
    (hstep : ∀ {y over}, y < 2 ^ 64 →
      evalBinOp op l r = .ok (.tuple [usize y, .bool over]) →
      evalStepTbWith prog {} 0 s1 = .step (s2 y over))
    (hassert : ∀ y, ∃ final, evalStepTbWithState prog {} 0 (s2 y true) =
      tbEndRun prog (s2 y true) none (.aborted (extractCallerMemory e.cm m))
        final)
    (hkept : ∀ y, tbUsesKept prog.vtables (s2 y true) = true)
    (habort : 2 ^ 64 ≤ x → post (.aborted e.cm))
    (hk : x < 2 ^ 64 →
      execOutcomeStateTb prog {} post fault (n + 1) (s2 x false)) :
    execOutcomeStateTb prog {} post fault (n + 1 + 1) s1 := by
  cases Nat.lt_or_ge x (2 ^ 64) with
  | inl hlt =>
    rw [decide_eq_false (Nat.not_le_of_lt hlt), Nat.mod_eq_of_lt hlt] at hop
    exact step (hstep hlt hop) (hk hlt)
  | inr hge =>
    rw [decide_eq_true hge] at hop
    let ⟨_, hassert⟩ := hassert (x % 2 ^ 64)
    exact step (hstep (Nat.mod_lt _ (by decide)) hop)
      (aborts hv hassert (hkept _) (habort hge))

end Steps

/-! ## `assert_ne!(i, j)` -/

section Assertion

noncomputable abbrev refTy : MirTy := .ref .shared usizeTy

/-- A body that starts with `assert_ne!(i, j)`. It goes on at block `target`, or
at block 1 if the numbers are equal. -/
noncomputable abbrev asserts (b : Body) (target : BasicBlockId)
    (ret self : MirTy) (tys : List MirTy) (blocks : List BasicBlock) : Body :=
  { b with
    locals := ret :: self :: usizeTy :: usizeTy :: .unit ::
      .tuple [refTy, refTy] :: refTy :: refTy :: refTy :: refTy :: .bool ::
        usizeTy :: usizeTy :: tys
    basicBlocks := {
      statements := [.storageLive 4, .storageLive 5, .storageLive 6,
        .assign ⟨6, []⟩ (.ref .shared ⟨2, []⟩), .storageLive 7,
        .assign ⟨7, []⟩ (.ref .shared ⟨3, []⟩),
        .assign ⟨5, []⟩ (.aggregateTuple [.move ⟨6, []⟩, .move ⟨7, []⟩]),
        .storageDead 7, .storageDead 6, .nop, .storageLive 8,
        .assign ⟨8, []⟩ (.useRetag (.copy ⟨5, [.field 0 refTy]⟩)),
        .storageLive 9,
        .assign ⟨9, []⟩ (.useRetag (.copy ⟨5, [.field 1 refTy]⟩)),
        .storageLive 10, .storageLive 11,
        .assign ⟨11, []⟩ (.use (.copy ⟨8, [.deref]⟩)), .storageLive 12,
        .assign ⟨12, []⟩ (.use (.copy ⟨9, [.deref]⟩)),
        .assign ⟨10, []⟩ (.binaryOp .eq (.move ⟨11, []⟩) (.move ⟨12, []⟩))]
      terminator := .switchInt (.move ⟨10, []⟩)
        ⟨[(BitVec.ofNat 128 0, target)], 1⟩
      cleanup := false } :: blocks
    vtables := [], tbMeta := { localFacts := [] } }

/-- What `assert_ne!` does to the borrow trees. Ranges `r` and `r + 1` are `i`
and `j`. -/
abbrev assertOps (r : Nat) (rest : List Op) : List Op :=
  .forget 1 1 :: .access r 0 .write ::
  .reborrow r 0 2 (kindOf .shared) none false ::
  .forget 2 1 :: .access (r + 1) 0 .write ::
  .reborrow (r + 1) 0 3 (kindOf .shared) none false ::
  .reborrow r 2 4 (kindOf .shared) none false ::
  .reborrow (r + 1) 3 5 (kindOf .shared) none false ::
  .reborrow r 4 6 (kindOf .shared) none false ::
  .reborrow (r + 1) 5 7 (kindOf .shared) none false ::
  .access r 6 .read :: .access (r + 1) 7 .read :: rest

/-- A local with its tag. -/
abbrev Slot := LocalSlot × TbTagVal

noncomputable abbrev dead : Slot := (.dead, .none)

noncomputable abbrev unset : Slot := (.immediate none, .none)

noncomputable abbrev value (v : Val) (tag : TbTagVal := .none) : Slot :=
  (.immediate (some v), tag)

noncomputable abbrev Env.refI (e : Env) : Val := .ptr ⟨some e.idI, 0, .isize⟩

noncomputable abbrev Env.refJ (e : Env) : Val := .ptr ⟨some e.idJ, 0, .isize⟩

noncomputable abbrev Env.spanI (e : Env) : Span := ⟨e.idI, 0, 8⟩

noncomputable abbrev Env.spanJ (e : Env) : Span := ⟨e.idJ, 0, 8⟩

noncomputable abbrev Env.newTag (e : Env) (k : Nat) : TbTagVal :=
  .ptrTag (some (e.next + k))

/-- The function at statement `i` of block `b` with the locals `ls`. -/
noncomputable def during (e : Env) (hr : TbRun) (m : MemoryState)
    (roots : List (AllocId × Nat)) (tb : MiriTbState) (nt b i : Nat)
    (ls : List Slot) : StateTb :=
  { frames := [{
      frameId := 1
      frame := {
        defId := 0, blockIdx := b, stmtIdx := i, locals := ls.map (·.1) }
      localTags := ls.map (·.2) }]
    nextFrameId := 2, nextTag := nt, tbState := tb, memTags := e.memTags
    allocRootTags := roots, callerMem := e.cm, mem := m, run := hr }

/-- `assert_ne!(i, j)`, up to the message. -/
theorem assert_ne {p : Program} {b : Body} {target : BasicBlockId}
    {retTy selfTy : MirTy} {tys : List MirTy} {blocks : List BasicBlock}
    {e : Env} {hr : TbRun} {ret self : Slot} {more : List Slot}
    {spans : List Span} {root : AllocId → Nat} {tb : MiriTbState}
    {ops : List Op} {post : TerminalOut → Prop} {fault : FaultKind → Prop}
    {n : Nat} (hcan : CanonicalMem e.given) (hi : e.i < 2 ^ 64)
    (hj : e.j < 2 ^ 64)
    (hrootI : root e.idI = 0) (hrootJ : root e.idJ = 0)
    (htagsI : tbClearMemTagsRange e.idI 0 8 e.memTags = e.memTags)
    (htagsJ : tbClearMemTagsRange e.idJ 0 8 e.memTags = e.memTags)
    (hin : Nat.blt 0 spans.length = true)
    (h : Runs spans root (fun i => e.next + i) tb frames
      (assertOps spans.length ops))
    (hrunI : ∀ b, run ((spans.map fun _ => false) ++ [true])
      ((spans.map fun _ => false) ++ [b])
      ((assertOps spans.length ops).drop 1) frames rootTree rootEntries = true)
    (hrunJ : ∀ b, run (((spans.map fun _ => false) ++ [false]) ++ [true])
      (((spans.map fun _ => false) ++ [false]) ++ [b])
      ((assertOps spans.length ops).drop 4) frames rootTree rootEntries = true)
    (hk : ∀ tb, Runs ((spans ++ [e.spanI]) ++ [e.spanJ])
        (withRoot (withRoot root e.idI (e.next + 1)) e.idJ (e.next + 3))
        (Prune.skip 2 1 (Prune.skip 1 1 fun i => e.next + i)) tb frames ops →
      execOutcomeStateTb { p with
          bodies := [asserts b target retTy selfTy tys blocks] } {} post fault n
        (during e hr e.mem
          ((e.idJ, e.next + 3) :: (e.idI, e.next + 1) :: e.roots) tb
          (e.next + 9) (if e.i = e.j then 1 else target) 0
          (ret :: self :: (.indirect ⟨e.idI, 0⟩, .none) ::
            (.indirect ⟨e.idJ, 0⟩, .none) :: value .unit ::
            value (.tuple [e.refI, e.refJ]) (.seq [e.newTag 5, e.newTag 6]) ::
            dead :: dead :: value e.refI (e.newTag 7) ::
            value e.refJ (e.newTag 8) :: unset :: unset :: unset :: more))) :
    execOutcomeStateTb { p with
        bodies := [asserts b target retTy selfTy tys blocks] } {} post fault
      (n + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 4 + 1 + 1 + 1 + 1 + 3)
      (during e hr e.given e.roots tb (e.next + 1) 0 0
        (ret :: self :: value (usize e.i) :: value (usize e.j) :: dead ::
          dead :: dead :: dead :: dead :: dead :: dead :: dead :: dead ::
            more)) := by
  let body := asserts b target retTy selfTy tys blocks
  let i₀ := value (usize e.i)
  let j₀ := value (usize e.j)
  let i₁ : Slot := (.indirect ⟨e.idI, 0⟩, .none)
  let j₁ : Slot := (.indirect ⟨e.idJ, 0⟩, .none)
  let ls (i j a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ : Slot) : List Slot :=
    ret :: self :: i :: j :: value .unit :: a₅ :: a₆ :: a₇ :: a₈ :: a₉ ::
      a₁₀ :: a₁₁ :: a₁₂ :: more
  let roots₁ := (e.idI, e.next + 1) :: e.roots
  let roots₂ := (e.idJ, e.next + 3) :: roots₁
  have hcanI := (usize_slot_frame keepAll e.i hcan).canonRight
  have hI := usize_slot hcan hi
  have hI' : Stored e.mem e.idI (slotOf e.given 3 (usizeBytes e.i)) 0 ⟨8, 3⟩
      usizeTy (usize e.i) :=
    hI.keep (usize_slot_frame keepAll e.j hcanI) rfl
  have hJ := usize_slot hcanI hj
  have hvI : refValidInMem e.mem .shared usizeTy e.refI = .ok () :=
    usize_ref (off := 0) hI'
  have hvJ : refValidInMem e.mem .shared usizeTy e.refJ = .ok () :=
    usize_ref (off := 0) hJ
  -- `&i`
  let l1 := ls i₀ j₀ unset unset dead dead dead dead dead dead
  refine steps (s' := during e hr e.given e.roots tb (e.next + 1) 0 3 l1) 3 rfl
    ?_
  let ⟨tb1, h1, r1⟩ := Locals.borrow (d := 6) (src := 2) (req := .shared)
    (tmeta := { localFacts := [] }) (vtables := []) (lay := ⟨8, 3⟩)
    (tys := body.locals) (ls := l1.map (·.1)) (ts := l1.map (·.2))
    (ls' := (ls i₁ j₀ unset unset dead dead dead dead dead dead).map (·.1))
    (ts' := l1.map (·.2)) (v := usize e.i) (old := .none)
    (st := during e hr e.given e.roots tb (e.next + 1) 0 3 l1) h rfl rfl hcan
    hrootI (fun h => nomatch h) rfl rfl rfl rfl (by decide) (by decide)
    (usize_encodes hi) (usizeBytes_length _) rfl rfl htagsI rfl
    (usize_ref (off := 0) hI) rfl rfl rfl
    (by show ((Nat.blt 0 spans.length && true) && true) = true; rw [hin]; rfl)
    hrunI
  let l2 := ls i₁ j₀ unset (value e.refI (e.newTag 2)) dead dead dead dead dead
    dead
  refine step (s' := during e hr e.memI roots₁ tb1 (e.next + 3) 0 4 l2)
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl h1 rfl rfl rfl rfl rfl) rfl) ?_
  -- `&j`
  let l3 := ls i₁ j₀ unset (value e.refI (e.newTag 2)) unset dead dead dead dead
    dead
  refine steps (s' := during e hr e.memI roots₁ tb1 (e.next + 3) 0 5 l3) 1 rfl
    ?_
  have hlen : (spans ++ [e.spanI]).length = spans.length + 1 :=
    length_snoc _ _
  have hne : e.idJ ≠ e.idI := Nat.succ_ne_self _
  have r1 : Runs (spans ++ [e.spanI]) (withRoot root e.idI (e.next + 1))
      (Prune.skip 1 1 fun i => e.next + i) tb1 frames
      ((assertOps spans.length ops).drop 3) := r1
  dsimp only [assertOps, List.drop] at r1
  rw [← hlen] at r1
  let ⟨tb2, h2, r2⟩ := Locals.borrow (d := 7) (src := 3) (req := .shared)
    (tmeta := { localFacts := [] }) (vtables := []) (lay := ⟨8, 3⟩)
    (tys := body.locals) (ls := l3.map (·.1)) (ts := l3.map (·.2))
    (ls' := (ls i₁ j₁ unset (value e.refI (e.newTag 2)) unset dead dead dead
      dead dead).map (·.1))
    (ts' := l3.map (·.2)) (v := usize e.j) (old := .none)
    (st := during e hr e.memI roots₁ tb1 (e.next + 3) 0 5 l3) r1 rfl rfl hcanI
    ((withRoot_other hne).trans hrootJ) (fun h => nomatch h) rfl rfl rfl rfl
    (by decide) (by decide) (usize_encodes hj) (usizeBytes_length _) rfl rfl
    htagsJ rfl (usize_ref (off := 0) hJ) rfl rfl rfl
    (by
      show ((Nat.blt 0 (spans ++ [e.spanI]).length && true) && true) = true
      rw [hlen]
      rfl)
    fun b => by rw [map_snoc, hlen]; exact hrunJ b
  let l4 := ls i₁ j₁ unset (value e.refI (e.newTag 2))
    (value e.refJ (e.newTag 4)) dead dead dead dead dead
  refine step (s' := during e hr e.mem roots₂ tb2 (e.next + 5) 0 6 l4)
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl h2 rfl rfl rfl rfl rfl) rfl) ?_
  rw [hlen] at r2
  -- Facts about the two ranges
  let all := (spans ++ [e.spanI]) ++ [e.spanJ]
  have hspanI : spanAt all spans.length = e.spanI :=
    (spanAt_snoc _ _ _ (last_in_range _ _)).trans (spanAt_last _ _)
  have hspanJ : spanAt all (spans.length + 1) = e.spanJ := by
    rw [← hlen]
    exact spanAt_last _ _
  have hlength : all.length = spans.length + 2 := by
    rw [length_snoc, length_snoc]
  have hinI : Nat.blt spans.length all.length = true := by
    rw [hlength]
    exact (nat_blt_iff _ _).mpr (by omega)
  have hinJ : Nat.blt (spans.length + 1) all.length = true := by
    rw [hlength]
    exact (nat_blt_iff _ _).mpr (by omega)
  have hliveI : Live e.mem .shared (spanAt all spans.length) := by
    rw [hspanI]
    exact ⟨_, hI'.find, rfl, fun h => nomatch h⟩
  have hliveJ : Live e.mem .shared (spanAt all (spans.length + 1)) := by
    rw [hspanJ]
    exact ⟨_, hJ.find, rfl, fun h => nomatch h⟩
  have hpointI : Points usizeTy e.refI (spanAt all spans.length) := by
    rw [hspanI]
    exact ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  have hpointJ : Points usizeTy e.refJ (spanAt all (spans.length + 1)) := by
    rw [hspanJ]
    exact ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  -- The pair of the references
  let ⟨tb3, h3, r3⟩ := reborrow (st := during e hr e.mem roots₂ tb2
      (e.next + 5) 0 6 l4) (vtables := []) (sff := []) r2 hinI rfl hpointI
    hliveI rfl
  let ⟨tb4, h4, r4⟩ := reborrow (st := during e hr e.mem roots₂ tb3
      (e.next + 6) 0 6 l4) (vtables := []) (sff := []) r3 hinJ rfl hpointJ
    hliveJ rfl
  let pair := value (.tuple [e.refI, e.refJ]) (.seq [e.newTag 5, e.newTag 6])
  let l5 := ls i₁ j₁ pair unset unset dead dead dead dead dead
  refine step (s' := during e hr e.mem roots₂ tb4 (e.next + 7) 0 7 l5)
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (pair_of_refs
      (st' := during e hr e.mem roots₂ tb2 (e.next + 5) 0 6 l4)
      (v1 := e.refI) (v2 := e.refJ) rfl rfl hvI hvJ rfl rfl
      (reborrow_pair h3 h4)) rfl rfl rfl rfl rfl) rfl) ?_
  -- The copies of the references
  let l6 := ls i₁ j₁ pair dead dead unset dead dead dead dead
  refine steps (s' := during e hr e.mem roots₂ tb4 (e.next + 7) 0 11 l6) 4
    rfl ?_
  let ⟨tb5, h5, r5⟩ := reborrow (st := during e hr e.mem roots₂ tb4
      (e.next + 7) 0 11 l6) (vtables := []) (sff := []) r4 hinI rfl hpointI
    hliveI rfl
  let l7 := ls i₁ j₁ pair dead dead (value e.refI (e.newTag 7)) dead dead dead
    dead
  refine step (s' := during e hr e.mem roots₂ tb5 (e.next + 8) 0 12 l7)
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (Locals.use_retag rfl hvI rfl rfl
      rfl h5) rfl rfl rfl rfl rfl) rfl) ?_
  let l8 := ls i₁ j₁ pair dead dead (value e.refI (e.newTag 7)) unset dead dead
    dead
  refine steps (s' := during e hr e.mem roots₂ tb5 (e.next + 8) 0 13 l8) 1
    rfl ?_
  let ⟨tb6, h6, r6⟩ := reborrow (st := during e hr e.mem roots₂ tb5
      (e.next + 8) 0 13 l8) (vtables := []) (sff := []) r5 hinJ rfl hpointJ
    hliveJ rfl
  let l9 := ls i₁ j₁ pair dead dead (value e.refI (e.newTag 7))
    (value e.refJ (e.newTag 8)) dead dead dead
  refine step (s' := during e hr e.mem roots₂ tb6 (e.next + 9) 0 14 l9)
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (Locals.use_retag rfl hvJ rfl rfl
      rfl h6) rfl rfl rfl rfl rfl) rfl) ?_
  -- The comparison
  let l10 := ls i₁ j₁ pair dead dead (value e.refI (e.newTag 7))
    (value e.refJ (e.newTag 8)) unset unset dead
  refine steps (s' := during e hr e.mem roots₂ tb6 (e.next + 9) 0 16 l10) 2
    rfl ?_
  let ⟨tb7, h7, r7⟩ := Locals.load_ref (src := 8) (ty := usizeTy)
    (tys := body.locals) (ls := l10.map (·.1)) (ts := l10.map (·.2))
    (st := during e hr e.mem roots₂ tb6 (e.next + 9) 0 16 l10) (lay := ⟨8, 3⟩)
    (aid := e.idI) (off := 0) (tag' := .none) r6 hinI hspanI rfl rfl rfl rfl rfl
    hI' rfl rfl
  let l11 := ls i₁ j₁ pair dead dead (value e.refI (e.newTag 7))
    (value e.refJ (e.newTag 8)) unset i₀ dead
  refine step (s' := during e hr e.mem roots₂ tb7 (e.next + 9) 0 17 l11)
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use h7 rfl) rfl (usize_valid hi)
      rfl rfl rfl) rfl) ?_
  let l12 := ls i₁ j₁ pair dead dead (value e.refI (e.newTag 7))
    (value e.refJ (e.newTag 8)) unset i₀ unset
  refine steps (s' := during e hr e.mem roots₂ tb7 (e.next + 9) 0 18 l12) 1
    rfl ?_
  let ⟨tb8, h8, r8⟩ := Locals.load_ref (src := 9) (ty := usizeTy)
    (tys := body.locals) (ls := l12.map (·.1)) (ts := l12.map (·.2))
    (st := during e hr e.mem roots₂ tb7 (e.next + 9) 0 18 l12) (lay := ⟨8, 3⟩)
    (aid := e.idJ) (off := 0) (tag' := .none) r7 hinJ hspanJ rfl rfl rfl rfl rfl
    hJ rfl rfl
  let l13 := ls i₁ j₁ pair dead dead (value e.refI (e.newTag 7))
    (value e.refJ (e.newTag 8)) unset i₀ j₀
  refine step (s' := during e hr e.mem roots₂ tb8 (e.next + 9) 0 19 l13)
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (use h8 rfl) rfl (usize_valid hj)
      rfl rfl rfl) rfl) ?_
  let l14 := ls i₁ j₁ pair dead dead (value e.refI (e.newTag 7))
    (value e.refJ (e.newTag 8)) (value (.bool (decide (e.i = e.j)))) unset unset
  refine step (s' := during e hr e.mem roots₂ tb8 (e.next + 9) 0 20 l14)
    (Eq.trans (assign ⟨rfl, rfl, rfl⟩ rfl rfl (binary (fun h => nomatch h) rfl
      rfl (usize_eq hi hj)) rfl rfl rfl rfl rfl) rfl) ?_
  refine step ?_ (hk tb8 r8)
  cases Nat.decEq e.i e.j with
  | isTrue h =>
    dsimp only [l14]
    rw [decide_eq_true h, ite_eq_left h]
    rfl
  | isFalse h =>
    dsimp only [l14]
    rw [decide_eq_false h, ite_eq_right h]
    rfl

end Assertion

/-! ## The slices -/

/-- In the memory `m`, a reborrow of a slice changes the borrow trees and the
next tag from `x` to `y`. If `prot` is a frame, it is that of an argument of its
function. -/
def Reborrows (e : Env) (req : Mutability) (v : Val) (tag tag' : TbTagVal)
    (x y : MiriTbState × Nat) (prot : Option Nat := none)
    (m : MemoryState := e.mem) : Prop :=
  ∀ st : StateTb, st.mem = m → st.tbState = x.1 → st.nextTag = x.2 →
    tbReborrowVal st prot (modeOf prot) prot.isSome (.ref req (.slice byte)) v
      tag { isFreeze := true } none [] =
        .ok ({ st with tbState := y.1, nextTag := y.2 }, tag')

/-- A reference to the `n` bytes at `p.add(k)` with the tag `tag` permits the
access `kind`. -/
def Uses (e : Env) (tb : MiriTbState) (k : Nat) (tag : TbTagVal)
    (kind : MiriAccessKind) : Prop :=
  ∀ b, e.block = some b → ∃ t tb', tbExtractPtrTag? tag = some t ∧
    miriPerformRangedAccess tb b t (e.start.toNat + k) e.n kind
      .visitChildrenOfAccessed = .ok tb'

/-- The `n` bytes at `p.add(k)` are valid in the memory `m`. -/
structure Part (e : Env) (m : MemoryState) (req : Mutability) (k : Nat) :
    Prop where
  ptr : ptrAddInMem m 1 e.buf k = .ok (e.ptr k)
  valid : refValidInMem m req (.slice byte) (e.slice k) = .ok ()

/-- The ranges fit, and are different. -/
def Fits (e : Env) : Prop :=
  e.i ≠ e.j ∧ e.i * e.n + e.n ≤ e.len.toNat ∧ e.j * e.n + e.n ≤ e.len.toNat

/-- The tags of `e` are those that a run starts with, if `self` points to a
`slab`. -/
structure Starting (e : Env) (slab : MirTy) : Prop where
  roots : e.roots = e.first.allocRootTags
  memTags : e.memTags = tbSeedEntryMemTags e.first.allocRootTags e.given
    [.ref .mut slab, usizeTy, usizeTy] e.query.args []
  next : e.next = e.first.nextTag

/-- The slices are valid references in the memory `m`, and disjoint. -/
structure Sound (e : Env) (m : MemoryState) : Prop where
  valid : entryRefsValidTb {} m 0 [pairTy] [e.pair] [] = true
  disjoint : spansPairwiseDisjoint
    (tbEntryValueSpans {} m 0 [pairTy] [e.pair] []) = true

/-- What the caller must get: such references into its own memory, which agree
with its other places, and a vector that it can still use. -/
structure Returnable (e : Env) (slab : MirTy) : Prop where
  rodata : hasEscapingRodataPtr e.cm e.last pairTy e.pair = false
  stay : refsStayInCallerMem e.cm pairTy e.pair = true
  now : Sound e e.last
  after : Sound e e.given
  args : entryRefsValidTb {} (entryMemoryForArgsV2 e.cm
    [.ref .mut slab, usizeTy, usizeTy] e.query.args) 1
      [.ref .mut slab, usizeTy, usizeTy] e.query.args [] = true
  places : ∀ (s : StateTb) t1 t2 isUnsafe, s.memTags = e.memTags →
    s.allocRootTags = e.newRoots → s.callerMem = e.cm →
    s.run = e.started slab isUnsafe →
    Uses e s.tbState (e.i * e.n) t1 .write →
    Uses e s.tbState (e.j * e.n) t2 .read →
      tbPlacesKept [] s (some (pairTy, e.pair, .seq [t1, t2])) e.cm = true
  handles : ∀ (s : StateTb) tag isUnsafe, s.memTags = e.memTags →
    s.allocRootTags = e.newRoots → s.callerMem = e.cm →
    s.run = e.started slab isUnsafe →
      tbHandlesUsable [] s (some (pairTy, e.pair, tag)) e.cm = true

/-- The slices own no memory. -/
theorem owns_nothing (e : Env) (m : MemoryState) :
    ownedTreeOkWithVTablesV2 [] m [pairTy] [e.pair] = true := by
  cases e with
  | mk cm roots memTags aid off block start cap len n i j next =>
    cases block <;> rfl

theorem int_fields {fs : List MirTy} (h : fs.all (· matches .int _ _) = true) :
    ∀ t, t ∈ fs → ∃ w s, t = .int w s := by
  induction fs with
  | nil => exact fun _ ht => nomatch ht
  | cons f fs ih =>
    intro t ht
    have hf := bool_and_left h
    cases ht with
    | tail _ ht => exact ih (bool_and_right h) t ht
    | head =>
      cases f with
      | int w s => exact ⟨w, s, rfl⟩
      | _ => cases hf

theorem no_refs {fs : List MirTy} (h : fs.all (· matches .int _ _) = true) :
    tyListHasRefV2 fs = false := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hf := bool_and_left h
    cases f with
    | int => exact ih (bool_and_right h)
    | _ => cases hf

theorem no_objects {fs : List MirTy}
    (h : fs.all (· matches .int _ _) = true) : tyListHasDynV2 fs = false := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hf := bool_and_left h
    cases f with
    | int => exact ih (bool_and_right h)
    | _ => cases hf

section Slices

variable {e : Env} {m : MemoryState} {a : Allocation} {l : StructLayout}
  {offs : List Nat} {fs : List MirTy} {others : List Val} {lay : LayoutData}

/-- The vector is a valid slice of its length. -/
theorem HasVec.whole (hv : HasVec e m a) :
    sliceFromRawPartsCheck m true 1 0 e.buf e.len =
      .ok (.slicePtr e.buf e.len) :=
  (slice_of_buffer hv.vec.buffer).2

theorem HasVec.length (hv : HasVec e m a) :
    e.start.toNat + e.len.toNat < 2 ^ 64 := by
  let ⟨_, hlen, hnone, hsome⟩ := sliceFromRawPartsCheck_u8_inv hv.whole
  have hstart : e.start.toNat < 2 ^ 64 := e.start.toBitVec.isLt
  cases hb : e.block with
  | none =>
    have h0 : e.len.toNat = 0 := (hnone hb).2
    omega
  | some b =>
    let ⟨c, hf, _, hle, _⟩ := hsome b hb
    have hc : c.bytes.length < 2 ^ 64 := Nat.lt_trans
      (allocIdsValid_bounds_of_mem [] _ _ hv.frame.canonRight.validAllocs
        (findAllocation_mem hf)).1 (by decide)
    have hle : e.start.toNat + e.len.toNat ≤ c.bytes.length := hle
    omega

theorem HasVec.part (hv : HasVec e m a) {k : Nat} (req : Mutability)
    (h : k + e.n ≤ e.len.toNat) : Part e m req k := by
  have hlen := hv.length
  have hlt : e.start.toNat + k < 2 ^ 64 := by omega
  exact ⟨ptrAddInMem_u8_of_sliceCheck k hv.whole (by omega),
    refValidInMem_of_sliceCheck (sliceFromRawPartsCheck_u8_to_subslice k e.n
      (fun _ => rfl) hv.whole h hlt)⟩

/-- `assert_ne!(i, j)` only creates allocations. -/
theorem later_frame (h : validCallerMemory e.cm = true) :
    MemFrameExt keepAll e.given e.mem :=
  let h := usize_slot_frame keepAll e.i (canonicalMem_entryMemoryWithCaller h)
  h.trans (usize_slot_frame keepAll e.j h.canonRight)

/-- A run that keeps the caller's allocations keeps the vector. -/
theorem HasVec.keep (hv : HasVec e e.given a)
    (h : MemFrameExt keepAll e.given m) : HasVec e m a :=
  let ⟨_, _, _, hsome⟩ := sliceFromRawPartsCheck_u8_inv hv.whole
  { hv with
    frame := h
    vec := hv.vec.keep h rfl fun b hb =>
      let ⟨c, hc, _⟩ := hsome b hb
      ⟨rfl, c, hc⟩ }

theorem HasVec.later (hv : HasVec e e.given a) : HasVec e e.mem a :=
  hv.keep (later_frame hv.memory)

/-- An allocation of the caller is not that of `i` or `j`. -/
theorem given_id {b : AllocId} {c : Allocation}
    (hc : findAllocation b e.given.allocations = some c) :
    b ≠ e.idI ∧ b ≠ e.idJ := by
  have h : b < e.idI := entryMemoryWithCaller_nextAllocId_ge_succ hc
  exact ⟨Nat.ne_of_lt h, Nat.ne_of_lt (Nat.lt_succ_of_lt h)⟩

theorem given_root {b : AllocId} {c : Allocation}
    (hc : findAllocation b e.given.allocations = some c) :
    e.root b = rootOf e.first b :=
  let ⟨h1, h2⟩ := given_id hc
  (withRoot_other h2).trans (withRoot_other h1)

theorem given_lookup {b : AllocId} {c : Allocation}
    (hs : e.roots = e.first.allocRootTags)
    (hc : findAllocation b e.given.allocations = some c) :
    tbLookupRootTag b e.newRoots = some (e.root b) := by
  let ⟨h1, h2⟩ := given_id hc
  have hne : ∀ {x : AllocId}, b ≠ x → Nat.beq x b = false := fun hx =>
    bool_eq_false_of_ne_true fun h => hx (nat_eq_of_beq h).symm
  unfold tbLookupRootTag tbLookupRootTag
  rw [hne h1, hne h2, given_root hc, hs]
  exact root_tag hc

/-! ### The numbers in memory -/

/-- Allocation `id` has the number `x` after `assert_ne!(i, j)`. -/
structure Number (e : Env) (id : AllocId) (x : Nat) : Prop where
  lt : x < 2 ^ 64
  root : tbLookupRootTag id e.newRoots = some (e.root id)
  stored : Stored e.mem id
    { allocId := id, alignLog2 := 3, mutability := .mut, bytes := usizeBytes x
      live := true } 0 ⟨8, 3⟩ usizeTy (usize x)

theorem HasVec.number_i (hv : HasVec e m a) : Number e e.idI e.i := by
  have hcan := canonicalMem_entryMemoryWithCaller hv.memory
  have hframe := usize_slot_frame keepAll e.i hcan
  have hne : e.idI ≠ e.idJ := Ne.symm (Nat.succ_ne_self _)
  refine ⟨hv.i, ?_, (usize_slot hcan hv.i).keep
    (usize_slot_frame keepAll e.j hframe.canonRight) rfl⟩
  have hroot : e.root e.idI = e.next + 1 :=
    (withRoot_other hne).trans withRoot_self
  have hb : Nat.beq e.idJ e.idI = false :=
    bool_eq_false_of_ne_true fun h => hne (nat_eq_of_beq h).symm
  rw [hroot]
  unfold tbLookupRootTag tbLookupRootTag
  rw [hb, Anneal.InitLemmas.nat_beq_refl]
  rfl

theorem HasVec.number_j (hv : HasVec e m a) : Number e e.idJ e.j := by
  have hcan := canonicalMem_entryMemoryWithCaller hv.memory
  have hframe := usize_slot_frame keepAll e.i hcan
  refine ⟨hv.j, ?_, usize_slot hframe.canonRight hv.j⟩
  rw [show e.root e.idJ = e.next + 3 from withRoot_self]
  unfold tbLookupRootTag
  rw [Anneal.InitLemmas.nat_beq_refl]
  rfl

theorem find_last (hv : HasVec e m a) :
    findAllocation e.idJ (Locals.ended e.mem e.slotI).allocations =
      some e.slotJ :=
  (findAllocation_replaceAllocation_ne (a' := { e.slotI with live := false })
    (Nat.succ_ne_self _) _).trans hv.number_j.stored.find

/-- The return only ends the allocations of `i` and `j`. -/
theorem HasVec.last (hv : HasVec e e.given a) : HasVec e e.last a := by
  have hmem := later_frame hv.memory
  have hnew : ∀ id, e.idI ≤ id → keepBelow e.idI id = false := fun id h =>
    bool_eq_false_of_ne_true fun hlt =>
      Nat.not_lt_of_le h ((nat_blt_iff _ _).mp hlt)
  have h1 := replace_unkept_memFrameExt (keep := keepBelow e.idI)
    (a := e.slotI) (a' := { e.slotI with live := false }) hmem.canonRight
    hv.number_i.stored.find rfl (show 8 < isizeMaxBytes by decide)
    (show 3 ≤ 29 by decide) (hnew _ (Nat.le_refl _))
  have h2 := replace_unkept_memFrameExt (keep := keepBelow e.idI)
    (a := e.slotJ) (a' := { e.slotJ with live := false }) h1.canonRight
    (find_last hv) rfl (show 8 < isizeMaxBytes by decide)
    (show 3 ≤ 29 by decide) (hnew _ (Nat.le_succ _))
  have h := h1.trans h2
  exact hv.keep ⟨hmem.canonLeft, h.canonRight,
    Nat.le_trans hmem.nextLe h.nextLe, fun id c _ hc => h.frameEq id c
      ((nat_blt_iff _ _).mpr (entryMemoryWithCaller_nextAllocId_ge_succ hc))
        (hmem.frameEq id c rfl hc)⟩

/-- A copy of the number in allocation `id` changes the borrow trees from `tb`
to `tb'`. -/
def Reads (e : Env) (id : AllocId) (tb tb' : MiriTbState) : Prop :=
  miriPerformRangedAccess tb id (e.root id) 0 8 .read .visitChildrenOfAccessed =
    .ok tb'

theorem reads {id : AllocId} {spans : List Span} {tb : MiriTbState}
    {F : List MiriFrameProtectors} {ops : List Op} {r : Nat}
    (h : Runs spans e.root e.names tb F (.access r 0 .read :: ops))
    (hr : Nat.blt r spans.length = true) (hspan : spanAt spans r = ⟨id, 0, 8⟩) :
    ∃ tb', Reads e id tb tb' ∧ Runs spans e.root e.names tb' F ops := by
  let ⟨tb', h1, hr⟩ := h.access hr
  rw [hspan] at h1
  exact ⟨tb', h1, hr⟩

/-- `k` steps, and then the assignment of this number to a local. -/
theorem set_number {prog : Program} {body : Body} {post : TerminalOut → Prop}
    {fault : FaultKind → Prop} {n k d src x : Nat} {id : AllocId}
    {tb tb' : MiriTbState} {s s1 s2 : StateTb} {bb : BasicBlock} {f : FrameTb}
    {old : Option Val} {ls : List LocalSlot} {ts : List TbTagVal}
    (hx : Number e id x) (hread : Reads e id tb tb')
    (h1 : runNStepsTb prog {} k s = some s1)
    (hs1 : s1.tbState = tb ∧ s1.mem = e.mem ∧ s1.allocRootTags = e.newRoots)
    (hc : Cursor prog s1 f [] body bb)
    (hstmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨d, []⟩ (.use (.copy ⟨src, []⟩))))
    (hty : placeStaticTyV2 body.locals ⟨d, []⟩ = some usizeTy)
    (hsrc : Trusted.MirSemantics.getElem? body.locals src = some usizeTy)
    (hin : Trusted.MirSemantics.getElem? f.frame.locals src =
      some (.indirect ⟨id, 0⟩))
    (hslot : Trusted.MirSemantics.getElem? f.frame.locals d =
      some (.immediate old))
    (hls : Trusted.MirSemantics.setElem? f.frame.locals d
      (.immediate (some (usize x))) = some ls)
    (hts : Trusted.MirSemantics.setElem? f.localTags d .none = some ts)
    (hcopy : checkAssignCopyHazardV2 body.locals f.frame.locals s1.mem
      (.local d) usizeTy (.use (.copy ⟨src, []⟩)) = .ok ())
    (hs2 : { s1 with tbState := tb', frames := [{ f with
        frame := { f.frame with stmtIdx := f.frame.stmtIdx + 1, locals := ls }
        localTags := ts }] } = s2)
    (h : execOutcomeStateTb prog {} post fault n s2) :
    execOutcomeStateTb prog {} post fault (n + 1 + k) s := by
  let ⟨htb, hmem, hroots⟩ := hs1
  have hload : evalOperandToSlotTb body.locals f.frame.locals f.localTags s1
      (.copy ⟨src, []⟩) = .ok (usizeTy, some (usize x), .none, f.frame.locals,
        f.localTags, { s1 with tbState := tb' }) := by
    have hstored := hx.stored
    rw [← hmem] at hstored
    exact Locals.load (by rw [htb]; exact hread) (by rw [hroots]; exact hx.root)
      hsrc hin rfl hstored rfl rfl
  exact steps k h1 (step (Eq.trans (assign hc hstmt hty (use hload rfl) hslot
    (usize_valid hx.lt) hls hts hcopy) (congrArg _ hs2)) h)

/-- The caller gets its memory back, without the allocations of `i` and `j`,
which are locals. -/
theorem HasVec.returned (hv : HasVec e e.last a) {locals : List LocalSlot}
    (hi : e.idI ∈ frameLocalAllocIds locals)
    (hj : e.idJ ∈ frameLocalAllocIds locals) :
    extractReturnMemoryV2 e.cm e.last locals = e.cm := by
  refine (extractReturnMemoryV2_of_sub_or_frame locals fun c hc => ?_).trans
    (Panic.memory_same hv.memory hv.frame)
  cases mem_replaceAllocation_or hc with
  | inl h => subst h; exact .inr hj
  | inr hc =>
    cases mem_replaceAllocation_or hc with
    | inl h => subst h; exact .inr hi
    | inr hc =>
      have hc : c ∈ (e.cm.allocations ++ [e.slotI]) ++ [e.slotJ] := hc
      cases List.mem_append.mp hc with
      | inr h => cases List.mem_singleton.mp h; exact .inr hj
      | inl h =>
        cases List.mem_append.mp h with
        | inr h => cases List.mem_singleton.mp h; exact .inr hi
        | inl h => exact .inl (mem_allocIdsOf h)

/-- The return changes the borrow trees from `tb` to `tb'`. It releases `self`,
and ends `i` and `j`, which are the locals 2 and 3. -/
def Exits (e : Env) (tb tb' : MiriTbState) : Prop :=
  ∀ (st : StateTb) (s0 s1 : LocalSlot) (rest : List LocalSlot),
    st.mem = e.mem → st.tbState = tb → st.allocRootTags = e.newRoots →
    st.memTags = e.memTags → (∀ st, deallocateLocalTb st s0 = .ok st) →
    (∀ st, deallocateLocalTb st s1 = .ok st) →
    (∀ st, tbRetireSlots st rest = .ok st) →
      tbExitFrameAndClean st 1 (s0 :: s1 :: .indirect ⟨e.idI, 0⟩ ::
          .indirect ⟨e.idJ, 0⟩ :: rest) =
        .ok { st with tbState := tb', mem := e.last }

/-- No pointer is stored in the allocations of `i` and `j`. -/
structure Unused (e : Env) : Prop where
  i : tbClearAllocTags e.idI e.memTags = e.memTags
  j : tbClearAllocTags e.idJ e.memTags = e.memTags

/-- The next operations of the script are the ends of `i` and `j`. -/
theorem exits (hv : HasVec e e.mem a) (hunused : Unused e) {spans : List Span}
    {tb tb1 : MiriTbState} {ops : List Op} {r : Nat}
    (hexit : miriExitCallFrame e.mem tb 1 = .ok tb1)
    (h : Runs spans e.root e.names tb1 []
      (.access r 0 .write :: .access (r + 1) 0 .write :: ops))
    (hr : Nat.blt r spans.length = true)
    (hr' : Nat.blt (r + 1) spans.length = true)
    (hI : spanAt spans r = e.spanI) (hJ : spanAt spans (r + 1) = e.spanJ) :
    ∃ tb', Exits e tb tb' ∧ Runs spans e.root e.names tb' [] ops := by
  have hzero : e.idI ≠ 0 := Nat.ne_of_gt
    (canonicalMem_entryMemoryWithCaller hv.memory).nextAllocPos
  let ⟨tb2, h2, r2⟩ := Locals.free h hr hI hv.number_i.stored.find rfl rfl rfl
    hzero fun _ h => nomatch h
  let ⟨tb3, h3, r3⟩ := Locals.free r2 hr' hJ (find_last hv) rfl rfl rfl
    (Nat.succ_ne_zero _) fun _ h => nomatch h
  refine ⟨tb3, fun st s0 s1 rest hmem htb hroots htags h0 h1 hrest => ?_, r3⟩
  refine exit_frame (by rw [hmem, htb]; exact hexit) (Locals.retire (h0 _)
    (Locals.retire (h1 _) (Locals.retire (h2 _ rfl hmem ?_ ?_)
      (Locals.retire (h3 _ rfl rfl ?_ ?_) (hrest _)))))
  · exact (congrArg _ hroots).trans hv.number_i.root
  · exact (congrArg _ htags).trans (hunused.i.trans htags.symm)
  · exact (congrArg _ hroots).trans hv.number_j.root
  · exact (congrArg _ htags).trans (hunused.j.trans htags.symm)

/-- Nothing that a run with the record `run` and the borrow trees `tb` has done
is undefined behavior for a safe caller, also if there are more trees. -/
def Kept (e : Env) (run : TbRun) (tb : MiriTbState) : Prop :=
  ∀ s : StateTb, s.run = run → s.callerMem = e.cm →
    (∀ id t, miriFindAllocTree? id tb.allocTrees = some t →
      miriFindAllocTree? id s.tbState.allocTrees = some t) →
    tbUsesKept [] s = true

/-- That holds if the run used `self` only for the struct that it points to. The
next operation of the script checks this. -/
theorem HasVec.kept (hv : HasVec e m a)
    (hslab : Stored m e.aid a e.off.toNat lay
      (.struct_ l (.vec byte :: fs))
      (.tuple (.vec e.buf e.cap e.len :: others)))
    (hoffs : l.fieldOffsets = 0 :: offs)
    (hfs : fs.all (· matches .int _ _) = true) {isUnsafe : Bool}
    {spans : List Span} {tags : Nat → Nat} {tb : MiriTbState}
    {F : List MiriFrameProtectors} {ops : List Op}
    (h : Runs spans e.root tags tb F (.onlyOwn 0 1 :: ops))
    (hin : Nat.blt 0 spans.length = true)
    (hspan : spanAt spans 0 = ⟨e.aid, e.off.toNat, lay.size⟩)
    (htag : tags 0 = e.next) :
    Kept e (e.started (.struct_ l (.vec byte :: fs)) isUnsafe) tb ∧
      Runs spans e.root tags tb F ops := by
  let ⟨t, ht⟩ := h.has_tree hin
  let ⟨hself, h⟩ := h.onlyOwn hin (s := { e.first with tbState := tb }) rfl
  rw [hspan] at ht hself
  refine ⟨fun s hrun hcm htrees => ?_, h⟩
  refine uses_kept (Handles.vec_pointers_kept (tys := [usizeTy, usizeTy])
    (vs := [usize e.i, usize e.j]) (self := e.next) (by rw [hrun])
    (by rw [hrun])
    (by rw [hcm]; exact { hslab with find := hv.given }) hoffs rfl (no_refs hfs)
    rfl (by rw [hrun]) hv.room (by rw [hrun]; rfl) fun size hsize => ?_)
    (by rw [hrun])
    (Handles.vec_shared_kept (tys := [usizeTy, usizeTy])
      (vs := [usize e.i, usize e.j]) (by rw [hrun]) (by rw [hrun])
      (by rw [hcm]; exact { hslab with find := hv.given }) hoffs rfl
      (no_refs hfs) rfl)
    (by
      rw [hrun]
      show (tyListHasDynV2 fs || false) = false
      rw [no_objects hfs]
      rfl)
  rw [hrun] at hsize
  have hsize : (layoutOfTyV2 (.struct_ l (.vec byte :: fs))).map (·.size) =
      some size := hsize
  rw [hslab.layout] at hsize
  cases hsize
  rw [← htag]
  exact (only_used_congr ((htrees _ _ ht).trans ht.symm)).trans hself

/-- A byte of one of the `fields` of `self` is one of its `size` bytes. -/
theorem inside_self {off size x : Nat} : ∀ {fields : List (Nat × Nat)},
    fields.all (fun f => Nat.ble (f.1 + f.2) size) = true →
      (inside off size x ||
        !fields.any (fun f => inside (off + f.1) f.2 x)) = true
  | [], _ => (bool_or_eq_true_iff _ _).mpr (.inr rfl)
  | f :: fields, h => by
    have hf := Nat.le_of_ble_eq_true (bool_and_left h)
    have hrest := inside_self (off := off) (x := x) (fields := fields)
      (bool_and_right h)
    change (inside off size x || !(inside (off + f.1) f.2 x ||
      fields.any (fun f => inside (off + f.1) f.2 x))) = true
    cases hx : inside (off + f.1) f.2 x with
    | false => exact hrest
    | true =>
      let ⟨h1, h2⟩ := inside_iff.mp hx
      exact (bool_or_eq_true_iff _ _).mpr
        (.inl (inside_iff.mpr ⟨by omega, by omega⟩))

/-- The next allocation after `assert_ne!(i, j)` is a new one. -/
theorem next_id (e : Env) :
    e.root e.mem.nextAllocId = 0 ∧ e.mem.nextAllocId ≠ 0 := by
  have hI : e.mem.nextAllocId ≠ e.idI :=
    Nat.ne_of_gt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
  have hJ : e.mem.nextAllocId ≠ e.idJ := Nat.succ_ne_self _
  let ⟨h, h0⟩ := Panic.new_id (cm := e.cm) (id := e.mem.nextAllocId)
    (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
  exact ⟨((withRoot_other hJ).trans (withRoot_other hI)).trans h, h0⟩

/-- A slice is in the allocation of the buffer. -/
theorem HasVec.in_buffer (hv : HasVec e e.given a) {k : Nat}
    (h : k + e.n ≤ e.len.toNat) :
    match e.block with
    | some b => ∃ a, findAllocation b e.cm.allocations = some a ∧
        e.start.toNat + k + e.n ≤ a.bytes.length
    | none => e.n = 0 := by
  let ⟨_, _, hnone, hsome⟩ := sliceFromRawPartsCheck_u8_inv hv.whole
  cases hb : e.block with
  | none =>
    have h0 : e.len.toNat = 0 := (hnone hb).2
    show e.n = 0
    omega
  | some b =>
    let ⟨c, hc, _, hcb, _⟩ := hsome b hb
    have hcb : e.start.toNat + e.len.toNat ≤ c.bytes.length := hcb
    exact ⟨c, hc, by omega⟩

/-- Different ranges of the same length are disjoint. -/
theorem Fits.apart (h : Fits e) :
    e.i * e.n + e.n ≤ e.j * e.n ∨ e.j * e.n + e.n ≤ e.i * e.n := by
  rw [← Nat.succ_mul, ← Nat.succ_mul]
  cases Nat.lt_or_ge e.i e.j with
  | inl hlt => exact .inl (Nat.mul_le_mul_right _ hlt)
  | inr hge =>
    exact .inr (Nat.mul_le_mul_right _ (Nat.lt_of_le_of_ne hge (Ne.symm h.1)))

/-- No byte is in both slices. -/
theorem Fits.apart_bytes (h : Fits e) {b : AllocId} (aid : AllocId) (x : Nat) :
    ((Nat.beq (e.part₁ b).aid aid &&
        inside (e.part₁ b).off (e.part₁ b).size x) &&
      (Nat.beq (e.part₂ b).aid aid &&
        inside (e.part₂ b).off (e.part₂ b).size x)) = false := by
  refine bool_eq_false_of_ne_true fun hboth => ?_
  let ⟨h1, h2⟩ := inside_iff.mp (bool_and_right (bool_and_left hboth))
  let ⟨h3, h4⟩ := inside_iff.mp (bool_and_right (bool_and_right hboth))
  have hapart := h.apart
  dsimp only at h1 h2 h3 h4
  omega

/-- At entry, the only pointer that the arguments have in memory is the one to
the buffer. -/
theorem seeds (hs : Starting e (.struct_ l (.vec byte :: fs)))
    (hslab : Stored e.given e.aid a e.off.toNat lay
      (.struct_ l (.vec byte :: fs))
      (.tuple (.vec e.buf e.cap e.len :: others)))
    (hoffs : l.fieldOffsets = 0 :: offs)
    (hfs : fs.all (· matches .int _ _) = true) :
    e.memTags = match e.block with
      | none => []
      | some b =>
        match tbLookupRootTag b e.first.allocRootTags with
        | none => []
        | some r => [⟨e.aid, e.off.toNat + vecPtrOffsetV2, r⟩] :=
  hs.memTags.trans (vec_field_seeds (roots := e.first.allocRootTags)
    (tys := [usizeTy, usizeTy]) (vs := [usize e.i, usize e.j]) hslab hoffs rfl
    (int_fields hfs) (int_fields rfl))

/-- The pointer has the root tag of the buffer. -/
theorem buffer_tag (hs : Starting e (.struct_ l (.vec byte :: fs)))
    (hslab : Stored e.given e.aid a e.off.toNat lay
      (.struct_ l (.vec byte :: fs))
      (.tuple (.vec e.buf e.cap e.len :: others)))
    (hoffs : l.fieldOffsets = 0 :: offs)
    (hfs : fs.all (· matches .int _ _) = true) {b : AllocId} {c : Allocation}
    (hb : e.block = some b)
    (hc : findAllocation b e.given.allocations = some c) :
    e.bufTag = .ptrTag (some (e.root b)) := by
  have h := seeds hs hslab hoffs hfs
  rw [hb] at h
  dsimp only at h
  rw [root_tag hc] at h
  rw [given_root hc]
  refine congrArg TbTagVal.ptrTag ?_
  rw [h]
  exact seed_tag

/-- No pointer is in the allocation of `i` or of `j`. -/
theorem no_pointers (hs : Starting e (.struct_ l (.vec byte :: fs)))
    (hslab : Stored e.given e.aid a e.off.toNat lay
      (.struct_ l (.vec byte :: fs))
      (.tuple (.vec e.buf e.cap e.len :: others)))
    (hoffs : l.fieldOffsets = 0 :: offs)
    (hfs : fs.all (· matches .int _ _) = true) :
    tbClearMemTagsRange e.idI 0 8 e.memTags = e.memTags ∧
      tbClearMemTagsRange e.idJ 0 8 e.memTags = e.memTags := by
  let ⟨h1, h2⟩ := given_id hslab.find
  have hkeep : ∀ {id : AllocId}, e.aid ≠ id → ∀ off r : Nat,
      tbClearMemTagsRange id 0 8 [⟨e.aid, off, r⟩] = [⟨e.aid, off, r⟩] := by
    intro id hne off r
    have hb : Nat.beq e.aid id = false :=
      bool_eq_false_of_ne_true fun h => hne (nat_eq_of_beq h)
    unfold tbClearMemTagsRange
    rw [List.filter_cons, hb]
    rfl
  rw [seeds hs hslab hoffs hfs]
  cases e.block with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
    dsimp only
    cases tbLookupRootTag b e.first.allocRootTags with
    | none => exact ⟨rfl, rfl⟩
    | some r => exact ⟨hkeep h1 _ _, hkeep h2 _ _⟩

theorem unused (hs : Starting e (.struct_ l (.vec byte :: fs)))
    (hslab : Stored e.given e.aid a e.off.toNat lay
      (.struct_ l (.vec byte :: fs))
      (.tuple (.vec e.buf e.cap e.len :: others)))
    (hoffs : l.fieldOffsets = 0 :: offs)
    (hfs : fs.all (· matches .int _ _) = true) : Unused e := by
  let ⟨h1, h2⟩ := given_id hslab.find
  have hkeep : ∀ {id : AllocId}, e.aid ≠ id → ∀ off r : Nat,
      tbClearAllocTags id [⟨e.aid, off, r⟩] = [⟨e.aid, off, r⟩] := by
    intro id hne off r
    have hb : Nat.beq e.aid id = false :=
      bool_eq_false_of_ne_true fun h => hne (nat_eq_of_beq h)
    unfold tbClearAllocTags
    rw [List.filter_cons, hb]
    rfl
  constructor <;> rw [seeds hs hslab hoffs hfs]
  all_goals
    cases e.block with
    | none => rfl
    | some b =>
      dsimp only
      cases tbLookupRootTag b e.first.allocRootTags with
      | none => rfl
      | some r => first | exact hkeep h1 _ _ | exact hkeep h2 _ _

theorem HasVec.sound (hv : HasVec e m a) (hf : Fits e) : Sound e m := by
  let ⟨_, hi, hj⟩ := hf
  constructor
  · refine Entry.refs_of_list ?_ rfl
    unfold tbRefsValidList
    dsimp only
    rw [show refsValidInMemTb m pairTy e.pair
      (lookupLocalFacts 0 (TbTypeMeta.localFacts {}))
      (lookupPointeeSize 0 (TbTypeMeta.pointeeSizes {})) []
      (TbTypeMeta.structFieldFacts {}) = .ok () from
        pair_valid (hv.part .mut hi).valid (hv.part .shared hj).valid]
    rfl
  · have hlen := hv.length
    have hapart := Fits.apart hf
    cases e with
    | mk cm roots memTags aid off block start cap len n i j next =>
      cases block with
      | none => rfl
      | some b =>
        show (spanDisjoint
            (true, b, (UInt64.ofNat (start.toNat + i * n)).toNat,
              (UInt64.ofNat n).toNat * 1)
            (false, b, (UInt64.ofNat (start.toNat + j * n)).toNat,
              (UInt64.ofNat n).toNat * 1) && true && true) = true
        have hlen : start.toNat + len.toNat < 2 ^ 64 := hlen
        have hi : i * n + n ≤ len.toNat := hi
        have hj : j * n + n ≤ len.toNat := hj
        have hapart : i * n + n ≤ j * n ∨ j * n + n ≤ i * n := hapart
        rw [toNat_uint64_ofNat_lt (show start.toNat + i * n < 2 ^ 64 by omega),
          toNat_uint64_ofNat_lt (show start.toNat + j * n < 2 ^ 64 by omega),
          toNat_uint64_ofNat_lt (show n < 2 ^ 64 by omega)]
        unfold spanDisjoint
        dsimp only
        split
        · rfl
        · cases hapart with
          | inl h =>
            rw [Nat.ble_eq_true_of_le (show start.toNat + i * n + n * 1 ≤
              start.toNat + j * n by omega)]
            rfl
          | inr h =>
            rw [Nat.ble_eq_true_of_le (show start.toNat + j * n + n * 1 ≤
              start.toNat + i * n by omega), Bool.or_true]
            rfl

/-- The places of the slices, if the vector has a buffer. -/
theorem pair_places {tmeta : TbTypeMeta} {tagsAt : TbTagsAt}
    {t1 t2 : TbTagVal} :
    tbPlaces [] tmeta tagsAt m 0 [e.pair] [pairTy] [.seq [t1, t2]] =
      match e.block with
      | none => []
      | some b =>
        let size := (UInt64.ofNat e.n).toNat * 1
        [⟨{ borrowed := true }, some (b, (e.ptr (e.i * e.n)).offsetBytes.toNat,
            size), .slice byte, {}, tbExtractPtrTag? t1⟩,
          ⟨{ unique := false, borrowed := true },
            some (b, (e.ptr (e.j * e.n)).offsetBytes.toNat, size),
            .slice byte, {}, tbExtractPtrTag? t2⟩] := by
  let sff := tmeta.structFieldFacts
  change (tbValuePlaces [] sff (tbStoredPlaces [] sff tagsAt m 31) {}
      (e.slice (e.i * e.n)) (.ref .mut (.slice byte)) t1 _ {} none ++
    (tbValuePlaces [] sff (tbStoredPlaces [] sff tagsAt m 31) {}
      (e.slice (e.j * e.n)) (.ref .shared (.slice byte)) t2 _ {} none ++
        [])) ++ [] = _
  have hslice : ∀ id, MirTy.slice byte ≠ .dynTrait id := fun _ h => nomatch h
  rw [ref_places _ _ _ _ _ _ hslice, ref_places _ _ _ _ _ _ hslice]
  cases e with
  | mk cm roots memTags aid off block start cap len n i j next =>
    cases block <;> rfl

/-- The slices are parts of the buffer, and the caller can use them if their
tags permit it. -/
theorem HasVec.pair_parts (hv : HasVec e m a) (hf : Fits e)
    {tmeta : TbTypeMeta} {tagsAt : TbTagsAt} {m' : MemoryState}
    {t1 t2 : TbTagVal} {s : StateTb}
    (h1 : Uses e s.tbState (e.i * e.n) t1 .write)
    (h2 : Uses e s.tbState (e.j * e.n) t2 .read) :
    ∀ r, r ∈ tbPlaces [] tmeta tagsAt m' 0 [e.pair] [pairTy] [.seq [t1, t2]] →
      Handles.IsPart e.buf e.len.toNat r ∧ tbPlaceUsable s r = true := by
  have hlen := hv.length
  let ⟨_, hi, hj⟩ := hf
  have hoff : ∀ k, k + e.n ≤ e.len.toNat →
      (e.ptr k).offsetBytes.toNat = e.start.toNat + k := fun k hk =>
    toNat_uint64_ofNat_lt (show e.start.toNat + k < 2 ^ 64 by omega)
  have hsize : (UInt64.ofNat e.n).toNat * 1 = e.n := by
    rw [toNat_uint64_ofNat_lt hv.n, Nat.mul_one]
  have hpermits : ∀ {b k t kind w}, e.block = some b →
      Uses e s.tbState k t kind →
      (if w = true then MiriAccessKind.write else .read) = kind →
        tbPermits b (e.start.toNat + k) e.n [(tbExtractPtrTag? t, w)] s =
          true := by
    intro b k t kind w hb h hkind
    let ⟨tag, tb', ht, hacc⟩ := h b hb
    unfold tbPermits tbAccessMem
    dsimp only
    rw [ht, hkind]
    dsimp only
    rw [hacc]
    rfl
  intro r hr
  rw [pair_places] at hr
  cases hb : e.block with
  | none => rw [hb] at hr; cases hr
  | some b =>
    rw [hb] at hr
    dsimp only at hr
    rw [hoff _ hi, hoff _ hj, hsize] at hr
    cases hr with
    | head =>
      refine ⟨⟨⟨rfl, rfl, rfl⟩,
        ⟨b, _, _, hb, rfl, Nat.le_add_right _ _, by dsimp only; omega⟩,
        fun i => ⟨_, _, _, rfl⟩⟩, ?_⟩
      unfold tbPlaceUsable
      dsimp only
      rw [hpermits hb h1 rfl]
      cases Nat.beq e.n 0 <;> rfl
    | tail _ hr =>
      cases hr with
      | head =>
        refine ⟨⟨⟨rfl, rfl, rfl⟩,
          ⟨b, _, _, hb, rfl, Nat.le_add_right _ _, by dsimp only; omega⟩,
          fun i => ⟨_, _, _, rfl⟩⟩, ?_⟩
        unfold tbPlaceUsable
        dsimp only
        rw [hpermits hb h2 rfl]
        cases Nat.beq e.n 0 <;> rfl
      | tail _ hr => cases hr

/-- The caller can use both slices at the same time. -/
theorem HasVec.pair_agrees (hv : HasVec e m a) (hf : Fits e)
    {tmeta : TbTypeMeta} {tagsAt : TbTagsAt} {m' : MemoryState}
    {t1 t2 : TbTagVal} {s : StateTb} {before : List TbPlace} :
    tbAllPairs (tbPlacesAgree s before false)
      (tbPlaces [] tmeta tagsAt m' 0 [e.pair] [pairTy] [.seq [t1, t2]]) =
        true := by
  have hlen := hv.length
  have hapart := hf.apart
  let ⟨_, hi, hj⟩ := hf
  rw [pair_places]
  cases e.block with
  | none => rfl
  | some b =>
    refine Eq.trans (Bool.and_true _) (Eq.trans (Bool.and_true _) ?_)
    refine Handles.agree rfl rfl fun _ i hi1 h1 h2 => ?_
    dsimp only at hi1 h1 h2
    rw [toNat_uint64_ofNat_lt (show e.start.toNat + e.i * e.n < 2 ^ 64 by
      omega)] at h1 h2
    rw [toNat_uint64_ofNat_lt (show e.start.toNat + e.j * e.n < 2 ^ 64 by
      omega)] at h1 h2
    rw [toNat_uint64_ofNat_lt hv.n] at hi1 h2
    omega

/-- What the caller gets is sound. -/
theorem returnable (hv : HasVec e e.given a)
    (hs : Starting e (.struct_ l (.vec byte :: fs)))
    (hslab : Stored e.given e.aid a e.off.toNat lay
      (.struct_ l (.vec byte :: fs))
      (.tuple (.vec e.buf e.cap e.len :: others)))
    (hoffs : l.fieldOffsets = 0 :: offs)
    (hfs : fs.all (· matches .int _ _) = true)
    (hrefs : entryRefsValidTb {} (entryMemoryForArgsV2 e.cm
      [.ref .mut (.struct_ l (.vec byte :: fs)), usizeTy, usizeTy]
        e.query.args) 1
      [.ref .mut (.struct_ l (.vec byte :: fs)), usizeTy, usizeTy]
        e.query.args [] = true)
    (howned : ownedTreeOkV2 e.given
      [.ref .mut (.struct_ l (.vec byte :: fs)), usizeTy, usizeTy]
        e.query.args = true)
    (hhandles : [(.ref .mut (.struct_ l (.vec byte :: fs)), e.self),
        (usizeTy, usize e.i), (usizeTy, usize e.j)].filter
          (fun x => tyHasHeapHandleTb x.1 && !isOwnedDataTyV2 x.1) =
        [(.ref .mut (.struct_ l (.vec byte :: fs)), e.self)] ∧
      tyHandlesFoundTb (.ref .mut (.struct_ l (.vec byte :: fs))) = true)
    (hf : Fits e) : Returnable e (.struct_ l (.vec byte :: fs)) := by
  let ⟨_, _, _, hsome⟩ := sliceFromRawPartsCheck_u8_inv hv.whole
  have htag : ∀ {s : StateTb} {isUnsafe}, s.memTags = e.memTags →
      s.allocRootTags = e.newRoots →
      s.run = e.started (.struct_ l (.vec byte :: fs)) isUnsafe →
      ∀ b, e.buf.allocId = some b → ∃ root,
        tbLookupRootTag b s.allocRootTags = some root ∧
          tbLookupMemTag e.aid (e.off.toNat + vecPtrOffsetV2) s.memTags =
            some root ∧
          tbLookupMemTag e.aid (e.off.toNat + vecPtrOffsetV2) s.run.memTags =
            some root := by
    intro s isUnsafe htags hroots hrun b hb
    let ⟨c, hc, _⟩ := hsome b hb
    have hc : findAllocation b e.given.allocations = some c := hc
    have htag := TbTagVal.ptrTag.inj (buffer_tag hs hslab hoffs hfs hb hc)
    rw [hroots, htags, hrun]
    exact ⟨e.root b, given_lookup hs.roots hc, htag, htag⟩
  have hhandles : ∀ (s : StateTb) tag isUnsafe, s.memTags = e.memTags →
      s.allocRootTags = e.newRoots → s.callerMem = e.cm →
      s.run = e.started (.struct_ l (.vec byte :: fs)) isUnsafe →
        tbHandlesUsable [] s (some (pairTy, e.pair, tag)) e.cm = true := by
    intro s tag isUnsafe htags hroots hcm hrun
    have h := Handles.vec_usable (vtables := []) (st := s) (tag := tag)
      (args := [(.ref .mut (.struct_ l (.vec byte :: fs)), e.self),
        (usizeTy, usize e.i), (usizeTy, usize e.j)]) (ty := pairTy)
      (v := e.pair) (aid := e.aid) (off := e.off) (elem := byte)
      (by rw [hrun]; rfl) (by rw [hrun]; rfl) (by
        show (tyHandlesFoundTb _ && true) = true
        rw [hhandles.2]
        rfl) rfl hhandles.1 (by rw [hcm, hrun]; exact howned)
      (by rw [hcm]; exact hslab) hoffs rfl ⟨rfl, rfl, rfl⟩ (int_fields hfs)
      (fun b hb =>
        let ⟨root, h1, h2, _⟩ := htag htags hroots hrun b hb
        ⟨root, h1, h2⟩) (by rw [hrun])
    rw [hcm] at h
    exact h
  have hplaces : ∀ (s : StateTb) t1 t2 isUnsafe, s.memTags = e.memTags →
      s.allocRootTags = e.newRoots → s.callerMem = e.cm →
      s.run = e.started (.struct_ l (.vec byte :: fs)) isUnsafe →
      Uses e s.tbState (e.i * e.n) t1 .write →
      Uses e s.tbState (e.j * e.n) t2 .read →
        tbPlacesKept [] s (some (pairTy, e.pair, .seq [t1, t2])) e.cm =
          true := by
    intro s t1 t2 isUnsafe htags hroots hcm hrun h1 h2
    have h := Handles.vec_places_kept (vtables := []) (st := s)
      (tag := .seq [t1, t2]) (tys := [usizeTy, usizeTy])
      (vs := [usize e.i, usize e.j]) (by rw [hrun]) (by rw [hrun])
      (by rw [hcm]; exact hslab) hoffs
      (fun b hb => vec_field_apart hslab rfl rfl (int_fields hfs) howned hb)
      (no_refs hfs) rfl rfl (congrArg some (Nat.mul_one _))
      (htag htags hroots hrun)
      (fun _ => hv.pair_parts hf h1 h2) (fun _ _ => hv.pair_agrees hf)
    rw [hcm] at h
    exact h
  have hnow := hv.last.sound hf
  have hafter := hv.sound hf
  cases e with
  | mk cm roots memTags aid off block start cap len n i j next =>
    cases block with
    | none => exact ⟨rfl, rfl, hnow, hafter, hrefs, hplaces, hhandles⟩
    | some b =>
      let ⟨c, hc, _⟩ := hsome b rfl
      have hc : findAllocation b cm.allocations = some c := hc
      refine ⟨?_, ?_, hnow, hafter, hrefs, hplaces, hhandles⟩
      · show (isRodataAllocId cm _ b || (isRodataAllocId cm _ b || false)) =
          false
        unfold isRodataAllocId
        rw [hc]
        rfl
      · show ((findAllocation b cm.allocations).isSome &&
          ((findAllocation b cm.allocations).isSome && true)) = true
        rw [hc]
        rfl

/-- Reborrows of slices without a buffer do nothing. -/
theorem empty_reborrow (hb : e.block = none) {req : Mutability} {k : Nat}
    {tag : TbTagVal} {x : MiriTbState × Nat} {prot : Option Nat}
    {m : MemoryState} :
    Reborrows e req (e.slice k) tag (.ptrTag none) x x prot m := by
  intro st _ htb hnt
  cases e with
  | mk cm roots memTags aid off block start cap len n i j next =>
    have hb : block = none := hb
    subst hb
    cases x with
    | mk tb nt =>
      have htb : st.tbState = tb := htb
      have hnt : st.nextTag = nt := hnt
      subst htb hnt
      cases prot <;> cases req <;> rfl

/-- Slices without a buffer point to no memory. -/
theorem empty_uses (hb : e.block = none) {tb : MiriTbState} {k : Nat}
    {tag : TbTagVal} {kind : MiriAccessKind} : Uses e tb k tag kind :=
  fun _ h => nomatch hb.symm.trans h

/-- The next operation of the script is an access through a slice. -/
theorem slice_uses {b : AllocId} (hb : e.block = some b) {spans : List Span}
    {k i tag : Nat} {kind : MiriAccessKind} {tb : MiriTbState}
    {F : List MiriFrameProtectors} {ops : List Op}
    (h : Runs spans e.root e.names tb F (.access i (tag + 1) kind :: ops))
    (hi : Nat.blt i spans.length = true)
    (hspan : spanAt spans i = ⟨b, e.start.toNat + k, e.n⟩) :
    Uses e tb k (.ptrTag (some (e.names tag))) kind := by
  intro b' hb'
  let ⟨tb', h, _⟩ := h.access hi
  rw [hspan] at h
  cases hb.symm.trans hb'
  exact ⟨_, tb', rfl, h⟩

/-- The next operation of the script is a reborrow of a slice. -/
theorem slice_reborrow {b : AllocId} (hb : e.block = some b)
    {spans : List Span} {k i parent new : Nat} {req : Mutability}
    {prot : Option Nat} {tb : MiriTbState} {F : List MiriFrameProtectors}
    {ops : List Op} (h : Runs spans e.root e.names tb F
      (.reborrow i parent (new + 1) (kindOf req) prot prot.isSome :: ops))
    (hfid : miriCheckFrameOpt prot F = .ok ())
    (hi : Nat.blt i spans.length = true)
    (hspan : spanAt spans i = ⟨b, e.start.toNat + k, e.n⟩)
    (hk : e.start.toNat + k < 2 ^ 64) (hn : e.n < 2 ^ 64)
    (hlive : Live m req ⟨b, e.start.toNat + k, e.n⟩) :
    ∃ tb', Reborrows e req (e.slice k)
        (.ptrTag (some (tagsFrom (e.root b) e.names parent)))
        (.ptrTag (some (e.names new))) (tb, e.names new)
        (tb', e.names new + 1) prot m ∧
      Runs spans e.root e.names tb' (Op.frames F
        (.reborrow i parent (new + 1) (kindOf req) prot prot.isSome)) ops := by
  let ⟨a, ha, hl, hm⟩ := hlive
  have hfind : ∀ allocs : List Allocation,
      miriFindAllocation b allocs = findAllocation b allocs := by
    intro allocs
    induction allocs with
    | nil => rfl
    | cons _ allocs ih =>
      unfold miriFindAllocation findAllocation
      rw [ih]
  let ⟨tb', h1, hr⟩ := h.reborrow (mem := m) (a := a) hi hfid
    (by rw [hspan]; exact (hfind _).trans ha) hl (by
      rw [hspan]
      cases req with
      | shared => exact fun h => nomatch h
      | «mut» => exact fun _ => hm rfl)
  rw [hspan] at h1
  refine ⟨tb', fun st hmem htb hnt => ?_, hr⟩
  have hpoints : Points (.slice byte) (e.slice k)
      ⟨b, e.start.toNat + k, e.n⟩ := by
    refine ⟨e.ptr k, hb, toNat_uint64_ofNat_lt hk, .inr ⟨_, rfl, ?_⟩⟩
    show some ((UInt64.ofNat e.n).toNat * 1) = some e.n
    rw [toNat_uint64_ofNat_lt hn, Nat.mul_one]
  have h1 : miriReborrowTagRanged st.mem st.tbState prot b st.nextTag
      (tagsFrom (e.root b) e.names parent) (kindOf req) false (modeOf prot)
      prot.isSome { isFreeze := true } (e.start.toNat + k) e.n =
        .ok (tb', st.nextTag) := by
    rw [hmem, htb, hnt]
    exact h1
  have h2 := reborrow_ref (st := st) (vtables := []) (sff := []) hpoints h1
  have hnt : st.nextTag = e.names new := hnt
  rw [hnt] at h2
  exact h2

/-- The slices are in the buffer `b` of the memory `m`. -/
structure InBuffer (e : Env) (m : MemoryState) (b : AllocId) : Prop where
  first : Live m .mut (e.part₁ b)
  second : Live m .shared (e.part₂ b)
  bound₁ : e.start.toNat + e.i * e.n < 2 ^ 64
  bound₂ : e.start.toNat + e.j * e.n < 2 ^ 64
  exists_ : ∃ c, findAllocation b m.allocations = some c ∧
    ∀ s, s ∈ [e.part₁ b, e.part₂ b] → s.off + s.size ≤ c.bytes.length

theorem in_buffer (hv : HasVec e m a) (hf : Fits e) {b : AllocId}
    (hb : e.block = some b) : InBuffer e m b := by
  let ⟨_, hi, hj⟩ := hf
  have hlen := hv.length
  let ⟨_, _, _, hsome⟩ := sliceFromRawPartsCheck_u8_inv hv.whole
  let ⟨c, hc, hcl, hcb, hcm, _⟩ := hsome b hb
  have hcb : e.start.toNat + e.len.toNat ≤ c.bytes.length := hcb
  refine ⟨⟨c, hc, hcl, fun _ hn => hcm rfl (Nat.lt_of_lt_of_le hn
      (Nat.le_trans (Nat.le_add_left _ _) hi))⟩,
    ⟨c, hc, hcl, fun h => nomatch h⟩, by omega, by omega, c, hc,
      fun s hs => ?_⟩
  cases hs with
  | head => dsimp only; omega
  | tail _ hs => cases hs with
    | head => dsimp only; omega
    | tail _ hs => cases hs

theorem InBuffer.live {b : AllocId} (h : InBuffer e m b) :
    ∀ s, s ∈ [e.part₁ b, e.part₂ b] → Live m .shared s := fun s hs => by
  let ⟨c, hc, hl, _⟩ := h.first
  cases hs with
  | head => exact ⟨c, hc, hl, fun h => nomatch h⟩
  | tail _ hs => cases hs with
    | head => exact h.second
    | tail _ hs => cases hs

end Slices

instance (e : Env) : Decidable (Fits e) := by unfold Fits; infer_instance

end Slices
