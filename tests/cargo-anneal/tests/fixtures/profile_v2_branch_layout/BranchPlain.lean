-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchContext

namespace BranchPlain
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open BranchContext BranchMir BranchInput SharedHeap SharedFrame
open SharedUse (usize)
open SharedReturn (Plain)
open SharedArray (byte)

variable {m : MemoryState} {x y : Loans}

-- A call with no references still consumes a frame ID. It leaves the
-- allocation trees and the next tag unchanged.
private def push (x : Loans) : Loans :=
  { x with
    tree := ⟨⟨x.frame, []⟩ :: x.tree.frames, x.tree.allocTrees⟩
    frame := x.frame + 1 }

private theorem enter (valid : Valid m x) :
    miriBeginFrame x.tree x.frame = .ok (push x).tree ∧ Valid m (push x) := by
  refine ⟨?_, ?_, valid.bound, ?_⟩
  · simp only [push, miriBeginFrame, miriFindFrame?,
      SharedRules.lookup_skips_older valid.frames]
  · intro f hf
    cases hf with
    | head => exact Nat.lt_succ_self _
    | tail _ h => exact Nat.lt_succ_of_lt (valid.frames f h)
  · intro id size hit
    let ⟨root, tracked, free⟩ := valid.trees id size hit
    refine ⟨root, tracked, ?_⟩
    intro f hf
    cases hf with
    | head => exact List.not_mem_nil
    | tail _ h => exact free f h

-- Nested calls may have grown the trees. Pop only the empty frame,
-- retaining every tag that was available to the caller.
private theorem leave (valid : Valid m x) (ok : Valid m y)
    (more : Extends (push x) y) :
    ∃ z, miriExitCallFrame m y.tree x.frame = .ok z.tree ∧
      z.frame = y.frame ∧ z.next = y.next ∧ Valid m z ∧ Extends x z := by
  have stack : y.tree.frames = ⟨x.frame, []⟩ :: x.tree.frames := more.stack
  have lookup : miriFindFrame? x.frame y.tree.frames = some ⟨x.frame, []⟩ := by
    simp only [stack, miriFindFrame?, List.foldl_cons, Nat.beq_refl, ite_true,
      SharedRules.lookup_skips_older valid.frames]
  let tree := miriEndCall y.tree x.frame
  have popped : tree.frames = x.tree.frames := by
    simp only [tree, miriEndCall, stack, List.foldl_cons, Nat.beq_refl,
      ite_true, SharedRules.end_keeps_older valid.frames, List.nil_append]
  have older (f) (hf : f ∈ tree.frames) : f ∈ y.tree.frames := by
    rw [stack]
    exact .tail _ (popped ▸ hf)
  refine ⟨{ y with tree := tree }, SharedRelease.exit_empty m lookup, rfl,
    rfl, ⟨fun f hf => ok.frames _ (older f hf), ok.bound, ?_⟩,
    popped, Nat.le_of_lt more.frames, more.keep⟩
  intro id size hit
  let ⟨root, tracked, free⟩ := ok.trees id size hit
  exact ⟨root, tracked, fun f hf => free f (older f hf)⟩

-- The type check handles shape and length. Neither ownership nor span
-- validation needs to inspect the numeric value of any byte.
private theorem bytes (m : MemoryState) (bs : Val) :
    ownedTreeOkWithVTablesV2 [] m [.array byte 8] [bs] = true ∧
    spansPairwiseDisjoint (tbEntryValueSpans {} m 1 [.array byte 8] [bs] []) =
      true := by
  have empty : ownedRootsWithVTablesV2 [] m (.array byte 8) bs = some [] ∧
      valueAccessSpansWithVTables [] m (.array byte 8) bs = [] := by
    cases bs with
    | array vs =>
      change ownedRootsArrayV2 m byte vs = some [] ∧
        refAccessSpansArray byte vs = []
      induction vs with
      | nil => exact ⟨rfl, rfl⟩
      | cons v vs ih =>
        rw [ownedRootsArrayV2, ih.1, refAccessSpansArray, ih.2]
        cases v <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  simp only [ownedTreeOkWithVTablesV2, ownedRootsListWithVTablesV2, empty.1,
    tbEntryValueSpans, empty.2]
  exact ⟨rfl, rfl⟩

variable {s u : StateTb} {root : Nat} {post : TerminalOut → Prop} {f : FrameTb}
  {rest : List FrameTb} {parent : Body} {bb : BasicBlock} {dst target : Nat}
  {args : List Operand} {aa : UnwindAction} {old : Option Val} {xs ys : Slots}
  {ts us : TbTrace.Tags}

private theorem sizeRun (valid : Valid s.mem x) :
    Executes (entryProgForBody program root) tbProgramMeta s x 7 body_7
      [] [] (word 8) .none := by
  intro stack post resume
  refine steps 1 rfl ?_
  exact resume x valid (.refl _) 0 1 _ _ _ rfl rfl rfl rfl rfl rfl
    (fun _ => rfl)

private theorem resume {fn : Nat} {b : Body} {ty : MirTy}
    {v : Val} {tv : TbTagVal} (valid : Valid s.mem x) (plain : Plain ty v)
    (lookup : Trusted.MirSemantics.getElem? program.bodies fn = some b)
    (ret : Trusted.MirSemantics.getElem? b.locals 0 = some ty)
    (metadata : b.tbMeta = {})
    (body : activeFrameBody (entryProgForBody program root) f.frame =
      some parent)
    (block : Trusted.MirSemantics.getElem? parent.basicBlocks
      f.frame.blockIdx = some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .call fn args ⟨dst, []⟩ (some target) aa)
    (pending : f.pending = none)
    (dest : Trusted.MirSemantics.getElem? parent.locals dst = some ty)
    (saved : put dst f.frame.locals f.localTags v tv = some (ys, us))
    (next : ∀ z, Valid s.mem z → Extends x z →
      Runs (entryProgForBody program root) tbProgramMeta post
        (jump f rest (z.apply s) target ys us)) :
    Resume (entryProgForBody program root) tbProgramMeta post s
      ⟨x.frame, some ⟨dst, []⟩, some target, f :: rest⟩
      (push x) fn b v tv := by
  refine SharedReturn.deliver (x := x) rfl lookup ret metadata plain.typed
    (plain.valid _) (plain.spans _) (plain.owned _)
    body block last term pending dest ?_
  intro y validY more
  let ⟨z, exit, frame, fresh, validZ, keep⟩ := leave valid validY more
  exact ⟨z, exit, frame, fresh, fun st _ =>
    ⟨z, tv, ys, us, plain.reborrow _ _, saved, next z validZ keep⟩⟩

/-- `PageNumber::serialized_size` returns eight in an immediate usize slot. -/
theorem size (valid : Valid s.mem x)
    (head : u.frames = f :: rest)
    (same : x.apply {s with frames := u.frames} = u)
    (body : activeFrameBody (entryProgForBody program root) f.frame =
      some parent)
    (block : Trusted.MirSemantics.getElem? parent.basicBlocks
      f.frame.blockIdx = some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .call 7 args ⟨dst, []⟩ (some target) aa)
    (unwind : callUnwindAllowedV2 program.panicStrategy aa = true)
    (place : (!moveDefinitelyDisjoint args ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? parent.locals dst = some usize)
    (pending : f.pending = none)
    (operands : evalArgOperandsTb parent.locals f.frame.locals f.localTags
      u args = .ok ([], [], xs, ts, u))
    (out : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (saved : put dst xs ts (word 8) .none = some (ys, us))
    (next : ∀ z, Valid s.mem z → Extends x z →
      Runs (entryProgForBody program root) tbProgramMeta post
        (jump f rest (z.apply s) target ys us)) :
    Runs (entryProgForBody program root) tbProgramMeta post u := by
  rw [← same] at operands ⊢
  let ⟨start, ok⟩ := enter valid
  refine .step (SharedCall.dispatch (x := x) (y := push x)
    (callee := body_7) (retTy := usize) (after := [])
    rfl head body block last term unwind place dest rfl rfl rfl rfl rfl
    rfl rfl rfl operands out rfl rfl rfl rfl rfl rfl rfl start rfl) ?_
  refine sizeRun (s := s) ok _ _ ?_
  exact resume valid (Plain.word (by decide)) rfl rfl rfl body block last
    term pending dest saved next

/-- Pass the byte array by value to `PageNumber::from_le_bytes`. The
caller receives the decoder's value and its aggregate tag intact. -/
theorem decode (bs v : Val) (tv : TbTagVal)
    (typed : checkValV2 bs (.array byte 8) = true) (plain : Plain ty_7 v)
    (exec : ∀ x, Valid s.mem x →
      Executes (entryProgForBody program root) tbProgramMeta s x 8 body_8
        [bs] [.none] v tv)
    (valid : Valid s.mem x)
    (head : u.frames = f :: rest)
    (same : x.apply {s with frames := u.frames} = u)
    (body : activeFrameBody (entryProgForBody program root) f.frame =
      some parent)
    (block : Trusted.MirSemantics.getElem? parent.basicBlocks
      f.frame.blockIdx = some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .call 8 args ⟨dst, []⟩ (some target) aa)
    (unwind : callUnwindAllowedV2 program.panicStrategy aa = true)
    (place : (!moveDefinitelyDisjoint args ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? parent.locals dst = some ty_7)
    (pending : f.pending = none)
    (operands : evalArgOperandsTb parent.locals f.frame.locals f.localTags
      u args = .ok ([(.array byte 8, bs)], [.none], xs, ts, u))
    (out : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (saved : put dst xs ts v tv = some (ys, us))
    (next : ∀ z, Valid s.mem z → Extends x z →
      Runs (entryProgForBody program root) tbProgramMeta post
        (jump f rest (z.apply s) target ys us)) :
    Runs (entryProgForBody program root) tbProgramMeta post u := by
  have check : checkArgsMatchV2 [bs] [.array byte 8] = true :=
    Bool.and_eq_true_iff.mpr ⟨typed, rfl⟩
  let ⟨owns, spans⟩ := bytes s.mem bs
  rw [← same] at operands ⊢
  let ⟨start, ok⟩ := enter valid
  refine .step (SharedCall.dispatch (x := x) (y := push x)
    (callee := body_8) (retTy := ty_7) (after := [.none])
    rfl head body block last term unwind place dest rfl rfl rfl rfl rfl
    rfl rfl rfl operands out rfl rfl rfl check rfl owns spans start rfl) ?_
  refine exec _ ok _ _ ?_
  exact resume valid plain rfl rfl rfl body block last term pending dest
    saved next

end BranchPlain
