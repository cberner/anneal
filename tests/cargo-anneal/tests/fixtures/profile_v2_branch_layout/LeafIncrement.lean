-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import LeafReturn
import LeafScalar
import WriterBytes
import LeafSlice

namespace LeafIncrement
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open LeafContext LeafCall LeafState LeafInput LeafMir LeafBuild Spec PageInput
open WriterHeap
open SharedUse (usize)

variable {d : Data} {a : Entry} {page : Bytes} {s : StateTb} {x : Heap}
  {ls : Slots} {ts : TbTrace.Tags} {post : TerminalOut → Prop}

private theorem clearTag {i : Nat}
    (empty : Trusted.MirSemantics.getElem? ts i = some .none) :
    ts.set i .none = ts := by
  induction ts generalizing i with
  | nil => cases empty
  | cons t ts ih =>
    cases i with
    | zero =>
      cases empty
      rfl
    | succ i => exact congrArg (List.cons t) (ih empty)

private theorem getSet {i : Nat} {old : LocalSlot}
    (live : Trusted.MirSemantics.getElem? ls i = some old) (v : LocalSlot) :
    Trusted.MirSemantics.getElem? (ls.set i v) i = some v := by
  induction ls generalizing i with
  | nil => cases live
  | cons a ls ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih live

private theorem incrementFits (h : Ready d s) (le : d.index + 1 ≤ d.count) :
    d.index + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt le (Nat.lt_trans h.stored.narrow (by decide))

-- Check the stride before reducing the arithmetic. A changed literal
-- should fail at the captured statement itself.
private theorem stride :
    Trusted.MirSemantics.getElem? (body_1.basicBlocks[78]'(by decide)).statements
        4 = some (.assign ⟨176, []⟩ (.binaryOp .addWithOverflow
          (.copy ⟨1, [.deref, .field 5 usize]⟩)
          (.constant ⟨usize, .scalar (BitVec.ofNat 128 1)⟩))) := rfl

-- The checked addition reads the old counter through the receiver.
-- Its overflow bit is the operand of the following assert.
theorem add (h : Running d (some a) page s x) (tip : (x.path 1).tip = 2)
    (le : d.index + 1 ≤ d.count)
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag 5))
    (live : Trusted.MirSemantics.getElem? ls 176 = some (.immediate none))
    (empty : Trusted.MirSemantics.getElem? ts 176 = some .none)
    (next : ∀ y, Running d (some a) page s y → Preserves x y →
      Runs (api 1) tbProgramMeta post
        (atFrame s {id := 1} y 1 78 5
          (ls.set 176 (slot (.tuple [word (d.index + 1), .bool false]))) ts)) :
    Runs (api 1) tbProgramMeta post (atFrame s {id := 1} x 1 78 4 ls ts) := by
  let f := SharedFrame.Stack.frame {id := 1} 1 78 4 ls ts
  let st := {s with frames := [f]}
  let ⟨y, get, ok, more⟩ := LeafScalar.readWordPlace (st := st)
    (tys := body_1.locals) (mode := .mut) (j := 5) (off := 64) h.ready
    (h.live tip) rfl val tv rfl rfl (by decide) rfl h.stored.written rfl
  have read : evalPrimitiveOperandTb body_1.locals ls ts (x.apply st)
      (.copy ⟨1, [.deref, .field 5 usize]⟩) =
      .ok (word d.index, ls, ts, y.apply st) := by
    dsimp only [evalPrimitiveOperandTb, evalOperandToSlotTb]
    rw [get]
    rfl
  have bound := incrementFits h.ready le
  have sum := SharedArith.add (Nat.lt_trans (Nat.lt_succ_self d.index) bound)
    (by decide) bound
  have put := LeafSlice.putLive (tv := .none)
    (v := .tuple [word (d.index + 1), .bool false]) live empty
  rw [clearTag empty] at put
  exact TbTrace.assign rfl rfl rfl stride rfl (SharedArith.binary read rfl sum)
    (SharedArith.pair_ok bound) put rfl (next y (h.extend ok more) more)

theorem pass {n i pc idx target : Nat} {b : BasicBlock}
    (blk : Trusted.MirSemantics.getElem? body_1.basicBlocks pc = some b)
    (last : Trusted.MirSemantics.getElem? b.statements idx = none)
    (len : b.statements.length = idx)
    (term : b.terminator = .assert (.move ⟨i, [.field 1 .bool]⟩)
      false (.overflow .add) target .unreachable)
    (ty : Trusted.MirSemantics.getElem? body_1.locals i =
      some (.tuple [usize, .bool]))
    (val : Trusted.MirSemantics.getElem? ls i =
      some (slot (.tuple [word n, .bool false])))
    (empty : Trusted.MirSemantics.getElem? ts i = some .none)
    (next : Runs (api 1) tbProgramMeta post
      (atFrame s {id := 1} x 1 target 0
        (ls.set i (.partialTuple [some (word n), none])) ts)) :
    Runs (api 1) tbProgramMeta post (atFrame s {id := 1} x 1 pc idx ls ts) := by
  let st := atFrame s {id := 1} x 1 pc idx ls ts
  let xs := ls.set i (.partialTuple [some (word n), none])
  have moved : readPlaceV2 body_1.locals ls st.mem true
      ⟨i, [.field 1 .bool]⟩ = .ok (.bool, some (.bool false), xs, st.mem) := by
    dsimp only [readPlaceV2]
    rw [ty, val]
    change (match Trusted.MirSemantics.setElem? ls i
        (.partialTuple [some (word n), none]) with
      | some ys => Except.ok (MirTy.bool, some (Val.bool false), ys, st.mem)
      | none => .error FaultKind.unsupported) = _
    rw [LeafSlice.setLive val]
  have read : evalPrimitiveOperandTb body_1.locals ls ts st
      (.move ⟨i, [.field 1 .bool]⟩) = .ok (.bool false, xs, ts, st) := by
    simp only [evalPrimitiveOperandTb, evalOperandToSlotTb, readPlaceTb, ty,
      val, empty, slot, Bool.and_false, ite_bool_false (b := false) rfl,
      tbTouchIndexProjs, resolveIndexProjsV2, consResolvedProjV2,
      moved, Option.getD, xs, getSet val]
    rfl
  let f := SharedFrame.Stack.frame {id := 1} 1 pc idx ls ts
  have step : evalStepTbWithState (api 1) tbProgramMeta 0 st =
      .step (atFrame s {id := 1} x 1 target 0 xs ts) := by
    rw [evalStepTbWithState, show st.frames = [f] from rfl]
    dsimp only
    rw [show activeFrameBody (api 1) f.frame = some body_1 from rfl]
    dsimp only
    rw [show f.frame.blockIdx = pc from rfl, blk]
    dsimp only
    rw [show f.frame.stmtIdx = idx from rfl, last, len, term, Nat.beq_refl]
    change evalTerminatorTb (api 1) {} body_1 b f [] st
      program.panicStrategy program.hasLocalPanicHandler program.overflowChecks = _
    simp only [evalTerminatorTb, term, f, SharedFrame.Stack.frame, FrameTb.mk, read]
    rfl
  refine .step ?_ next
  change evalStepTbWith (api 1) tbProgramMeta 0 st = _
  rw [evalStepTbWith, step]

-- The assert has already moved field 1. Moving field 0 empties the
-- whole local, so the interpreter also clears its tag.
theorem moveSum {n i : Nat} {dst : Option Nat} {st : StateTb}
    (ty : Trusted.MirSemantics.getElem? body_1.locals i =
      some (.tuple [usize, .bool]))
    (val : Trusted.MirSemantics.getElem? ls i =
      some (.partialTuple [some (word n), none]))
    (empty : Trusted.MirSemantics.getElem? ts i = some .none) :
    evalRvalueTb {} dst body_1.locals ls ts st usize
      (.use (.move ⟨i, [.field 0 usize]⟩)) [] =
        .ok (word n, .none, ls.set i (.immediate none), ts, st) := by
  have moved : readPlaceV2 body_1.locals ls st.mem true
      ⟨i, [.field 0 usize]⟩ =
      .ok (usize, some (word n), ls.set i (.immediate none), st.mem) := by
    dsimp only [readPlaceV2]
    rw [ty, val]
    change (match Trusted.MirSemantics.setElem? ls i (.immediate none) with
      | some xs => Except.ok (usize, some (word n), xs, st.mem)
      | none => .error FaultKind.unsupported) = _
    rw [LeafSlice.setLive val]
  have read : readPlaceTb body_1.locals ls ts st true ⟨i, [.field 0 usize]⟩ =
      .ok (usize, some (word n), .none, ls.set i (.immediate none), ts,
        st) := by
    simp only [readPlaceTb, ty, val, empty, Bool.and_false,
      ite_bool_false (b := false) rfl, tbTouchIndexProjs,
      resolveIndexProjsV2, consResolvedProjV2, moved, Option.getD,
      getSet val, LeafSlice.setLive empty, clearTag empty]
    rfl
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [read]
  rfl

private abbrev field : Place := ⟨1, [.deref, .field 5 usize]⟩
private abbrev dest : PlaceDestTb :=
  ⟨.derefProjected ty_2 ⟨72, 3⟩ usize 64 builder, some 5⟩

private theorem resolve (st : StateTb)
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag 5)) :
    resolvePlaceDestTb body_1.locals ls ts st field usize = .ok (dest, st) := by
  have ty : Trusted.MirSemantics.getElem? body_1.locals 1 =
      some (.ref .mut ty_2) := rfl
  -- Resolve the address separately to avoid rewriting under the
  -- branch that pairs it with the receiver tag.
  have place : resolvePlaceDestV2 body_1.locals ls st.mem field usize =
      .ok dest.dest := by
    dsimp only [resolvePlaceDestV2, resolveIndexProjsV2, consResolvedProjV2]
    rw [ty, val]
    rfl
  dsimp only [resolvePlaceDestTb, tbTouchIndexProjs, resolveIndexProjsV2,
    consResolvedProjV2]
  rw [ty, val, tv]
  change (match resolvePlaceDestV2 body_1.locals ls st.mem field usize with
    | .error e => Except.error e
    | .ok p => .ok (PlaceDestTb.mk p (some 5), st)) = _
  rw [place]

-- The memory update and the new borrow heap are separate arguments
-- to atFrame, as they are at the return step.
noncomputable abbrev updated (d : Data) (s : StateTb) : StateTb :=
  let bs := d.bs.take 64 ++ LeafRecord.wordBytes (d.index + 1)
  let allocs := replaceAllocation ⟨2, 3, .mut, bs, true⟩ s.mem.allocations
  {s with mem := {s.mem with allocations := allocs}}

private theorem writeValue (h : Ready d s) (le : d.index + 1 ≤ d.count)
    (ls : Slots) :
    writePlaceDestV2 ls s.mem dest.dest usize (word (d.index + 1)) =
      .ok (ls, (updated d s).mem) := by
  simp only [writePlaceDestV2, SharedArith.word_ok (incrementFits h le),
    ite_bool_false (b := !true) rfl, h.found, isInBounds,
    h.stored.length, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add,
    h.stored.storeWritten h.found le]
  rfl

-- Only receiver aliases can be retired by the store. The page and both
-- input slices still have their original protected or root tags.
private theorem trim (h : Saved (some a) x) : Saved (some a) (x.trim 2 5) := by
  refine ⟨h.frames, ?_, ?_, ?_, ?_⟩
  · rw [trim_at]
    rfl
  · rw [trim_away _ (show 2 ≠ 1 by decide)]
    exact h.pageRoot
  · rw [trim_away _ (show 2 ≠ 3 by decide)]
    exact h.key
  · rw [trim_away _ (show 2 ≠ 4 by decide)]
    exact h.value

private theorem write (h : Running d (some a) page s x)
    (le : d.index + 1 ≤ d.count) (frames : List FrameTb)
    (ls : Slots) (ts : TbTrace.Tags) :
    ∃ y, writePlaceDestTb ls ts (x.apply {s with frames}) dest usize
        (word (d.index + 1)) .none =
        .ok (ls, ts, y.apply {updated d s with frames}) ∧
      Valid (updated d s).mem y ∧ Saved (some a) y := by
  let st := {s with frames}
  have found := h.ready.recordAlloc
  let ⟨y, access, ok, keep⟩ := WriterHeap.write (s := st) (off := 64) (len := 8)
    rules h.valid found (h.toSaved.exclusive h.valid found) (by decide)
  refine ⟨y, ?_, ?_, (trim h.toSaved).extend keep⟩
  · unfold writePlaceDestTb
    rw [show (x.apply st).mem = s.mem from rfl, writeValue h.ready le]
    change (match tbCommitMemWrite (x.apply st) (updated d s).mem usize 2 64
        (some 5) (word (d.index + 1)) .none with
      | .error e => Except.error e
      | .ok t => .ok (ls, ts, t)) = _
    rw [tbCommitMemWrite, show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl]
    dsimp only
    rw [access]
    have tags : tbClearMemTagsRange 2 64 8 (y.apply st).memTags =
        (y.apply st).memTags := by
      rw [show (y.apply st).memTags = s.memTags from rfl, h.tags]
      rfl
    dsimp only
    rw [tags]
    rfl
  · apply WriterBytes.validReplace ok h.receiver
    exact (h.stored.update ⟨page, d.index + 1⟩ h.length le).length.trans
      h.stored.length.symm

-- The write changes only the last word of the receiver. Keep the exact
-- caller image and the protected tags needed by LeafReturn.finish.
theorem store (h : Running d (some a) page s x) (le : d.index + 1 ≤ d.count)
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag 5))
    (sum : Trusted.MirSemantics.getElem? ls 176 =
      some (.partialTuple [some (word (d.index + 1)), none]))
    (empty : Trusted.MirSemantics.getElem? ts 176 = some .none)
    (next : ∀ y, Valid (updated d s).mem y → Saved (some a) y →
      Image d (some a) page (d.bs.take 64 ++ LeafRecord.wordBytes (d.index + 1))
        (updated d s) [] →
      Runs (api 1) tbProgramMeta post
        (atFrame (updated d s) {id := 1} y 1 79 1
          (ls.set 176 (.immediate none)) ts)) :
    Runs (api 1) tbProgramMeta post (atFrame s {id := 1} x 1 79 0 ls ts) := by
  let f := SharedFrame.Stack.frame {id := 1} 1 79 0 ls ts
  let st := x.apply {s with frames := [f]}
  let xs := ls.set 176 (.immediate none)
  let ⟨y, written, ok, saved⟩ := write h le [f] xs ts
  have image : Image d (some a) page
      (d.bs.take 64 ++ LeafRecord.wordBytes (d.index + 1))
      (updated d s) [] := by
    let ⟨retired, dead, allocs⟩ := h.allocs
    refine ⟨h.caller, retired, dead, ?_⟩
    dsimp only [updated]
    rw [allocs]
    rfl
  refine .step ?_ (next y ok saved image)
  have step : evalStepTbWithState (api 1) tbProgramMeta 0 st =
      .step (atFrame (updated d s) {id := 1} y 1 79 1 xs ts) := by
    change tbContinueStep (evalStatementTb {} body_1 f [] st
      (.assign field (.use (.move ⟨176, [.field 0 usize]⟩)))) = _
    rw [evalStatementTb,
      show placeStaticTyV2 body_1.locals field = some usize from rfl]
    dsimp only [f, SharedFrame.Stack.frame, FrameTb.mk]
    rw [resolve st val tv]
    simp only [List.isEmpty, ite_bool_false (b := false) rfl,
      show body_1.vtables = [] from rfl, moveSum rfl sum empty]
    change writePlaceDestTb (ls.set 176 (.immediate none)) ts st dest usize
      (word (d.index + 1)) .none = _ at written
    rw [written]
    rfl
  change evalStepTbWith (api 1) tbProgramMeta 0 st = _
  rw [evalStepTbWith, step]

end LeafIncrement
