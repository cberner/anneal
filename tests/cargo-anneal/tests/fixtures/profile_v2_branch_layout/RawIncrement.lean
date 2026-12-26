-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawPlace
import RawRecord
import RawScalar

namespace RawIncrement
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open SharedHeap (Found)
open SharedUse (usize)
open TbTrace (Slots)
open WriterHeap RawContext RawState RawMir
open RawPlace (Args blank dead field nthPtr nthTail nthPrefix tags)
open RawFlow (Kept)
open LeafInput (builder)
open Spec (word)

/-- The row index stays indirect while the counter advances. Local 29 is
empty both before the addition and after the two moves from its result. -/
abbrev enter (a : Args) :=
  nthPrefix a (dead 5 ++ ([blank, blank, blank] ++ (field ++
    (dead 1 ++ (nthPtr ++ (field ++ nthTail (List.replicate 6 blank)))))))

/-- The counter occupies the final word of the receiver. Keep the original
caller image for the eventual return. -/
noncomputable def advance (d : Data) (a : Args) : Data :=
  { d with
    kind := .branch a.width a.n (a.i + 1)
    bs := d.bs.take 40 ++ LeafRecord.wordBytes (a.i + 1) }

private noncomputable abbrev updated (d : Data) (a : Args) (s : StateTb) :=
  let receiver : Allocation := ⟨2, 3, .mut, (advance d a).bs, true⟩
  let allocs := replaceAllocation receiver s.mem.allocations
  {s with mem := {s.mem with allocations := allocs}}

variable {d : Data} {a : Args} {s : StateTb} {x y : Heap} {ls : List Allocation}
  {post : TerminalOut → Prop}

private theorem incrementFits (h : Ready d s)
    (kind : d.kind = .branch a.width a.n a.i) (lt : a.i < a.n) :
    a.i + 1 < 2 ^ 64 := by
  have stored := h.stored
  rw [kind] at stored
  exact Nat.lt_of_le_of_lt lt (Nat.lt_trans stored.fields.2.1 (by decide))

private theorem lookup (d : Data) (a : Args) (s : StateTb) {id : Nat}
    (gt : 3 < id) :
    findAllocation id (updated d a s).mem.allocations =
      findAllocation id s.mem.allocations :=
  Anneal.MirSymExec.V2.findAllocation_replaceAllocation_ne id _
    (Nat.ne_of_lt (Nat.lt_trans (show 2 < 3 by decide) gt)) _

-- The store can retire aliases of the receiver. The row spill has a
-- separate allocation, so its root stays usable for the next index read.
private theorem kept (d : Data) (k : Kept (some a.row) ls s x)
    (keep : Preserves (x.trim 2 4) y) :
    Kept (some a.row) ls (updated d a s) y := by
  have away (i : RawFlow.Index) (hi : some a.row = some i) :
      (x.trim 2 4).path i.id = x.path i.id :=
    trim_away _ (Nat.ne_of_lt (Nat.lt_trans (by decide) (k.active i hi).1)) _
  refine Kept.extend ⟨k.shape, ?_, k.prior, ?_⟩ keep
  · intro i hi
    let ⟨gt, held⟩ := k.active i hi
    refine ⟨gt, (lookup d a s gt).trans held.lookup, held.root, ?_⟩
    change ((x.trim 2 4).path i.id).writer i.root
    rw [away i hi]
    exact held.writer
  · intro i hi
    rw [away i hi]
    exact k.readable i hi

private theorem running (h : Running d (some a.key) d.page s x ls)
    (kind : d.kind = .branch a.width a.n a.i) (lt : a.i < a.n)
    (ok : Valid s.mem y) (keep : Preserves (x.trim 2 4) y) :
    Running (advance d a) (some a.key) d.page (updated d a s) y ls := by
  have saved : Saved (some a.key) (x.trim 2 4) :=
    ⟨h.frames, rfl, h.pageRoot, h.key⟩
  have stored := h.stored
  have tagged := h.tags
  rw [kind] at stored tagged
  have new := RawRecord.update stored (a.i + 1) lt
  refine ⟨⟨h.caller, ?_⟩, saved.extend keep, new, rfl, tagged, h.next, ?_,
    fun i hi => keep.fresh i (h.fresh i hi), ?_⟩
  · let ⟨past, gone, allocs⟩ := h.allocs
    refine ⟨past, gone, ?_⟩
    dsimp only [updated]
    rw [allocs]
    rfl
  · intro i hi
    exact (lookup d a s (Nat.lt_of_lt_of_le h.next hi)).trans (h.free i hi)
  · exact WriterBytes.validReplace ok h.receiver
      (new.length.trans stored.length.symm)

private abbrev counter : Place := ⟨1, [.deref, .field 3 usize]⟩
private abbrev dest : PlaceDestTb :=
  ⟨.derefProjected ty_2 ⟨48, 3⟩ usize 40 builder, some 4⟩

private theorem write (h : Running d (some a.key) d.page s x ls)
    (kind : d.kind = .branch a.width a.n a.i) (lt : a.i < a.n)
    (frames : List FrameTb) (xs : Slots) (ts : TbTrace.Tags) :
    ∃ y, writePlaceDestTb xs ts (x.apply {s with frames}) dest usize
        (word (a.i + 1)) .none =
        .ok (xs, ts, y.apply {updated d a s with frames}) ∧
      Running (advance d a) (some a.key) d.page (updated d a s) y ls ∧
      Preserves (x.trim 2 4) y := by
  have stored : RawShape.Stored (.branch a.width a.n a.i) d.page d.bs :=
    kind ▸ h.stored
  have fit := incrementFits h.ready kind lt
  have found : Found s.mem 2 48 := by
    have hit := h.ready.recordAlloc
    rw [kind] at hit
    exact hit
  have value : writePlaceDestV2 xs s.mem dest.dest usize (word (a.i + 1)) =
      .ok (xs, (updated d a s).mem) := by
    simp only [writePlaceDestV2, SharedArith.word_ok fit,
      ite_bool_false (b := !true) rfl, h.receiver, isInBounds,
      show d.bs.length = 48 from stored.length,
      show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add,
      RawRecord.storeWritten stored h.receiver (j := a.i + 1) lt]
    rfl
  let st := {s with frames}
  let ⟨y, access, ok, keep⟩ := WriterHeap.write (s := st) (off := 40) (len := 8)
    rules h.valid found (h.toSaved.exclusive h.valid found) (by decide)
  have tagged := h.tags
  rw [kind] at tagged
  refine ⟨y, ?_, running h kind lt ok keep, keep⟩
  unfold writePlaceDestTb
  rw [show (x.apply st).mem = s.mem from rfl, value]
  change (match tbCommitMemWrite (x.apply st) (updated d a s).mem usize 2 40
      (some 4) (word (a.i + 1)) .none with
    | .error e => Except.error e
    | .ok t => .ok (xs, ts, t)) = _
  rw [tbCommitMemWrite, show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [access]
  have clear : tbClearMemTagsRange 2 40 8 (y.apply st).memTags =
      (y.apply st).memTags := by
    rw [show (y.apply st).memTags = s.memTags from rfl, tagged]
    rfl
  dsimp only
  rw [clear]
  rfl

private abbrev pending (a : Args) :=
  (enter a).set 29 (.partialTuple [some (word (a.i + 1)), none])

private theorem store (h : Running d (some a.key) d.page s x ls)
    (kind : d.kind = .branch a.width a.n a.i) (lt : a.i < a.n)
    (next : ∀ y,
      Running (advance d a) (some a.key) d.page (updated d a s) y ls →
      Preserves (x.trim 2 4) y →
      RawPlace.run .nthSum post (updated d a s) y 5 1 (enter a)
        (tags .nthSum .none)) :
    RawPlace.run .nthSum post s x 5 0 (pending a) (tags .nthSum .none) := by
  let ts := tags .nthSum .none
  let f := SharedFrame.Stack.frame {id := 1} 2 5 0 (pending a) ts
  let st := x.apply {s with frames := [f]}
  let ⟨y, written, running, keep⟩ := write h kind lt [f] (enter a) ts
  have step : evalStepTbWithState (api 2) tbProgramMeta 0 st =
      .step (atFrame (updated d a s) {id := 1} y 2 5 1 (enter a) ts) := by
    change tbContinueStep (evalStatementTb {} body_2 f [] st
      (.assign counter (.use (.move ⟨29, [.field 0 usize]⟩)))) = _
    rw [evalStatementTb,
      show placeStaticTyV2 body_2.locals counter = some usize from rfl]
    dsimp only [f, SharedFrame.Stack.frame, FrameTb.mk]
    rw [show resolvePlaceDestTb body_2.locals (pending a) ts st counter usize =
      .ok (dest, st) from rfl]
    have move : evalRvalueTb {} none body_2.locals (pending a) ts st usize
        (.use (.move ⟨29, [.field 0 usize]⟩)) [] =
        .ok (word (a.i + 1), .none, enter a, ts, st) := rfl
    simp only [List.isEmpty, ite_bool_false (b := false) rfl,
      show body_2.vtables = [] from rfl, move]
    rw [written]
    rfl
  refine .step ?_ (next y running keep)
  change evalStepTbWith (api 2) tbProgramMeta 0 st = _
  rw [evalStepTbWith, step]

-- Pin the literal before reducing the arithmetic so a skipped key
-- fails at the changed statement.
private theorem stride :
    Trusted.MirSemantics.getElem? (body_2.basicBlocks[3]'(by decide)).statements
        8 = some (.assign ⟨29, []⟩ (.binaryOp .addWithOverflow
          (.copy ⟨1, [.deref, .field 3 usize]⟩)
          (.constant ⟨usize, .scalar (BitVec.ofNat 128 1)⟩))) := rfl

/-- Execute the checked increment in `write_nth_key`. The bound on the total
key count ensures that the assertion consumes a false overflow flag. -/
theorem run (a : Args) (h : Running d (some a.key) d.page s x ls)
    (k : Kept (some a.row) ls s x) (kind : d.kind = .branch a.width a.n a.i)
    (lt : a.i < a.n) (tip : (x.path 1).tip = 2)
    (next : ∀ s' y, Running (advance d a) (some a.key) d.page s' y ls →
      Kept (some a.row) ls s' y → (y.path 1).tip = 2 →
      RawPlace.run .nthSum post s' y 5 1 (enter a) (tags .nthSum .none)) :
    RawPlace.run .nthSum post s x 3 8 (enter a) (tags .nthSum .none) := by
  let ts := tags .nthSum .none
  let f := SharedFrame.Stack.frame {id := 1} 2 3 8 (enter a) ts
  let st := {s with frames := [f]}
  let ⟨y, get, ok, more⟩ := RawScalar.readWrittenPlace (st := st)
    (tys := body_2.locals) (mode := .mut) (ls := enter a) (ts := ts)
    h.ready (h.live tip) kind rfl rfl rfl rfl
  have read : evalPrimitiveOperandTb body_2.locals (enter a) ts (x.apply st)
      (.copy counter) = .ok (word a.i, enter a, ts, y.apply st) := by
    dsimp only [evalPrimitiveOperandTb, evalOperandToSlotTb, counter]
    rw [get]
    rfl
  have fit := incrementFits h.ready kind lt
  have sum := SharedArith.add (Nat.lt_trans (Nat.lt_succ_self a.i) fit)
    (by decide) fit
  refine TbTrace.assign rfl rfl rfl stride rfl (SharedArith.binary read rfl sum)
    (SharedArith.pair_ok fit) rfl rfl ?_
  refine TbTrace.steps 1 (t := atFrame s {id := 1} y 2 5 0 (pending a) ts)
    rfl ?_
  refine store (h.extend ok more) kind lt ?_
  intro z running keep
  exact next _ z running (kept d (k.extend more) keep)
    ((keep.tip 1).trans ((more.tip 1).trans tip))

end RawIncrement
