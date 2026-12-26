-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditContext
import SharedArith
import SharedReturn
import WriterSlice
import EditState
import EditWidth
import EditSlice

namespace EditAccessor
open SharedHeap hiding Valid
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditMir EditContext WriterHeap PageInput SharedArith
open SharedFrame (Stack)
open SharedUse (usize opt)
open SharedGet (refBytes)

variable {bs : Bytes} {kw vw : Option Nat} {n t u root : Nat} {s : StateTb}
  {stack : Stack} {x : Heap} {post : TerminalOut → Prop} {kt vt : TbTagVal}

abbrev record (bs : Bytes) (kw vw : Option Nat) (n : Nat) :=
  Val.tuple [view bs, width kw, width vw, word n]

-- A width copied from memory can carry the tag of a Some payload.
-- Neither width contains a reference, so packing preserves both tags.
abbrev recordTag (u : Nat) (kt vt : TbTagVal) :=
  TbTagVal.seq [tag u, kt, vt, .none]

theorem recordTyped (key : fits kw) (value : fits vw)
    (field : Fields.WordAt bs 2 2 n) :
    checkValV2 (record bs kw vw n) ty_4 = true := by
  change (true && (checkValV2 (width kw) opt &&
    (checkValV2 (width vw) opt && (checkValV2 (word n) usize && true)))) = true
  rw [width_ok key, width_ok value,
    word_ok (Nat.lt_trans field.fits (by decide))]
  rfl

theorem recordValid (page : WriterSlice.PageBacking bs s) :
    refsValidInMemTb s.mem ty_4 (record bs kw vw n) {} none [] [] = .ok () := by
  have good : refsValidInMemTbCore [] [] s.mem (view bs) refBytes {} =
      .ok () :=
    WriterBytes.sliceRef page.page (fun _ => rfl)
      (Nat.le_of_eq (Nat.zero_add bs.length)) page.small
  change refsValidInMemTbStructFields [] [] s.mem _ 0
    [view bs, width kw, width vw, word n] [refBytes, opt, opt, usize] = _
  rw [refsValidInMemTbStructFields]
  dsimp only [lookupStructFieldFacts]
  rw [good]
  cases kw <;> cases vw <;> rfl

-- Both assembling the struct and returning it reborrow the page. The
-- source tag must be active in the heap at that particular step.
theorem borrowRecord (page : WriterSlice.PageBacking bs s) (valid : Valid s.mem x)
    (active : (x.path 1).active t) (st : StateTb) (same : st.mem = s.mem)
    (kw vw : Option Nat) (n : Nat) (kt vt : TbTagVal) :
    ∃ y, tbReborrowVal (x.apply st) none .default_ false ty_4
        (record bs kw vw n) (recordTag t kt vt) {} none [] [] =
        .ok (y.apply st, recordTag x.next kt vt) ∧
      Valid s.mem y ∧ Preserves x y ∧ (y.path 1).reader x.next := by
  have room : base.offsetBytes.toNat + (UInt64.ofNat bs.length).toNat * 1 ≤
      bs.length := by
    rw [toNat_uint64_ofNat_lt (Nat.lt_trans page.small (by decide)),
      Nat.mul_one]
    exact Nat.le_of_eq (Nat.zero_add _)
  let ⟨y, step, ok, more, fresh⟩ :=
    WriterHeap.borrow (ptr := base) rules (same.symm ▸ valid)
      (same.symm ▸ page.pageAlloc) active rfl room
  refine ⟨y, ?_, same ▸ ok, more, fresh⟩
  change tbReborrowValCore [] [] none .default_ false (view bs)
    (x.apply st) refBytes (tag t) {} none = .ok (y.apply st, tag x.next) at step
  change (match tbReborrowStructFields [] [] none .default_ false _ 0
      [view bs, width kw, width vw, word n] (x.apply st)
      [refBytes, opt, opt, usize] [tag t, kt, vt, .none] with
    | .error k => Except.error k
    | .ok (out, ts) => .ok (out, TbTagVal.seq ts)) = _
  rw [tbReborrowStructFields]
  dsimp only [lookupStructFieldFacts, List.headD]
  rw [step]
  cases kw <;> cases vw <;> rfl

private abbrev actual (bs : Bytes) (kw vw : Option Nat) (n : Nat) :=
  [(refBytes, view bs), (opt, width kw), (opt, width vw), (usize, word n)]

private theorem pack {st out : StateTb} {ls ls' : Slots}
    {ts ts' : TbTrace.Tags} {args : List Operand}
    (typed : checkValV2 (record bs kw vw n) ty_4 = true)
    (valid : refsValidInMemTb st.mem ty_4 (record bs kw vw n)
      {} none [] [] = .ok ())
    (retag : tbReborrowVal st none .default_ false ty_4 (record bs kw vw n)
      (recordTag t kt vt) {} none [] [] = .ok (out, recordTag u kt vt))
    (ops : evalArgOperandsTb body_2.locals ls ts st args =
      .ok (actual bs kw vw n, [tag t, kt, vt, .none], ls', ts', st)) :
    evalRvalueTb {} (some 0) body_2.locals ls ts st ty_4
        (.aggregateStruct ty_4 args) [] =
      .ok (record bs kw vw n, recordTag u kt vt, ls', ts', out) := by
  have fields : checkValV2List (argValues (actual bs kw vw n))
      [refBytes, opt, opt, usize] = true := typed
  have step : tbValidateAndRetagAggregate st ty_4
      (.tuple (argValues (actual bs kw vw n))) (recordTag t kt vt)
      {} none [] [] = .ok (recordTag u kt vt, out) := by
    change tbValidateAndRetagAggregate st ty_4 (record bs kw vw n)
      _ {} none [] [] = _
    unfold tbValidateAndRetagAggregate
    rw [valid, retag]
    rfl
  simp only [evalRvalueTb, ops, lookupLocalFacts, lookupPointeeSize,
    fields, recordTag, step]
  rfl

-- The temporaries with storage annotations are dead again at return.
-- All other locals except the return slot retain their entry values.
noncomputable abbrev slots (bs : Bytes) (kw vw : Option Nat) (n : Nat) :=
  (initLocalsLoop body_2 [view bs, width kw, width vw] 0 body_2.locals).set 0
    (slot (record bs kw vw n))

abbrev tagsWith (t u : Nat) (kt vt : TbTagVal) : TbTrace.Tags :=
  [recordTag u kt vt, tag t, kt, vt] ++ List.replicate 39 .none

-- The caller can discharge this concrete frame with the usual return rule.
theorem resume (next : SharedReturn.AtReturn (api root) tbProgramMeta post
    s stack (loans x) 2 body_2 (record bs kw vw n) (recordTag u kt vt)) :
    Runs (api root) tbProgramMeta post (atFrame s stack x 2 10 18
      (slots bs kw vw n) (tagsWith t u kt vt)) :=
  next 10 18 _ _ _ rfl rfl rfl rfl rfl rfl (fun _ => rfl)

/-- Execute `LeafAccessor::new` up to its return instruction. The continuation
gets the reader tag that packing the aggregate created. The return instruction
will reborrow the page through that tag. -/
theorem runWithTags (kt vt : TbTagVal) (valid : Valid s.mem x)
    (active : (x.path 1).active t) (page : WriterSlice.PageBacking bs s)
    (key : fits kw) (value : fits vw) (field : Fields.WordAt bs 2 2 n)
    (next : ∀ y u, Valid s.mem y → Preserves x y → (y.path 1).reader u →
      Runs (api root) tbProgramMeta post (atFrame s stack y 2 10 18
        (slots bs kw vw n) (tagsWith t u kt vt))) :
    Runs (api root) tbProgramMeta post (first s stack x 2 body_2
      [view bs, width kw, width vw] [tag t, kt, vt]) := by
  -- The captured debug flag is false. The release path reaches the
  -- first page reborrow without testing the leaf discriminator.
  have whole := Nat.le_of_eq (Nat.zero_add bs.length)
  refine steps 3 rfl ?_
  dsimp only [advance, jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [advance, jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [advance, jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [advance, jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (WriterSlice.refDeref page valid active whole rfl rfl rfl)
    rfl rfl rfl ?_
  intro y vy xy full
  refine steps 2 rfl ?_
  dsimp only [advance, jump, WriterHeap.Heap.apply]
  refine WriterSlice.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (WriterSlice.sliceIndexRange (l := 2) (r := 4) page vy full
      (by decide) field.bound) rfl ?_
  intro z part vz yz rangeTag
  refine ⟨_, _, rfl, ?_⟩
  refine WriterSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (WriterSlice.refDeref page vz rangeTag field.bound rfl rfl rfl)
    rfl rfl rfl ?_
  intro w validW zw bytes
  refine steps 2 rfl ?_
  dsimp only [advance, jump, WriterHeap.Heap.apply]
  refine WriterSteps.call (x := w) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl
    (WriterSlice.copyWord page validW bytes field (by decide) _)
    (SharedArray.result_ok 2 n) rfl ?_
  intro q vq wq
  have kept := (xy.trans yz).trans (zw.trans wq)

  refine steps 1 rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.unwrapWord _ _ 2 n) rfl (SharedArray.array_ok 2 n) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.intFromLeBytes _ _ .i16 field.fits) rfl
    (SharedArray.int_ok .i16 field.fits) rfl ?_
  have count := word_ok (Nat.lt_trans field.fits (by decide))
  refine steps 1 rfl ?_
  dsimp only [advance, jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (cast_u16 field.fits rfl)
    count rfl rfl ?_

  -- The stored reference spans the original page. Reborrow through the
  -- parameter again, independently of the two-byte slice used for n.
  refine steps 3 rfl ?_
  refine WriterSteps.read (x := q) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (WriterSlice.refDeref page vq (kept.keep active) whole rfl rfl rfl)
    rfl rfl rfl ?_
  intro r vr qr pageTag
  refine steps 1 rfl ?_
  dsimp only [advance, jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl (width_ok key) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl (width_ok value) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    count rfl rfl ?_

  let args := [view bs, width kw, width vw]
  let ls := (initLocalsLoop body_2 args 0 body_2.locals).take 28 ++
    [slot (word n)] ++ List.replicate 7 .dead ++
    [slot (view bs), slot (width kw), slot (width vw), slot (word n),
      .immediate none, .immediate none, .immediate none]
  let ts : TbTrace.Tags := [.none, tag t, kt, vt] ++ List.replicate 32 .none ++
    [tag q.next, kt, vt, .none, .none, .none, .none]
  let st := { s with frames := stack.frame 2 10 12 ls ts :: stack.rest }
  change Runs (api root) tbProgramMeta post (r.apply st)
  let ⟨out, retag, ok, ro, fresh⟩ :=
    borrowRecord page vr pageTag st rfl kw vw n kt vt
  have typed := recordTyped key value field
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (pack typed (recordValid (s := s) page) retag rfl) typed rfl rfl ?_
  refine steps 3 rfl ?_
  dsimp only [advance, jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  exact next out r.next ok (kept.trans (qr.trans ro)) fresh

end EditAccessor

namespace EditInvoke
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditMir EditInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open EditContext EditState
open WriterEntry (byte slice)
open SharedCall (dispatch)
open Anneal.InitLemmas
open EditWidth (widthTag)

variable {d : Data} {s u : StateTb} {x : Heap} {t n root : Nat}
  {post : TerminalOut → Prop} {f : FrameTb} {rest : List FrameTb}
  {parent : Body} {bb : BasicBlock} {dst target : Nat} {args : List Operand}
  {aa : UnwindAction} {old : Option Val} {xs : Slots} {ts : TbTrace.Tags}

abbrev inputs (d : Data) :=
  [(slice .shared, view d.page), (opt, width d.kw), (opt, width d.vw)]

abbrev tags (d : Data) (t : Nat) :=
  [tag t, widthTag d.kw, widthTag d.vw]

private theorem check (h : Ready d s) :
    checkArgsMatchV2 (argValues (inputs d)) (argTypes (inputs d)) = true := by
  have key := width_ok h.stored.keyFit
  have value := width_ok h.stored.valueFit
  change (true && (checkValV2 (width d.kw) opt &&
    (checkValV2 (width d.vw) opt && true))) = true
  rw [key, value]
  rfl

private theorem refs (h : Backing d s) :
    entryRefsValidTb {} s.mem 1 (argTypes (inputs d)) (argValues (inputs d))
      [] = true := by
  have good : refsValidInMemTb s.mem (slice .shared)
      (view d.page) (lookupLocalFacts 1 []) (lookupPointeeSize 1 []) [] [] =
      .ok () :=
    WriterBytes.sliceRef h.page (fun _ => rfl)
      (Nat.le_of_eq (Nat.zero_add _)) h.stored.small
  dsimp only [entryRefsValidTb, tbRefsValidList, argTypes, argValues, inputs]
  rw [good]
  cases d.kw <;> cases d.vw <;> rfl

private theorem retag (h : Backing d s) (valid : Valid s.mem x)
    (known : (x.path 1).active t) (st : StateTb) (mem : st.mem = s.mem) :
    ∃ y, Valid s.mem y ∧ Active x y 1 ∧
      tbRetagParamsLoop {} ((beginHeap x).apply st) (some x.frame) 1
        (argTypes (inputs d)) (argValues (inputs d)) (tags d t) [] =
          .ok (y.apply st, tags d x.next) := by
  have room : base.offsetBytes.toNat + (UInt64.ofNat d.page.length).toNat * 1 ≤
      d.page.length := by
    rw [toNat_uint64_ofNat_lt (Nat.lt_trans h.stored.small (by decide)),
      Nat.mul_one]
    exact Nat.le_of_eq (Nat.zero_add _)
  let ⟨y, step, ok, active⟩ := WriterHeap.protect (s := st)
    (mem.symm ▸ valid) (mem.symm ▸ h.pageAlloc) known rfl room true
  have tagged : tbReborrowVal ((beginHeap x).apply st) (some x.frame)
      .fnEntry true (slice .shared) (view d.page) (tag t) {} none [] [] =
        .ok (y.apply st, tag x.next) := step
  refine ⟨y, mem ▸ ok, active, ?_⟩
  dsimp only [inputs, argTypes, argValues, tags]
  rw [tbRetagParamsLoop]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  rw [tagged]
  rfl

abbrev val (d : Data) (n : Nat) :=
  EditAccessor.record d.page d.kw d.vw n

abbrev tv (d : Data) (t : Nat) :=
  EditAccessor.recordTag t (widthTag d.kw) (widthTag d.vw)

private theorem returned (h : Backing d s) (n : Nat) :
    entryRefsValidTb {} s.mem 0 [ty_4] [val d n] [] = true ∧
    spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 0 [ty_4]
      [val d n] []) = true ∧
    tbReturnOwnedTreeOk [] s.mem ty_4 (val d n) = true := by
  have page : WriterSlice.PageBacking d.page s := ⟨h.page, h.stored.small⟩
  have good : refsValidInMemTb s.mem ty_4 (val d n) (lookupLocalFacts 0 [])
      (lookupPointeeSize 0 []) [] [] = .ok () := EditAccessor.recordValid page
  dsimp only [entryRefsValidTb, tbRefsValidList]
  rw [good]
  dsimp only [val, EditAccessor.record]
  cases d.kw <;> cases d.vw <;> exact ⟨rfl, rfl, rfl⟩

-- The constructor borrows the page on entry and again on return.
-- Keep the last reference in the accessor when resuming the caller.
theorem invoke (h : Backing d s) (valid : Valid s.mem x)
    (active : (x.path 1).active t) (field : Fields.WordAt d.page 2 2 n)
    (head : u.frames = f :: rest)
    (same : x.apply {s with frames := u.frames} = u)
    (body : activeFrameBody (api root) f.frame = some parent)
    (block : Trusted.MirSemantics.getElem? parent.basicBlocks
      f.frame.blockIdx = some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .call 2 args ⟨dst, []⟩ (some target) aa)
    (unwind : callUnwindAllowedV2 program.panicStrategy aa = true)
    (place : (!moveDefinitelyDisjoint args ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? parent.locals dst = some ty_4)
    (pending : f.pending = none)
    (operands : evalArgOperandsTb parent.locals f.frame.locals f.localTags
      u args = .ok (inputs d, tags d t, xs, ts, u))
    (out : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (next : ∀ z r, Valid s.mem z → Preserves x z → (z.path 1).reader r →
      ∃ ys us, put dst xs ts (val d n) (tv d r) = some (ys, us) ∧
        Runs (api root) tbProgramMeta post
          (jump f rest (z.apply s) target ys us)) :
    Runs (api root) tbProgramMeta post u := by
  let st := x.apply {s with frames := f :: rest}
  have shape : st = u := by rw [head] at same; exact same
  rw [← shape] at operands ⊢
  let ⟨y, ok, protectedPage, retagged⟩ := retag h valid active st rfl
  have owned : ownedTreeOkWithVTablesV2 [] s.mem (argTypes (inputs d))
      (argValues (inputs d)) = true := by
    dsimp only [inputs, argTypes, argValues]
    cases d.kw <;> cases d.vw <;> rfl
  have spans : spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 1
      (argTypes (inputs d)) (argValues (inputs d)) []) = true := by
    dsimp only [inputs, argTypes, argValues]
    cases d.kw <;> cases d.vw <;> rfl
  have okRefs := refs h
  have entered := dispatch (s := st) (prog := api root) (mi := tbProgramMeta)
    (x := loans x) (y := loans y) (callee := body_2)
    rfl rfl body block last term unwind place dest rfl rfl rfl rfl rfl rfl
    rfl rfl operands out rfl rfl rfl (check h.toReady) okRefs owned spans
    (beginFrame valid).1 retagged
  let caller := { f with
    frame := { f.frame with locals := xs }, localTags := ts }
  have body' : activeFrameBody (api root) caller.frame = some parent := body
  have page : WriterSlice.PageBacking d.page s := ⟨h.page, h.stored.small⟩
  refine .step entered ?_
  refine EditAccessor.runWithTags (s := s) (widthTag d.kw) (widthTag d.vw)
    ok (.inr protectedPage.tagged) page h.stored.keyFit h.stored.valueFit
    field ?_
  intro w r vw yw reader
  let ⟨tree, exit, validZ, kept⟩ :=
    releaseCall valid vw (protectedPage.extend yw)
  let z := {w with tree}
  have typed := EditAccessor.recordTyped h.stored.keyFit h.stored.valueFit field
  let ⟨good, separate, own⟩ := returned h n
  refine EditAccessor.resume ?_
  refine SharedReturn.transfer (x := loans x) (caller := caller) rfl
    rfl rfl rfl typed good separate own body' block last term pending dest ?_
  refine ⟨loans z, exit, rfl, rfl, ?_⟩
  intro st mem
  let ⟨q, step, vq, zq, shared⟩ :=
    EditAccessor.borrowRecord page validZ (.inr reader) st mem d.kw d.vw n
      (widthTag d.kw) (widthTag d.vw)
  let ⟨ys, us, saved, cont⟩ := next q z.next vq (kept.trans zq) shared
  exact ⟨loans q, tv d z.next, ys, us, step, saved, cont⟩

end EditInvoke
