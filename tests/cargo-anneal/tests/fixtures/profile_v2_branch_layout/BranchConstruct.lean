-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchStart
import BranchBorrow
import BranchMemory
import ReaderSlices

namespace BranchConstruct
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open BranchContext BranchMir BranchInput SharedHeap SharedFrame
open SharedUse SharedArith SharedRules SharedGet PageInput

open BranchEntry (widthTag)

variable {d : Data} {s : StateTb} {x : Loans} {t : Nat}

theorem recordValid (h : Backing d s 2) :
    refsValidInMemTb s.mem ty_2 (record d.keys.length d.c.keyWidth)
      {} none [] [] = .ok () := by
  change refsValidInMemTbStructFields [] [] s.mem _ 0
    [.ptr wrapper, word d.keys.length, width d.c.keyWidth]
    [.ref .shared ty_0, usize, opt] = _
  rw [refsValidInMemTbStructFields]
  dsimp only [lookupStructFieldFacts, refsValidInMemTbCore]
  rw [h.ref]
  cases d.c.keyWidth <;> rfl

private theorem bound (h : Backing d s 2) :
    d.keys.length < 18446744073709551616 :=
  Nat.lt_trans h.fields.header.count.fits (by decide)

theorem recordTyped (h : Backing d s 2) (hw : fits d.c.keyWidth) :
    checkValV2 (record d.keys.length d.c.keyWidth) ty_2 = true := by
  change (true && (checkValV2 (word d.keys.length) usize &&
    (checkValV2 (width d.c.keyWidth) opt && true))) = true
  rw [word_ok (bound h), width_ok hw]
  rfl

theorem borrowRecord (h : Backing d s 2) (valid : Valid s.mem x)
    (known : x.known 2 t) (st : StateTb) (same : st.mem = s.mem) :
    ∃ y : Loans, tbReborrowVal (x.apply st) none .default_ false ty_2
        (record d.keys.length d.c.keyWidth)
        (.seq [tag t, .none, widthTag d.c.keyWidth]) {} none [] [] =
        .ok (y.apply st, .seq [tag x.next, .none, widthTag d.c.keyWidth]) ∧
      Valid s.mem y ∧ Extends x y ∧ y.known 2 x.next := by
  let ⟨y, step, ok, more, fresh⟩ := SharedUse.borrow (p := wrapper)
    (len := 16) shared (same.symm ▸ valid) (same.symm ▸ h.wrapped) known rfl
    (by decide)
  refine ⟨y, ?_, same ▸ ok, more, fresh⟩
  change tbReborrowValCore [] [] none .default_ false (.ptr wrapper)
    (x.apply st) (.ref .shared ty_0) (tag t) {} none =
      .ok (y.apply st, tag x.next) at step
  change (match tbReborrowStructFields [] [] none .default_ false _ 0
      [.ptr wrapper, word d.keys.length, width d.c.keyWidth] (x.apply st)
      [.ref .shared ty_0, usize, opt] [tag t, .none, widthTag d.c.keyWidth] with
    | .error k => Except.error k
    | .ok (u, ts) => .ok (u, TbTagVal.seq ts)) = _
  rw [tbReborrowStructFields]
  dsimp only [lookupStructFieldFacts, List.headD]
  rw [step]
  cases d.c.keyWidth <;> rfl

private abbrev actual (n : Nat) (w : Option Nat) : List (MirTy × Val) :=
  [(.ref .shared ty_0, .ptr wrapper), (usize, word n), (opt, width w)]

private theorem pack {st out : StateTb} {ls ls' : Slots} {ts ts' : TbTrace.Tags}
    {args : List Operand} {n a : Nat} {w : Option Nat}
    (typed : checkValV2 (record n w) ty_2 = true)
    (valid : refsValidInMemTb st.mem ty_2 (record n w) {} none [] [] = .ok ())
    (retag : tbReborrowVal st none .default_ false ty_2 (record n w)
      (.seq [tag t, .none, widthTag w]) {} none [] [] =
        .ok (out, .seq [tag a, .none, widthTag w]))
    (ops : evalArgOperandsTb body_4.locals ls ts st args =
      .ok (actual n w, [tag t, .none, widthTag w], ls', ts', st)) :
    evalRvalueTb {} (some 0) body_4.locals ls ts st ty_2
        (.aggregateStruct ty_2 args) [] =
      .ok (record n w, .seq [tag a, .none, widthTag w], ls', ts', out) := by
  have fields : checkValV2List (argValues (actual n w))
      [.ref .shared ty_0, usize, opt] = true := typed
  have step : tbValidateAndRetagAggregate st ty_2 (.tuple (argValues
      (actual n w))) (.seq [tag t, .none, widthTag w]) {} none [] [] =
      .ok (.seq [tag a, .none, widthTag w], out) := by
    change tbValidateAndRetagAggregate st ty_2 (record n w) _ {} none [] [] = _
    unfold tbValidateAndRetagAggregate
    rw [valid, retag]
    rfl
  simp only [evalRvalueTb, ops, lookupLocalFacts, lookupPointeeSize,
    fields, step]
  rfl

private theorem headerRange (h : Backing d s 2) (valid : Valid s.mem x)
    (known : x.known 1 t) :
    ReaderSlices.Tagged x s.mem 34 (.sliceIndexRange .shared byte)
      [(refBytes, view d.page), (.range usize, .range 2 4)]
      [tag t, .none] refBytes (slice 2 4) tag := by
  intro st e
  rw [← e]
  exact sliceIndexRange (l := 2) (r := 4) shared _ (e.symm ▸ valid)
    (e.symm ▸ h.found) known (e.trans h.mem) h.page rfl h.small
    (by decide) h.fields.header.count.bound

variable {stack : Stack} {post : TerminalOut → Prop}

theorem run (h : Backing d s 2) (hw : PageInput.fits d.c.keyWidth)
    (valid : Valid s.mem x) (page : x.known 1 2) (wrapper : x.known 2 t)
    (next : ∀ y a, Valid s.mem y → Extends x y → y.known 2 a →
      Resume (entryProgForBody program 4) tbProgramMeta post s stack y 4 body_4
        (record d.keys.length d.c.keyWidth)
        (.seq [tag a, .none, widthTag d.c.keyWidth])) :
    Runs (entryProgForBody program 4) tbProgramMeta post
      (first s stack x 4 body_4 [.ptr BranchInput.wrapper, width d.c.keyWidth]
        [tag t, widthTag d.c.keyWidth]) := by
  -- The captured debug assertion tests a constant false flag. The first
  -- wrapper reborrow is the argument to BorrowedPage::memory in block 7.
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchBorrow.wrapRef h valid wrapper rfl rfl rfl) rfl rfl rfl ?_
  intro y vy xy fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine BranchMemory.invoke h vy (xy.keep _ _ page) fresh
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro z a vz yz whole
  refine ⟨_, _, rfl, ?_⟩
  refine SharedSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref shared vz h.find whole h.small
      (Nat.le_of_eq (Nat.zero_add _)) rfl rfl rfl) rfl rfl rfl ?_
  intro w vw zw full
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine ReaderSlices.call (x := w) (m := s.mem) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (headerRange h vw full) rfl ?_
  intro u b vu wu part
  refine ⟨_, _, rfl, ?_⟩
  have count := h.fields.header.count
  refine SharedSteps.read (x := u) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref shared vu h.find part h.small
      count.bound rfl rfl rfl) rfl rfl rfl ?_
  intro v vv uv bytes
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.call (x := v) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.copyWord vv h.found bytes h.find h.small count (by decide) _)
    (SharedArray.result_ok 2 d.keys.length) rfl ?_
  intro q vq extend
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have more := ((xy.trans yz).trans (zw.trans wu)).trans (uv.trans extend)
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.unwrapWord _ _ 2 d.keys.length) rfl
    (SharedArray.array_ok 2 d.keys.length) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.intFromLeBytes _ _ .i16 count.fits) rfl
    (SharedArray.int_ok .i16 count.fits) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have ok := word_ok (bound h)
  refine TbTrace.assign rfl rfl rfl rfl rfl (cast_u16 count.fits rfl)
    ok rfl rfl ?_

  -- Reading the count preserves the original wrapper tag. Use it again
  -- for the wrapper reference stored in the accessor.
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := q) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchBorrow.wrapRef h vq (more.keep _ _ wrapper) rfl rfl rfl)
    rfl rfl rfl ?_
  intro r vr qr pageRef
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl ok rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl (width_ok hw) rfl rfl ?_

  -- Locals 39 to 41 hold the fields in declaration order. Packing the
  -- struct reborrows the wrapper once more before the return instruction.
  let ptr := Val.ptr BranchInput.wrapper
  let key := width d.c.keyWidth
  let cached := slot (word d.keys.length)
  let ls := (initLocalsLoop body_4 [ptr, key] 0 body_4.locals).take 29 ++
    [cached] ++ List.replicate 9 .dead ++
    [slot ptr, cached, slot key, .immediate none, .immediate none,
      .immediate none]
  let wt := widthTag d.c.keyWidth
  let ts : TbTrace.Tags := [.none, tag t, wt] ++ List.replicate 36 .none ++
    [tag q.next, .none, wt, .none, .none, .none]
  let st := { s with frames := stack.frame 4 12 11 ls ts :: stack.rest }
  change Runs (entryProgForBody program 4) tbProgramMeta post (r.apply st)
  let ⟨out, retag, good, ro, added⟩ := borrowRecord h vr pageRef st rfl
  have typed := recordTyped h hw
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (pack typed (recordValid (s := s) h) retag rfl) typed rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact next out r.next good (more.trans (qr.trans ro)) added
    out good (.refl _) 12 16 _ _ _ rfl rfl rfl rfl rfl rfl (fun _ => rfl)

end BranchConstruct
