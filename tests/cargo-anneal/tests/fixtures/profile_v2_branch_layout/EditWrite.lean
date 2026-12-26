-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditState
import WriterIndex
import WriterCopy

namespace EditState
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditInput LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open EditContext
open WriterEntry (byte slice)
open SharedEntry (seed)

structure Owner (x : Heap) (t : Nat) : Prop where
  exclusive : Exclusive x 1 t
  above : 2 ≤ t

variable {d : Data} {e : Sources} {page : Bytes} {locals : List Allocation}
  {s st : StateTb} {x y : Heap} {t : Nat}

theorem Saved.owner (saved : Saved e x) : Owner x 2 :=
  ⟨saved.pageExclusive, Nat.le_refl _⟩

theorem Owner.extend (h : Owner x t) (g : Preserves x y) : Owner y t :=
  ⟨g.exclusive h.exclusive, h.above⟩

-- An indexed borrow may retire every later page alias. The other
-- allocations, the root writer, and the frame are unchanged.
theorem Saved.keepPage (h : Saved e x) (le : 2 ≤ t)
    (g : Preserves (x.trim 1 t) (y.trim 1 t)) : Saved e y := by
  refine ⟨g.stack.trans h.frames, ?_, ?_, ?_⟩
  · have same := g.tip 2
    rw [trim_away _ (show 1 ≠ 2 by decide),
      trim_away _ (show 1 ≠ 2 by decide)] at same
    exact same.trans h.builder
  · have keep := g.writer 1 2
    rw [trim_at, trim_at] at keep
    exact (keep ⟨h.pageRoot, le⟩).1
  · intro i lo hi
    have ne : 1 ≠ i := Nat.ne_of_lt (Nat.lt_trans (by decide) lo)
    have keep := g.reader i (lastId e + (i - 1))
    rw [trim_away _ ne, trim_away _ ne] at keep
    exact keep (h.shared i lo hi)

theorem Running.keepPage (h : Running d e page s x locals)
    (le : 2 ≤ t) (ok : Valid s.mem y)
    (g : Preserves (x.trim 1 t) (y.trim 1 t)) :
    Running d e page s y locals :=
  { h with
    toSaved := h.toSaved.keepPage le g
    valid := ok
    fresh := fun i hi => g.fresh i (h.fresh i hi) }

theorem Running.loan (h : Running d e page s x locals) (owner : Owner x t)
    (ok : Valid s.mem y) (new : Fork (x.trim 1 t) y 1 .mutable none) :
    Running d e page s y locals ∧ Owner y x.next := by
  have path : y.path 1 = ((x.path 1).cut t).push x.next := by
    rw [new.here, trim_at]
    rfl
  have away (i : Nat) (ne : 1 ≠ i) : y.path i = x.path i := by
    rw [new.away ne, trim_away _ ne]
  have saved : Saved e y := by
    refine ⟨new.stack.trans h.frames, ?_, ?_, ?_⟩
    · rw [away 2 (by decide)]
      exact h.builder
    · rw [path]
      exact .inl ⟨h.pageRoot, owner.above⟩
    · intro i lo hi
      rw [away i (Nat.ne_of_lt (Nat.lt_trans (by decide) lo))]
      exact h.shared i lo hi
  let ⟨_, shape⟩ := ok.shape h.pageAlloc
  have tip : (y.path 1).tip = x.next := by rw [path]; rfl
  refine ⟨{ h with
      toSaved := saved
      valid := ok
      fresh := fun j hj => new.fresh j (h.fresh j hj) },
    ⟨tip ▸ shape.tip, fun u lock => False.elim
      (saved.unlocked (.inl rfl) u lock)⟩, tip ▸ shape.last 2 saved.pageRoot⟩

variable {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
  {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock}
  {i dst k n : Nat} {xs ys : Slots} {ts us : TbTrace.Tags}

abbrev part (k n : Nat) :=
  Val.slicePtr ⟨some 1, UInt64.ofNat k, .isize⟩ (UInt64.ofNat n)

theorem Running.small (h : Running d e page s x locals) :
    page.length < 9223372036854775808 := by
  rw [h.length]
  exact h.stored.small

-- The same reference operation borrows the whole page, and then
-- reborrows the range chosen by sliceIndexRange.
theorem Running.reborrow (h : Running d e page s x locals)
    (owner : Owner x t) (bound : k + n ≤ page.length)
    (same : x.apply st = st) (mem : st.mem = s.mem)
    (head : st.frames = f :: rest) (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨dst, []⟩ (.ref .mut ⟨i, [.deref]⟩)))
    (dest : placeStaticTyV2 b.locals ⟨dst, []⟩ = some (slice .mut))
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (ty : Trusted.MirSemantics.getElem? b.locals i = some (slice .mut))
    (val : Trusted.MirSemantics.getElem? f.frame.locals i =
      some (slot (part k n)))
    (tv : Trusted.MirSemantics.getElem? f.localTags i = some (tag t))
    (saved : put dst f.frame.locals f.localTags (part k n) (tag x.next) =
      some (ys, us))
    (next : ∀ y, Running d e page s y locals → Owner y x.next →
      (∀ i, 1 ≠ i → y.path i = x.path i) →
      Runs p mi post (advance f rest (y.apply st) ys us)) :
    Runs p mi post st := by
  let ptr : PtrVal := ⟨some 1, UInt64.ofNat k, .isize⟩
  have small := Nat.lt_trans (Nat.lt_of_le_of_lt bound h.small)
    (show 9223372036854775808 < 18446744073709551616 by decide)
  have room : ptr.offsetBytes.toNat + (UInt64.ofNat n).toNat * 1 ≤
      page.length := by
    dsimp only [ptr]
    rw [Nat.mul_one,
      toNat_uint64_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_add_right k n) small),
      toNat_uint64_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n k) small)]
    exact bound
  let ⟨y, step, ok, forked⟩ :=
    WriterHeap.loan (s := st) (frame := none) (mode := .default_)
      rules (mem.symm ▸ h.valid) (mem.symm ▸ h.pageAlloc) owner.exclusive
      (mem.symm ▸ WriterEntry.writable h.backing rfl) rfl room false rfl rfl rfl
  have retag : tbReborrowVal (x.apply st) none .default_ false (slice .mut)
      (part k n) (tag t) {} none [] = .ok (y.apply st, tag x.next) := step
  have good : refValidInMemTb (x.apply st).mem .mut (.slice byte)
      (part k n) {} none [] = .ok () := by
    rw [show (x.apply st).mem = s.mem from mem]
    exact WriterBytes.sliceRef (req := .mut) h.backing (fun _ => rfl)
      bound h.small
  have rhs : evalRvalueTb {} (some dst) b.locals f.frame.locals f.localTags
      (x.apply st) (slice .mut) (.ref .mut ⟨i, [.deref]⟩) [] =
      .ok (part k n, tag x.next, f.frame.locals, f.localTags, y.apply st) := by
    dsimp only [evalRvalueTb, evalRefRvalueTb, lookupLocalFacts, lookupPointeeSize]
    rw [ty, val, tv]
    dsimp only [slot, readSlotValTb, Option.getD]
    rw [good, retag]
    rfl
  let ⟨live, owned⟩ := h.loan owner (mem ▸ ok) forked
  rw [same, ← tm, ← vt] at rhs
  exact TbTrace.assign head body block stmt dest rhs rfl saved rfl
    (next y live owned fun i ne =>
      (forked.away ne).trans (trim_away _ ne t))

variable {target : Nat} {av : List Operand} {aa : UnwindAction}
  {old : Option Val}

abbrev indexArgs (page : Bytes) (k n : Nat) :=
  [(slice .mut, view page),
   (.range usize, Val.range (UInt64.ofNat k) (UInt64.ofNat (k + n)))]

theorem Running.index {us : Nat → TbTrace.Tags} (h : Running d e page s x locals)
    (owner : Owner x t) (bound : k + n ≤ page.length)
    (same : x.apply st = st) (mem : st.mem = s.mem)
    (head : st.frames = f :: rest) (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (endBlock : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .coreCall (.sliceIndexRange .mut byte)
      av ⟨dst, []⟩ (some target) aa)
    (admitted : coreCallOperandsAdmittedV2 f.frame.locals
      (.sliceIndexRange .mut byte) av ⟨dst, []⟩ = true)
    (place : (!moveDefinitelyDisjoint av ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals av ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? b.locals dst = some (slice .mut))
    (actual : evalArgOperandsTb b.locals f.frame.locals f.localTags st av =
      .ok (indexArgs d.page k n, [tag t, .none], xs, ts, st))
    (live : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (recv : tbCoreRecvFacts {} av (indexArgs d.page k n) = .ok {})
    (saved : ∀ u, put dst xs ts (part k n) (tag u) =
      some (ys, us u))
    (next : ∀ y u, Running d e page s y locals → Owner y u →
      Preserves (x.trim 1 t) (y.trim 1 t) →
      Runs p mi post (jump f rest (y.apply st) target ys (us u))) :
    Runs p mi post st := by
  have sliceOk := h.backing
  rw [← mem] at sliceOk
  let ⟨y, u, call, ok, loan, kept, le⟩ := WriterIndex.sliceIndexRange dst
    (mem.symm ▸ h.valid) owner.exclusive sliceOk bound h.small
  have argEq : view page = view d.page := by unfold view; rw [h.length]
  rw [same, argEq, ← tm, ← vt] at call
  rw [← tm] at recv
  exact TbTrace.core head body block endBlock term admitted place dest actual
    live recv call rfl rfl (saved u) (next y u
      (h.keepPage owner.above (mem ▸ ok) kept)
      ⟨loan, Nat.le_trans owner.above le⟩ kept)

end EditState

namespace EditState
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditInput LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open EditContext
open WriterEntry (byte slice)
open SharedEntry (seed)

variable {d : Data} {e : Sources} {page data : Bytes} {s st : StateTb}
  {x : Heap} {t : Nat} {locals : List Allocation}

private theorem clearAux (tags : List MemPtrTag) (off len : Nat)
    (ok : ∀ p, p ∈ tags → 1 < p.allocId) :
    tbClearMemTagsRange 1 off len tags = tags := by
  induction tags with
  | nil => rfl
  | cons p tags ih =>
    have ne := SharedBorrow.beq_false (Nat.ne_of_gt (ok p (.head _)))
    unfold tbClearMemTagsRange at ih ⊢
    rw [List.filter_cons, ne, ih (fun p mem => ok p (.tail _ mem))]
    rfl

theorem Tagged.clear (h : Tagged s) (off len : Nat) :
    tbClearMemTagsRange 1 off len s.memTags = s.memTags :=
  clearAux _ _ _ (fun p mem => (h.below p mem).1)

noncomputable abbrev update (s : StateTb) (page : Bytes) :=
  {s with mem := WriterBytes.update s.mem page}

theorem Running.updatePage {newPage : Bytes} {y : Heap}
    (h : Running d e page s x locals) (le : 2 ≤ t)
    (len : newPage.length = page.length)
    (ok : Valid (WriterBytes.update s.mem newPage) y)
    (g : Preserves (x.trim 1 t) (y.trim 1 t)) :
    Running d e newPage (update s newPage) y locals := by
  refine ⟨⟨h.caller, ?_⟩, h.toSaved.keepPage le g, h.stored, len.trans h.length,
    ⟨h.tags.page, h.tags.below⟩, h.next, ?_, fun i hi => g.fresh i (h.fresh i hi), ok⟩
  · let ⟨retired, dead, allocs⟩ := h.allocs
    refine ⟨retired, dead, ?_⟩
    dsimp only [update, WriterBytes.update]
    rw [allocs]
    rfl
  · intro i hi
    have large : 1 < i := Nat.lt_trans
      (show 1 < lastId e from by cases e <;> simp only [lastId] <;> decide)
      (Nat.lt_of_lt_of_le h.next hi)
    exact (WriterBytes.findOther (Nat.ne_of_gt large) s.mem newPage).trans
      (h.free i hi)

abbrev copyArgs (id k : Nat) (data : Bytes) :=
  [(slice .mut, part k data.length), (slice .shared, arg id data)]

variable {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
  {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock}
  {dst k id u align : Nat} {xs ys : Slots} {ts us : TbTrace.Tags} {target : Nat}
  {av : List Operand} {aa : UnwindAction} {old : Option Val} {mode : Mutability}

theorem Running.copy (h : Running d e page s x locals)
    (owner : Owner x t) (active : (x.path id).active u)
    (source : findAllocation id s.mem.allocations =
      some ⟨id, align, mode, storage data, true⟩)
    (ne : id ≠ 1) (bound : k + data.length ≤ page.length)
    (same : x.apply st = st) (mem : st.mem = s.mem) (tags : st.memTags = s.memTags)
    (head : st.frames = f :: rest) (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (endBlock : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .coreCall (.sliceCopyFromSlice byte)
      av ⟨dst, []⟩ (some target) aa)
    (admitted : coreCallOperandsAdmittedV2 f.frame.locals
      (.sliceCopyFromSlice byte) av ⟨dst, []⟩ = true)
    (place : (!moveDefinitelyDisjoint av ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals av ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? b.locals dst = some .unit)
    (actual : evalArgOperandsTb b.locals f.frame.locals f.localTags st av =
      .ok (copyArgs id k data, [tag t, tag u], xs, ts, st))
    (live : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (recv : tbCoreRecvFacts {} av (copyArgs id k data) = .ok {})
    (saved : put dst xs ts .unit .none = some (ys, us))
    (next : ∀ y, let page' := LeafBuild.write page k data
      Running d e page' (update s page') y locals →
      Preserves (x.trim 1 t) (y.trim 1 t) →
      Runs p mi post (jump f rest (y.apply (update st page')) target ys us)) :
    Runs p mi post st := by
  let page' := LeafBuild.write page k data
  have found := h.backing
  rw [← mem] at found source
  let ⟨y, call, ok, keep⟩ :=
    WriterCopy.copyFromSlice dst (mem.symm ▸ h.valid) owner.exclusive active
      source found ne bound h.small (tags ▸ h.tags.clear)
  have len : page'.length = page.length :=
    Anneal.MirSymExec.V2.listSplice_length bound
  rw [same, ← tm, ← vt] at call
  rw [← tm] at recv
  rw [mem] at ok
  exact TbTrace.core head body block endBlock term admitted place dest actual
    live recv call rfl rfl saved (next y (h.updatePage owner.above len ok keep)
      keep)

end EditState
