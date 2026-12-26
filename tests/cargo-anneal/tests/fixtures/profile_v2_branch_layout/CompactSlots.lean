-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CompactState
import SharedSubslice

namespace CompactCopy
open SharedHeap (Found)
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open Compact PageInput WriterHeap
open SharedUse (usize)
open WriterEntry (byte slice)

variable {a : Input} {s st : StateTb} {x : Heap} {t : Nat} {p : Program}
  {mi : TbProgramMeta} {post : TerminalOut → Prop} {f : FrameTb}
  {rest : List FrameTb} {b : Body} {bb : BasicBlock} {dst : Nat} {xs ys : Slots}
  {ts us : TbTrace.Tags}

-- Only tag 4 protects the page. Both cursor protectors belong to other
-- allocations, so cutting back to any writer at or above 4 preserves them.
private theorem pageExclusive (h : Running a a.page a.src a.dst s x)
    (writer : (x.path 1).writer t) (le : 4 ≤ t) : Exclusive x 1 t := by
  refine ⟨writer, ?_⟩
  intro u locked
  let ⟨frame, mem, pair⟩ := locked
  rw [h.frames] at mem
  rw [List.mem_singleton.mp mem] at pair
  simp [locks] at pair
  subst u
  exact ⟨h.pageRoot, le⟩

theorem Running.reborrow (h : Running a a.page a.src a.dst s x)
    (bound : Bounded a) (same : x.apply {s with frames := st.frames} = st)
    (head : st.frames = f :: rest) (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨dst, []⟩ (.ref .mut ⟨1, [.deref]⟩)))
    (dest : placeStaticTyV2 b.locals ⟨dst, []⟩ = some (slice .mut))
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (ty : Trusted.MirSemantics.getElem? b.locals 1 = some (slice .mut))
    (val : Trusted.MirSemantics.getElem? f.frame.locals 1 =
      some (slot (view a.page)))
    (tv : Trusted.MirSemantics.getElem? f.localTags 1 = some (tag 4))
    (saved : put dst f.frame.locals f.localTags (view a.page) (tag x.next) =
      some (ys, us))
    (next : ∀ y, Running a a.page a.src a.dst s y → Exclusive y 1 x.next →
      Runs p mi post (advance f rest (y.apply s) ys us)) :
    Runs p mi post st := by
  let start := {s with frames := st.frames}
  have found : Found s.mem 1 a.page.length :=
    ⟨_, (CountRoots.miriFindAllocation_eq 1 _).trans h.backing, rfl,
      List.length_map _⟩
  have room : base.offsetBytes.toNat + (UInt64.ofNat a.page.length).toNat * 1 ≤
      a.page.length := by
    rw [Nat.mul_one, toNat_uint64_ofNat_lt (Nat.lt_trans bound.small
      (show 2 ^ 63 < 18446744073709551616 by decide))]
    exact Nat.le_of_eq (Nat.zero_add _)
  let ⟨y, step, ok, loan⟩ :=
    WriterHeap.loan (s := start) (frame := none) (mode := .default_)
      rules h.valid found (pageExclusive h h.pageRoot (Nat.le_refl _))
      (WriterEntry.writable h.backing rfl) rfl room false rfl rfl rfl
  have retag : tbReborrowVal (x.apply start) none .default_ false (slice .mut)
      (view a.page) (tag 4) {} none [] = .ok (y.apply start, tag x.next) := step
  have good : refValidInMemTb (x.apply start).mem .mut (.slice byte)
      (view a.page) {} none [] = .ok () :=
    WriterBytes.sliceRef (req := .mut) h.backing (fun _ => rfl)
      (Nat.le_of_eq (Nat.zero_add a.page.length)) bound.small
  have rhs : evalRvalueTb {} (some dst) b.locals f.frame.locals f.localTags
      (x.apply start) (slice .mut) (.ref .mut ⟨1, [.deref]⟩) [] =
      .ok (view a.page, tag x.next, f.frame.locals, f.localTags,
        y.apply start) := by
    dsimp only [evalRvalueTb, evalRefRvalueTb, lookupLocalFacts,
      lookupPointeeSize]
    rw [ty, val, tv]
    dsimp only [slot, readSlotValTb, Option.getD]
    rw [good, retag]
    rfl
  have live : Running a a.page a.src a.dst s y := by
    refine { h with
      valid := ok, frames := loan.stack.trans h.frames
      pageRoot := ?_, source := ?_, dest := ?_ }
    · rw [loan.here, trim_at]
      exact .inl ⟨h.pageRoot, Nat.le_refl _⟩
    · rw [loan.away (show 1 ≠ 2 by decide)]
      exact h.source
    · rw [loan.away (show 1 ≠ 3 by decide)]
      exact h.dest
  let ⟨_, shape⟩ := ok.shape found
  have tip : (y.path 1).tip = x.next := by rw [loan.here]; rfl
  have owned : Exclusive y 1 x.next :=
    pageExclusive live (tip ▸ shape.tip) (tip ▸ shape.last 4 live.pageRoot)
  rw [same, ← tm, ← vt] at rhs
  exact TbTrace.assign head body block stmt dest rhs rfl saved rfl
    (next y live owned)

variable {target : Nat} {av : List Operand} {aa : UnwindAction}
  {old : Option Val}

theorem Running.copy (h : Running a a.page a.src a.dst s x)
    (bound : Bounded a) (owner : Exclusive x 1 t)
    (same : x.apply {s with frames := st.frames} = st)
    (head : st.frames = f :: rest) (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (endBlock : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .coreCall (.sliceCopyWithin byte)
      av ⟨dst, []⟩ (some target) aa)
    (admitted : coreCallOperandsAdmittedV2 f.frame.locals
      (.sliceCopyWithin byte) av ⟨dst, []⟩ = true)
    (place : (!moveDefinitelyDisjoint av ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals av ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? b.locals dst = some .unit)
    (actual : evalArgOperandsTb b.locals f.frame.locals f.localTags st av =
      .ok ([(slice .mut, view a.page),
            (.range usize, .range (UInt64.ofNat a.src) (UInt64.ofNat a.stop)),
            (usize, word a.dst)], [tag t, .none, .none], xs, ts, st))
    (live : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (recv : tbCoreRecvFacts {} av
      [(slice .mut, view a.page),
       (.range usize, .range (UInt64.ofNat a.src) (UInt64.ofNat a.stop)),
       (usize, word a.dst)] = .ok {})
    (saved : put dst xs ts .unit .none = some (ys, us))
    (next : ∀ y z, Running a (moved a) a.src a.dst z y →
      Runs p mi post (jump f rest (y.apply z) target ys us)) :
    Runs p mi post st := by
  let start := {s with frames := st.frames}
  have stop := Nat.le_trans bound.limit bound.bound
  have src : a.src + (a.stop - a.src) ≤ a.page.length := by
    rw [Nat.add_sub_of_le bound.order]
    exact stop
  have room := Nat.le_trans (Nat.add_le_add_right bound.dest _) src
  have clear (off n : Nat) :
      tbClearMemTagsRange 1 off n s.memTags = s.memTags := by
    rw [h.clean]
    rfl
  let ⟨y, call, ok, kept⟩ :=
    WriterWithin.copyWithin (s := start) dst h.valid owner h.backing
      bound.order stop room bound.small clear
  -- LeafBuild.write uses the length of the bytes it read. The source fits,
  -- so this leaves the same suffix as Compact.moved even on overlap.
  have len : ((a.page.drop a.src).take (a.stop - a.src)).length =
      a.stop - a.src := by
    apply List.length_take_of_le
    rw [List.length_drop]
    exact Nat.le_sub_of_add_le' src
  have image : LeafBuild.write a.page a.dst
      ((a.page.drop a.src).take (a.stop - a.src)) = moved a := by
    rw [LeafBuild.write, len]
    rfl
  rw [image] at call ok
  let z := {s with mem := WriterBytes.update s.mem (moved a)}
  have after : Running a (moved a) a.src a.dst z y := by
    refine ⟨h.caller, ?_, h.clean, ok, kept.stack.trans h.frames, ?_,
      (kept.tip 2).trans h.source, (kept.tip 3).trans h.dest⟩
    · dsimp only [z, WriterBytes.update]
      rw [h.allocs]
      rfl
    · have lock : Protects x.tree.frames 1 4 := by
        rw [h.frames]
        exact ⟨_, .head _, .head _⟩
      have keep := kept.writer 1 4
      rw [trim_at, trim_at] at keep
      exact (keep (owner.2 4 lock)).1
  rw [same, ← tm, ← vt] at call
  rw [← tm] at recv
  exact TbTrace.core head body block endBlock term admitted place dest actual
    live recv call rfl rfl saved (next y z after)

end CompactCopy

namespace CompactRead
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open Compact WriterHeap
open SharedHeap (Found)
open SharedUse (usize)
open WriterSteps (Reads)

-- Both helpers use the same argument numbers, allocations and protectors.
inductive Field where
  | source
  | dest

abbrev Field.id : Field → Nat
  | .source => 2
  | .dest => 3

abbrev Field.tip : Field → Nat
  | .source => 5
  | .dest => 6

abbrev Field.value (field : Field) (a : Input) : Nat :=
  match field with
  | .source => a.src
  | .dest => a.dst

variable {a : Input} {page : Bytes} {s : StateTb} {x : Heap} {dst j n : Nat}
  {tys : List MirTy} {ls : Slots} {ts : TbTrace.Tags}

private theorem fits (bound : Bounded a) (field : Field) :
    field.value a < 2 ^ 64 := by
  have src : a.src < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.le_trans bound.order (Nat.le_trans bound.limit bound.bound))
    (Nat.lt_trans bound.small (by decide))
  cases field with
  | source => exact src
  | dest => exact Nat.lt_of_le_of_lt bound.dest src

-- A copy and the left operand of the checked addition both read through
-- the protected mutable reference. The page may already have changed.
private theorem readCursor {st : StateTb} (h : Running a page a.src a.dst s x)
    (bound : Bounded a) (field : Field)
    (ty : Trusted.MirSemantics.getElem? tys field.id = some (.ref .mut usize))
    (val : Trusted.MirSemantics.getElem? ls field.id =
      some (slot (.ptr (cursor field.id))))
    (tv : Trusted.MirSemantics.getElem? ts field.id = some (tag field.tip))
    (mem : st.mem = s.mem) :
    ∃ y, readPlaceTb tys ls ts (x.apply st) false ⟨field.id, [.deref]⟩ =
        .ok (usize, some (word (field.value a)), .none, ls, ts, y.apply st) ∧
      Valid s.mem y ∧ Preserves x y := by
  have atCursor : findAllocation field.id st.mem.allocations =
      some (cell field.id (field.value a)) ∧
      (x.path field.id).active field.tip := by
    rw [mem]
    cases field with
    | source => exact ⟨h.left, .inl h.source.symm⟩
    | dest => exact ⟨h.right, .inl h.dest.symm⟩
  let ⟨hit, active⟩ := atCursor
  have found : Found st.mem field.id 8 :=
    ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans hit, rfl, rfl⟩
  let ⟨y, access, ok, more⟩ := WriterHeap.read (s := st) (off := 0) (len := 8)
    rules (mem.symm ▸ h.valid) found active (Nat.le_refl 8)
  have layout : layoutOfTyV2 usize = some ⟨8, 3⟩ := rfl
  have plain := LeafRecord.wordField (fits bound field)
  have bytes : readBytes st.mem ⟨field.id, 0⟩ 8 3 =
      .ok (LeafRecord.wordBytes (field.value a)) :=
    readBytes_ok_of_alloc (place := ⟨field.id, 0⟩) hit rfl rfl rfl
  have value : readPlaceV2 tys ls st.mem false ⟨field.id, [.deref]⟩ =
      .ok (usize, some (word (field.value a)), ls, st.mem) := by
    dsimp only [readPlaceV2]
    rw [ty, val]
    change (match loadIndirectV2 st.mem usize ⟨field.id, 0⟩ with
      | .error e => Except.error e
      | .ok v => .ok (usize, v, ls, st.mem)) = _
    simp only [loadIndirectV2, layout, bytes, plain.decoded]
  have clean : tbCheckMemProvOk (y.apply st).mem field.id 0 8 usize
      (word (field.value a)) = true := by
    rw [show (y.apply st).mem = st.mem from rfl, tbCheckMemProvOk, hit]
    exact plain.clean
  refine ⟨y, ?_, mem ▸ ok, more⟩
  dsimp only [readPlaceTb]
  rw [ty, val, tv]
  change (match readPlaceV2 tys ls st.mem false ⟨field.id, [.deref]⟩ with
    | .error k => Except.error k
    | .ok (t, v, ls', m) =>
      match tbCommitMemRead (x.apply st) m t field.id 0
          (some field.tip) v false with
      | .error k => .error k
      | .ok (tag', st') => .ok (t, v, tag', ls', ts, st')) = _
  rw [value]
  dsimp only
  rw [tbCommitMemRead, layout]
  dsimp only
  rw [access]
  dsimp only
  rw [clean]
  rfl

theorem load (h : Running a page a.src a.dst s x)
    (bound : Bounded a) (field : Field)
    (ty : Trusted.MirSemantics.getElem? tys field.id = some (.ref .mut usize))
    (val : Trusted.MirSemantics.getElem? ls field.id =
      some (slot (.ptr (cursor field.id))))
    (tv : Trusted.MirSemantics.getElem? ts field.id = some (tag field.tip)) :
    Reads x s.mem {} dst tys ls ts usize (.use (.copy ⟨field.id, [.deref]⟩))
      (word (field.value a)) .none (fun _ => True) := by
  intro st mem
  let ⟨y, placeRead, ok, more⟩ := readCursor h bound field ty val tv mem
  refine ⟨y, ?_, ok, more, trivial⟩
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [placeRead]
  rfl

theorem add (h : Running a page a.src a.dst s x) (bound : Bounded a)
    (ty : Trusted.MirSemantics.getElem? tys 3 = some (.ref .mut usize))
    (val : Trusted.MirSemantics.getElem? ls 3 = some (slot (.ptr (cursor 3))))
    (tv : Trusted.MirSemantics.getElem? ts 3 = some (tag 6))
    (ty' : Trusted.MirSemantics.getElem? tys j = some usize)
    (val' : Trusted.MirSemantics.getElem? ls j = some (slot (word n)))
    (tv' : Trusted.MirSemantics.getElem? ts j = some .none)
    (nFit : n < 2 ^ 64) (sumFit : a.dst + n < 2 ^ 64) :
    Reads x s.mem {} dst tys ls ts (.tuple [usize, .bool])
      (.binaryOp .addWithOverflow (.copy ⟨3, [.deref]⟩) (.copy ⟨j, []⟩))
      (.tuple [word (a.dst + n), .bool false]) .none (fun _ => True) := by
  intro st mem
  let ⟨y, placeRead, ok, more⟩ := readCursor h bound .dest ty val tv mem
  have left : evalPrimitiveOperandTb tys ls ts (x.apply st)
      (.copy ⟨3, [.deref]⟩) = .ok (word a.dst, ls, ts, y.apply st) := by
    dsimp only [evalPrimitiveOperandTb, evalOperandToSlotTb]
    rw [placeRead]
    rfl
  refine ⟨y, SharedArith.binary left ?_
    (SharedArith.add (fits bound .dest) nFit sumFit), ok, more, trivial⟩
  dsimp only [evalPrimitiveOperandTb, evalOperandToSlotTb, readPlaceTb]
  rw [ty', val', tv']
  rfl

end CompactRead

namespace CompactSlots
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EraseMir PageInput WriterHeap SharedUse SharedArith
open Compact
open SharedHeap (Found Short)
open WriterEntry (byte slice)

variable {a : Input} {s : StateTb} {x : Heap} {post : TerminalOut → Prop}

abbrev blank := LocalSlot.immediate none
abbrev dead (n : Nat) := List.replicate n LocalSlot.dead

-- The hole helper checks a debug flag first and advances the source
-- cursor last. Between them the helpers have the same control flow.
abbrev baseBlock : Site → Nat
  | .hole => 5
  | .tail => 0

abbrev firstTmp : Site → Nat
  | .hole => 12
  | .tail => 4

abbrev arguments (c : Site) (a : Input) :=
  [slot .unit, slot (view a.page), slot (.ptr (cursor 2)),
    slot (.ptr (cursor 3)), slot (arg c a)]

abbrev prefixSlots (c : Site) (a : Input) :=
  arguments c a ++ match c with
    | .hole => dead 7 ++ [slot .unit]
    | .tail => []

abbrev suffixSlots (c : Site) :=
  [blank, blank] ++ match c with
    | .hole => [LocalSlot.dead]
    | .tail => []

abbrev tagged (c : Site) (t : TbTagVal := .none) : TbTrace.Tags :=
  [.none, tag 4, tag 5, tag 6] ++ List.replicate (firstTmp c + 5) .none ++
    [t] ++ List.replicate (match c with | .hole => 10 | .tail => 9) .none

abbrev probe (c : Site) (a : Input) :=
  prefixSlots c a ++ [blank, blank, .dead] ++ dead 13 ++ suffixSlots c

abbrev compare (c : Site) (a : Input) :=
  prefixSlots c a ++ [blank, .dead, .dead, slot .unit, blank, blank, .dead] ++
    dead 9 ++ suffixSlots c

abbrev transfer (c : Site) (a : Input) :=
  prefixSlots c a ++ [blank, .dead, .dead, slot .unit, blank, .dead, .dead,
    slot .unit, blank] ++ dead 7 ++ suffixSlots c

abbrev increment (c : Site) (a : Input) :=
  prefixSlots c a ++ [blank] ++ dead 12 ++ [blank, blank, .dead] ++ suffixSlots c

abbrev finish (c : Site) (a : Input) :=
  prefixSlots c a ++ [blank] ++ dead 15 ++ suffixSlots c

abbrev endDst (a : Input) := a.dst + (a.stop - a.src)

theorem fits (ok : Bounded a) :
    a.resume < 2 ^ 64 ∧ a.stop < 2 ^ 64 ∧ a.src < 2 ^ 64 ∧ a.dst < 2 ^ 64 ∧
      a.stop - a.src < 2 ^ 64 ∧ endDst a < 2 ^ 64 := by
  have resume : a.resume < 2 ^ 64 :=
    Nat.lt_of_le_of_lt ok.bound (Nat.lt_trans ok.small (by decide))
  have stop := Nat.lt_of_le_of_lt ok.limit resume
  have src := Nat.lt_of_le_of_lt ok.order stop
  have dest : endDst a ≤ a.stop := by
    exact Nat.le_trans (Nat.add_le_add_right ok.dest _)
      (Nat.le_of_eq (Nat.add_sub_of_le ok.order))
  exact ⟨resume, stop, src, Nat.lt_of_le_of_lt ok.dest src,
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) stop, Nat.lt_of_le_of_lt dest stop⟩

-- Reads of range fields project a UInt64, then truncate it to usize.
theorem project {n : Nat} (ok : n < 2 ^ 64) :
    Val.scalar ⟨.isize, false, truncateBits .isize
      (BitVec.ofNat 128 (UInt64.ofNat n).toNat)⟩ = word n := by
  rw [toNat_uint64_ofNat_lt ok, truncateBits_ofNat_of_lt .isize ok]
  rfl

theorem different {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    evalBinOp .ne (word m) (word n) = .ok (.bool (!decide (m = n))) := by
  have h := SharedArith.eq hm hn
  unfold word at h ⊢
  rw [(evalBinOp_cmp_eq .isize false _ _).1] at h
  rw [(evalBinOp_cmp_eq .isize false _ _).2.1]
  injection h with v
  injection v with b
  exact congrArg (fun q => Except.ok (Val.bool (!q))) b

theorem beginRun (c : Site)
    (next : run c post s x (baseBlock c) (match c with | .hole => 5 | .tail => 2)
      (probe c a) (tagged c)) :
    Runs (api c) tbProgramMeta post (first c a s x) := by
  cases c with
  | hole =>
    refine steps 3 rfl ?_
    dsimp only
    refine steps 3 rfl ?_
    dsimp only
    refine steps 3 rfl ?_
    dsimp only
    exact steps 2 rfl next
  | tail => exact steps 2 rfl next

end CompactSlots
