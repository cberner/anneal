-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawPlace
import RawIndex
import RawScalar
import RawSection
import RawSlice
import WriterLive
import RawMaterial
import RawPayloadKey
import WriterArray
import RawPayload
import RawOffset
import RawRecord
import FieldBounds
import RawKeyEnd

namespace RawCursor
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open RawContext RawState RawFlow
open WriterEntry (byte slice)
open BranchBuild (checksumAt pointerAt endAt)
open RawPlace
variable {d : Data} {s : StateTb} {x : Heap} {ls : List Allocation}
  {page : Bytes} {post : TerminalOut → Prop} {t : Nat}

abbrev tail (d : Data) :=
  dead 4 ++ (endPos ++ (table ++ rest .offset d blank))

abbrev placed (d : Data) (a : Args) := fromStart a (tail d)

abbrev test (d : Data) (a : Args) (flag : Bool) :=
  throughPage a ([blank, slot (.bool flag), blank] ++
    (dead 3 ++ ([blank, .dead] ++ tail d)))

abbrev tableTags := tags .offset .none

theorem initial (a : Args) (h : Running d (some a.key) page s x ls)
    (eq : d.kind = .branch a.width a.n (a.i + 1)) (tip : (x.path 1).tip = 2)
    (start : a.start = BranchBuild.dataStart a.width a.n)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      run .offset post s y 33 1 (placed d a) tableTags) :
    run .offset post s x 27 11 (test d a false) tableTags := by
  have live := h.live tip
  have cert : RawCall.Call d.kind.ty s 8 body_8 none (word a.start) .none := by
    rw [eq, start]
    exact RawSection.call h.ready eq
  have access : RawCall.Accessible d s := ⟨h.ready, page, h.length, h.backing⟩
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawScalar.reborrow (mode := .mut) h.ready live eq rfl rfl rfl)
    rfl (LeafSlice.putLive rfl rfl) rfl ?_
  intro y vy xy fresh
  refine RawCall.invoke access (live.extend vy xy) (.inr fresh) cert
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by rw [eq]; exact TbTrace.argument rfl rfl rfl rfl rfl)
    rfl (LeafSlice.putLive rfl rfl) ?_
  intro z vz yz
  exact steps 3 rfl (next z vz (xy.trans yz))

private abbrev callSlots (d : Data) (a : Args) :=
  throughPage a ([blank, blank, .dead, slot (.ptr builder),
    wordAt (a.i - 1), .dead, blank, .dead] ++ tail d)

private theorem readEnd (a : Args) (h : Running d (some a.key) page s x ls)
    (eq : d.kind = .branch a.width a.n (a.i + 1)) (tip : (x.path 1).tip = 2)
    (actual : (x.path 2).reader t)
    (cert : RawCall.Call d.kind.ty s 7 body_7 (some (a.i - 1))
      (word a.start) .none)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      run .offset post s y 33 1 (placed d a) tableTags) :
    run .offset post s x 29 2 (callSlots d a) (tableTags.set 87 (tag t)) := by
  have access : RawCall.Accessible d s := ⟨h.ready, page, h.length, h.backing⟩
  refine RawCall.invoke access (h.live tip) (.inr actual) cert
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by rw [eq]; rfl)
    rfl (LeafSlice.putLive rfl rfl) ?_
  intro w valid keeps
  exact steps 4 rfl (next w valid keeps)

theorem later (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x)
    (eq : d.kind = .branch a.width a.n (a.i + 1)) (tip : (x.path 1).tip = 2)
    (fit : a.i < 2 ^ 64) (pos : 0 < a.i)
    (cert : RawCall.Call d.kind.ty s 7 body_7 (some (a.i - 1))
      (word a.start) .none)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      run .offset post s y 33 1 (placed d a) tableTags) :
    run .offset post s x 27 11 (test d a true) tableTags := by
  have live := h.live tip
  have prev := Nat.lt_trans (Nat.sub_lt pos (by decide : 0 < 1)) fit
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawScalar.reborrow (mode := .mut) h.ready live eq rfl rfl rfl)
    rfl (LeafSlice.putLive rfl rfl) rfl ?_
  intro y vy xy fresh
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine RawIndex.read ((k.extend xy).active a.row rfl).2 vy fit
    ((k.extend xy).readable a.row rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_
  intro z vz yz
  have grows := xy.trans yz
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub (n := 1) fit (by decide) pos))
    (pair_ok prev) (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok prev)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact readEnd (s := s) (x := z) (t := x.next) a (h.extend vz grows)
    eq ((grows.tip 1).trans tip) (yz.reader _ _ fresh) cert
    (fun w valid keeps => next w valid (grows.trans keeps))

variable {d : Data} {s : StateTb} {x : Heap} {ls : List Allocation}
  {page : Bytes} {post : TerminalOut → Prop}

-- The first key starts at the key section. Each later key starts at the
-- preceding endpoint, read after the child checksum and pointer writes.
theorem place (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x)
    (eq : d.kind = .branch a.width a.n (a.i + 1)) (tip : (x.path 1).tip = 2)
    (initial : a.i = 0 → a.start = BranchBuild.dataStart a.width a.n)
    (prior : 0 < a.i → RawCall.Call d.kind.ty s 7 body_7 (some (a.i - 1))
      (word a.start) .none)
    (next : ∀ y, Running d (some a.key) page s y ls →
      Kept (some a.row) ls s y → (y.path 1).tip = 2 →
      run .offset post s y 33 1 (placed d a) tableTags) :
    after .nthPage a d post s x := by
  have fields := h.stored.fields
  rw [eq] at fields
  have fit : a.i < 2 ^ 64 :=
    Nat.lt_trans fields.2.2.1 (Nat.lt_trans fields.2.1 (by decide))
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine RawIndex.read (k.active a.row rfl).2 h.valid fit (k.readable a.row rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_
  intro y vy xy
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (gt (n := 0) fit (by decide))) rfl (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  have hy := h.extend vy xy
  have ky := k.extend xy
  have root := (xy.tip 1).trans tip
  have carry (z : Heap) (valid : Valid s.mem z) (yz : Preserves y z) :
      run .offset post s z 33 1 (placed d a) tableTags := by
    let ⟨ok, tipZ⟩ := (hy.extend valid yz).resetPage
    exact next (z.trim 1 2) ok (ky.extend yz).reset tipZ
  have select : run .offset post s y 27 11 (test d a (decide (0 < a.i)))
      tableTags := by
    cases Nat.eq_zero_or_pos a.i with
    | inl zero =>
      rw [show decide (0 < a.i) = false by rw [zero]; rfl]
      exact RawCursor.initial a hy eq root (initial zero) carry
    | inr pos =>
      rw [decide_eq_true pos]
      exact later a hy ky eq root fit pos (prior pos) carry
  exact select

end RawCursor

namespace RawMark
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open RawContext RawState RawFlow
open WriterEntry (byte slice)
open BranchBuild (checksumAt pointerAt endAt)
open RawPlace
open RawDest (both)
variable {d : Data} {s : StateTb} {x : Heap} {ls : List Allocation}
  {page : Bytes} {post : TerminalOut → Prop} {t u : Nat}

abbrev converting (a : Args) (d : Data) (i : Nat) (v : Val) :=
  RawDest.ready .offset a d (List.replicate i blank ++
    (slot v :: (dead (9 - i) ++ [blank])))

abbrev summed (a : Args) (d : Data) :=
  converting a d 6 (word a.stop)

private theorem narrow (a : Args) (d : Data) (bound : a.stop < 4294967296)
    (next : run .offset post s x 51 1
      (converting a d 4 (WriterArray.u32 a.stop))
      (both .offset t u)) :
    run .offset post s x 49 3 (summed a d) (both .offset t u) := by
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl
    (WriterArray.intTryFrom _ _ bound) rfl
    (WriterArray.success_ok bound) (LeafSlice.putLive rfl rfl) ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl
    (WriterArray.resultUnwrap _ _ bound) rfl
    (WriterArray.u32_ok bound) (LeafSlice.putLive rfl rfl) ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact TbTrace.discard rfl rfl rfl rfl rfl rfl rfl next

private theorem encode (a : Args) (d : Data) (bound : a.stop < 4294967296)
    (next : run .offset post s x 52 1 (RawSource.encoded .offset a d)
      (both .offset t u)) :
    run .offset post s x 49 3 (summed a d) (both .offset t u) := by
  refine narrow a d bound ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl
    (WriterArray.intToLeBytes _ _ bound) rfl
    (WriterArray.array_ok _) (LeafSlice.putLive rfl rfl) ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact TbTrace.discard rfl rfl rfl rfl rfl rfl rfl next

private abbrev measured (a : Args) (d : Data) :=
  RawDest.ready .offset a d (List.replicate 7 blank ++
    [wordAt a.start, wordAt a.key.length, blank, blank])

private theorem addStop (a : Args) (d : Data) (fit : a.stop < 2 ^ 64)
    (next : run .offset post s x 49 3 (summed a d) (both .offset t u)) :
    run .offset post s x 48 0 (measured a d) (both .offset t u) := by
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit
  have size := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start size fit)) (pair_ok fit)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok fit)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact TbTrace.discard rfl rfl rfl rfl rfl rfl rfl next

-- Slice length and checked addition need only the machine-word bounds.
-- The next step tests whether the computed absolute end fits in u32.
theorem measure (a : Args)
    (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x) (owner : Owner x u)
    (fit : a.stop < 2 ^ 64) (small : a.key.length < 2 ^ 63)
    (next : ∀ y, Running d (some a.key) page s y ls →
      Kept (some a.row) ls s y → Owner y u →
      run .offset post s y 49 3 (summed a d) (both .offset t u)) :
    run .offset post s x 47 3
      (RawDest.ready .offset a d (RawTarget.more .offset))
      (both .offset t u) := by
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit
  refine steps 8 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok start)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawPayload.keyBorrow h small rfl rfl rfl)
    rfl (LeafSlice.putLive rfl rfl) rfl ?_
  intro y ok grows fresh
  have hy := h.extend ok grows
  refine WriterSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl rfl
    (RawPayload.keyLen hy small fresh _)
    (word_ok (Nat.lt_trans small (by decide))) (LeafSlice.putLive rfl rfl) ?_
  intro z valid keeps
  have more := grows.trans keeps
  refine addStop (s := s) (x := z) (t := t) (u := u) a d fit ?_
  exact next z (h.extend valid more) (k.extend more) (owner.extend more)

theorem write (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x)
    (eq : d.kind = .branch a.width a.n (a.i + 1))
    (tip : (x.path 1).tip = 2) (bound : endAt a.n a.i + 4 ≤ page.length)
    (narrow : a.stop < 4294967296)
    (next : ∀ st y rest, Running d (some a.key) (copied .offset a page) st y rest →
      Kept (some a.row) rest st y → (y.path 1).tip = 2 →
      after .offset a d post st y) :
    before .offset a d post s x := by
  refine RawDest.prepare .offset a h k eq tip bound ?_
  intro y t u hy ky dest
  have small := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) narrow
  refine measure a hy ky dest (Nat.lt_trans narrow (by decide))
    (Nat.lt_trans small (by decide)) ?_
  intro z hz kz owned
  refine encode a d narrow ?_
  exact RawMove.write .offset a hz kz owned bound next

end RawMark

namespace RawJoin
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open RawContext RawState RawFlow
open WriterEntry (byte slice)
open BranchBuild (checksumAt pointerAt endAt)
open RawPlace
variable {d : Data} {s : StateTb} {x : Heap} {ls : List Allocation}
  {page : Bytes} {post : TerminalOut → Prop} {t : Nat}

private abbrev tested (a : Args) (d : Data) (empty : Bool) :=
  (RawOffset.start a d).set 93 (slot (.bool empty))

theorem checkWidth (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x)
    (eq : d.kind = .branch a.width a.n (a.i + 1)) (tip : (x.path 1).tip = 2)
    (next : ∀ y, Running d (some a.key) page s y ls →
      Kept (some a.row) ls s y → (y.path 1).tip = 2 →
      run .offset post s y 34 0 (tested a d a.width.isNone) RawCursor.tableTags) :
    run .offset post s x 33 1 (RawCursor.placed d a) RawCursor.tableTags := by
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl rfl rfl
    (RawScalar.borrowKeyWidth (mode := .mut) h.ready (h.live tip) eq rfl rfl rfl)
    rfl (LeafSlice.putLive rfl rfl) rfl ?_
  intro y valid grows reader
  refine WriterSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl rfl
    (RawWidth.isNone h.ready valid eq reader _) rfl (LeafSlice.putLive rfl rfl) ?_
  intro z vz yz
  have more := grows.trans yz
  exact next z (h.extend vz more) (k.extend more) ((more.tip 1).trans tip)

abbrev marked (w : Option Nat) (a : Args) (page : Bytes) :=
  match w with
  | none => copied .offset a page
  | some _ => page

private theorem stored (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x)
    (eq : d.kind = .branch a.width a.n (a.i + 1)) (tip : (x.path 1).tip = 2)
    (bound : a.stop ≤ d.page.length) (w : a.width = none) :
    after .offset a d
      (RawReturn.post (RawInput.caller
        (BranchBuild.write page a.start a.key) d.bs (some a.key))) s x := by
  have copy := RawPayload.run a h k eq tip (h.length.symm ▸ bound)
  rw [RawPayload.slots, RawExit.offsetPtr, RawPayload.tags, w] at copy
  exact steps 3 rfl copy

theorem write (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x)
    (eq : d.kind = .branch a.width a.n (a.i + 1)) (tip : (x.path 1).tip = 2)
    (bound : a.stop ≤ d.page.length)
    (table : a.width = none →
      endAt a.n a.i + 4 ≤ d.page.length ∧ a.stop < 4294967296) :
    run .offset
      (RawReturn.post (RawInput.caller
        (BranchBuild.write (marked a.width a page) a.start a.key)
        d.bs (some a.key))) s x 33 1 (RawCursor.placed d a) RawCursor.tableTags := by
  refine checkWidth a h k eq tip ?_
  intro y hy ky root
  cases w : a.width with
  | some width =>
    have copy := RawPayload.run a hy ky eq root (hy.length.symm ▸ bound)
    rw [RawPayload.slots, RawExit.offsetPtr, RawPayload.tags, w] at copy
    exact steps 4 rfl copy
  | none =>
    refine steps 1 (t := atFrame s {id := 1} y 2 35 0 (RawOffset.start a d)
      RawCursor.tableTags) rfl ?_
    refine RawOffset.run a hy ky eq root ?_
    intro z hz kz tipZ
    let ⟨field, narrow⟩ := table w
    refine RawMark.write a hz kz eq tipZ (hz.length.symm ▸ field) narrow ?_
    intro st q rest hq kq tipQ
    exact stored a hq kq eq tipQ bound w

end RawJoin

namespace RawProof
open Trusted.MirAst Trusted.MirSemantics Spec BranchBuild
open RawPlace (Args)
open RawContext RawState RawMir

variable {d : Data} {s : StateTb} {x : WriterHeap.Heap} {ls : List Allocation}
  {page : Bytes}

-- The cursor reads row i - 1 only for nonzero i. The table ends before
-- the key data, including on pages where a key takes no bytes.
theorem prior (a : Args) (h : Running d (some a.key) page s x ls)
    (eq : d.kind = .branch a.width a.n (a.i + 1)) (lt : a.i < a.n)
    (start : a.start = keyOffset a.width a.n page a.i)
    (space : dataStart a.width a.n ≤ d.page.length)
    (bound : a.stop ≤ d.page.length) (pos : 0 < a.i) :
    RawCall.Call d.kind.ty s 7 body_7 (some (a.i - 1)) (word a.start) .none := by
  have back : Backing {d with page := page} s :=
    ⟨⟨RawRecord.sameLength h.stored h.length, h.receiver, h.ready.tagged⟩,
      h.backing⟩
  have j := Nat.sub_add_cancel pos
  have idx : a.i - 1 < a.n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) lt
  have val : a.start = keyOffset a.width a.n page (a.i - 1 + 1) := by
    rw [j, start]
  rw [eq]
  refine RawKeyEnd.call back eq idx ?_ ?_
  · intro width fixed
    refine ⟨?_, Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans
      (Nat.le_add_right _ _) bound) h.stored.small) (by decide)⟩
    rw [val, keyOffset.eq_def, fixed]
  · intro variableWidth
    apply Fields.WordAt.of_read
    · rw [variableWidth] at space
      change endAt a.n (a.i - 1) + 4 ≤ page.length
      rw [h.length, endAt, Nat.add_assoc, ← Nat.mul_succ]
      exact Nat.le_trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 4 idx) _) space
    · rw [val, keyOffset.eq_def, variableWidth]

theorem payload (a : Args) (h : Running d (some a.key) page s x ls)
    (k : RawFlow.Kept (some a.row) ls s x)
    (eq : d.kind = .branch a.width a.n (a.i + 1)) (tip : (x.path 1).tip = 2)
    (lt : a.i < a.n) (start : a.start = keyOffset a.width a.n page a.i)
    (space : dataStart a.width a.n ≤ d.page.length)
    (bound : a.stop ≤ d.page.length)
    (table : a.width = none →
      endAt a.n a.i + 4 ≤ d.page.length ∧ a.stop < 4294967296) :
    RawPlace.after .nthPage a d
      (RawReturn.post (RawInput.caller
        (write (RawJoin.marked a.width a page) a.start a.key) d.bs (some a.key)))
      s x := by
  refine RawCursor.place a h k eq tip ?_ (prior a h eq lt start space bound) ?_
  · intro zero
    rw [start, zero, keyOffset]
  intro y hy ky root
  exact RawJoin.write a hy ky eq root bound table

end RawProof
