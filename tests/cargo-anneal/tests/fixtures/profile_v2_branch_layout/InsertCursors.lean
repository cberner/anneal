-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertKeepKey
import InsertCopyValue
import InsertOpenValue
import InsertAddressValueTable
import InsertAddressKeyTable
import InsertFillValueTable
import InsertReturn
import EditStart
import LeafEditProofs

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

private abbrev temp (a : Plan) (d : Data) (n : Nat) (xs : Slots) :=
  afterValue a n (slot (word a.keyStart) :: slot (word a.valStart) ::
    (xs ++ idle 11 (blank :: idle 10 (blank :: .dead :: at281 (views d 3)))))

private abbrev locals (a : Plan) (d : Data) (xs : Slots) :=
  temp a d a.valPos (xs ++ [blank, blank])

private theorem bounds (lo : a.keyStart < 2 ^ 64) (hi : a.valStart < 2 ^ 64)
    (next : run post s x 113 8 (locals a d (idle 3 [])) (savedTags 3)) :
    run post s x 113 4 (wroteValue a d) (savedTags 3) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok lo)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok hi)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev operands (a : Plan) (d : Data) :=
  locals a d [blank, slot (word a.valStart), slot (word a.keyStart)]

private theorem load (lo : a.keyStart < 2 ^ 64) (hi : a.valStart < 2 ^ 64)
    (next : run post s x 113 13 (operands a d) (savedTags 3)) :
    run post s x 113 8 (locals a d (idle 3 [])) (savedTags 3) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok hi)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok lo)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev gap (a : Plan) := slot (word (a.valStart - a.keyStart))

private theorem distance (hi : a.valStart < 2 ^ 64) (order : a.keyStart ≤ a.valStart)
    (next : run post s x 114 1
      (locals a d [gap a, slot (word a.valStart), slot (word a.keyStart)])
      (savedTags 3)) :
    run post s x 113 13 (operands a d) (savedTags 3) := by
  have lo := Nat.lt_of_le_of_lt order hi
  have fit := Nat.lt_of_le_of_lt (Nat.sub_le a.valStart a.keyStart) hi
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub hi lo order))
    (pair_ok fit) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem clear
    (next : run post s x 114 3 (locals a d [gap a, .dead, .dead]) (savedTags 3)) :
    run post s x 114 1
      (locals a d [gap a, slot (word a.valStart), slot (word a.keyStart)])
      (savedTags 3) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem subtract (base : a.valPos < 2 ^ 64)
    (size : a.valStart - a.keyStart ≤ a.valPos)
    (next : run post s x 115 2 (beforeKey a d) (savedTags 3)) :
    run post s x 114 3 (locals a d [gap a, .dead, .dead]) (savedTags 3) := by
  have len := Nat.lt_of_le_of_lt size base
  have fit : a.endKey < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) base
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub base len size))
    (pair_ok fit) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

theorem advanceKey (order : a.keyStart ≤ a.valStart)
    (stop : a.valStart ≤ a.valPos) (base : a.valPos < 2 ^ 64)
    (next : run post s x 115 2 (beforeKey a d) (savedTags 3)) :
    run post s x 113 4 (wroteValue a d) (savedTags 3) := by
  have hi := Nat.lt_of_le_of_lt stop base
  have lo := Nat.lt_of_le_of_lt order hi
  have size := Nat.le_trans (Nat.sub_le a.valStart a.keyStart) stop
  refine bounds lo hi ?_
  exact load lo hi (distance hi order (clear (subtract base size next)))

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u v : Nat}

structure Layout (a : Plan) (d : Data) : Prop where
  count : a.n + 1 < 65536
  header : 4 ≤ d.page.length
  offsets : Offsets a
  kw : a.keySlot = LeafEdit.slot d.kw
  vw : a.valSlot = LeafEdit.slot d.vw
  smallKey : a.endKey < 4294967296
  smallVal : a.endValue < 4294967296
  value : a.valStart ≤ a.valPos
  key : a.keyStart ≤ a.keyPos
  table : a.valCell ≤ a.valTarget - a.valSlot

private theorem bind {x : Option Bytes} {f : LeafEdit.Step} {out : Bytes}
    (done : x.bind f = some out) :
    ∃ mid, x = some mid ∧ f mid = some out := by
  cases x with
  | none => nomatch done
  | some mid => exact ⟨mid, rfl, done⟩

private theorem move {i j k : Nat} {data out : Bytes}
    (result : LeafEdit.move i j k data page = some out) :
    Fits page i j k ∧ data.length ≤ k ∧
      out = LeafEdit.write (LeafEdit.copyWithin page i j k) (k - data.length)
        data := by
  unfold LeafEdit.move at result
  split at result
  · rename_i ok
    exact ⟨⟨ok.1, ok.2.1, ok.2.2.2⟩, ok.2.2.1, (Option.some.inj result).symm⟩
  · nomatch result

private theorem limit {p i j k} (r : Fits page i j k)
    (h : Running d (src a) page s x)
    {s' y} (after : Running d (src a) p s' y) : k ≤ p.length := by
  rw [after.length, ← h.length]
  exact Nat.le_trans (Nat.le_add_right _ _) r.room

private theorem size (width : Option Nat) (n : Nat) :
    (LeafEdit.pointer width n).length = LeafEdit.slot width := by
  cases width <;> rfl

private theorem tables {out : Bytes} (h : Running d (src a) page s x)
    (l : Layout a d)
    (done : (LeafEdit.move a.valCell a.keyStart a.valTarget
      (LeafEdit.pointer d.vw a.endValue) page).bind
      (LeafEdit.move a.keyCell a.valCell a.keyTarget
        (LeafEdit.pointer d.kw a.endKey)) = some out) :
    run (EditReturn.post (EditInput.caller out d.bs (src a)))
      s x 124 4 (wroteKey a d) (savedTags 5) := by
  let ⟨p, v, k⟩ := bind done
  let ⟨r, count, value⟩ := move v
  rw [size, ← l.vw] at count value
  have base : a.keyPos < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans l.smallKey (by decide))
  refine addressValueTable l.offsets (Nat.lt_of_le_of_lt l.key base) ?_
  refine advanceValueTable r.order l.key base (skipValueTable ?_)
  refine moveValueTable h r ?_
  intro y shifted live
  refine ValueTable.fill live l.vw l.smallVal count (limit r h live) ?_
  intro st z hz
  have eq : ValueTable.placed a d shifted = p := value.symm
  rw [eq] at hz
  let ⟨r', len, key⟩ := move k
  rw [size, ← l.kw] at len key
  have pos : a.valTarget - a.valSlot < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) base)
  refine addressKeyTable l.offsets ?_
  refine advanceKeyTable r'.order l.table pos (skipKeyTable ?_)
  refine moveKeyTable hz r' ?_
  intro w moved written
  refine KeyTable.fill written l.kw l.smallKey len (limit r' hz written) ?_
  intro final u b hu
  have result : KeyTable.placed a d moved = out := key.symm
  rw [result] at hu
  exact finish hu b

-- The four checked moves supply the intermediate byte images. Execute
-- the count write, reborrow the page before each overlapping move and
-- run both conditional table writes through the return terminator.
theorem prove {out : Bytes} (stored : EditShape.Stored d.kw d.vw d.page d.bs)
    (l : Layout a d)
    (moves : (((LeafEdit.move a.valStart a.valEnd a.endValue a.val
      (pageWithCount a d)).bind
        (LeafEdit.move a.keyStart a.valStart a.endKey a.key)).bind
        (LeafEdit.move a.valCell a.keyStart a.valTarget
          (LeafEdit.pointer d.vw a.endValue))).bind
        (LeafEdit.move a.keyCell a.valCell a.keyTarget
          (LeafEdit.pointer d.kw a.endKey)) = some out) :
    Inserted a d.bs d.page out := by
  let ⟨t, three, fourth⟩ := bind moves
  let ⟨p, two, third⟩ := bind three
  let ⟨q, first, second⟩ := bind two
  let ⟨r, size, value⟩ := move first
  let ⟨r', len, key⟩ := move second
  have small := Nat.lt_trans l.smallVal (by decide : 4294967296 < 2 ^ 63)
  have ks := Nat.lt_of_le_of_lt len (Nat.lt_trans l.smallKey
    (by decide : 4294967296 < 2 ^ 63))
  refine EditStart.insertFrom stored a l.offsets.index ks
    (Nat.lt_of_le_of_lt size small) ?_
  intro s x h tip
  refine writeCount (d := d) h tip l.count l.header ?_
  intro st y counted
  refine openValue counted l.smallVal r ?_
  intro z valShift live
  refine copyValue live l.smallVal size (limit r counted live) ?_
  intro u valWrite hu
  have eq : valWrite = q := value.symm
  rw [eq] at hu ⊢
  have fit : a.valPos < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.lt_trans small (by decide))
  refine advanceKey r'.order l.value fit (moveKey hu r' ?_)
  intro w keyShift placed
  refine copyKey placed l.smallKey len (limit r' hu placed) ?_
  intro v keyWrite hv
  have endEq : keyWrite = p := key.symm
  rw [endEq] at hv ⊢
  refine tables hv l ?_
  rw [third]
  exact fourth

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec PageInput LeafEdit

variable {c : Config} {s : Store} {p : Page} {l r : List Entry}
  {k v page mid out : Bytes} {bs : List AllocByte}

abbrev plan (c : Config) (i : Nat) (k v page : Bytes) : Plan :=
  let n := count page
  ⟨i, n, k, v, slot c.keyWidth, slot c.valueWidth,
    keyAt c page i, valueAt c page i, keyAt c page n, total c page⟩

private theorem stride (width : Option Nat) : slot width < 2 ^ 64 := by
  cases width with
  | none => exact (by decide : 4 < 2 ^ 64)
  | some _ => exact (by decide : 0 < 2 ^ 64)

-- Relate the backwards cursor subtractions to the forward addresses
-- used by the byte invariant.
theorem actual (h : leaf c s p (l ++ r)) (hp : s p = some page)
    (hi : l.length ≤ count page) (limit : count page + 1 < 65536)
    (header : 4 ≤ mid.length)
    (stored : EditShape.Stored c.keyWidth c.valueWidth mid bs)
    (moves : insertMoves c (4 + offsetBytes l.length c.keyWidth.isSome)
      (valueTable c (count page) + offsetBytes l.length c.valueWidth.isSome)
      (keyAt c page l.length) (valueAt c page l.length) (total c page) k v
      (write mid 2 (little 2 (count page + 1))) = some out) :
    Inserted (plan c l.length k v page) bs mid out := by
  let u := plan c l.length k v page
  let a := 4 + offsetBytes l.length c.keyWidth.isSome
  let b := valueTable c (count page) + offsetBytes l.length c.valueWidth.isSome
  let ke := keyAt c page l.length + extra c + k.length
  let ve := valueAt c page l.length + extra c + k.length + v.length
  let ⟨ab, bk, _, _, valEq, keyEq, tabEq, _⟩ := insert_cursors h hp k v
  have cell : u.keyCell = a := by
    change 4 + slot c.keyWidth * l.length = a
    rw [slot_bytes]
  have other : u.valCell = b := by
    change 4 + slot c.keyWidth * count page + slot c.valueWidth * l.length = b
    rw [slot_bytes, slot_bytes]
    rfl
  have value : u.endValue = ve := by
    change valueAt c page l.length + slot c.keyWidth + slot c.valueWidth +
      k.length + v.length = ve
    rw [Nat.add_assoc (valueAt c page l.length)]
    rfl
  have key : u.endKey = ke := by
    unfold Plan.endKey Plan.valPos
    rw [value]
    unfold ve
    rw [valEq, Nat.add_sub_cancel_right]
    exact Nat.add_sub_cancel_left _ _
  have valCell : u.valTarget = b + extra c := by
    unfold Plan.valTarget Plan.keyPos
    rw [other, key]
    unfold ke
    rw [keyEq, Nat.add_sub_cancel_right]
    exact Nat.add_sub_cancel_left _ _
  have keyCell : u.keyTarget = a + slot c.keyWidth := by
    unfold Plan.keyTarget
    rw [valCell, other, cell, tabEq]
    change b - a + (a + slot c.keyWidth) + slot c.valueWidth -
      slot c.valueWidth - (b - a) = _
    rw [Nat.add_sub_cancel_right, Nat.add_sub_cancel_left]
  unfold insertMoves at moves
  dsimp only at moves
  split at moves
  · rename_i small
    have hiVal : u.valStart ≤ u.valPos := by
      unfold Plan.valPos
      rw [value]
      change valueAt c page l.length ≤ ve - v.length
      unfold ve
      rw [Nat.add_sub_cancel_right]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hiKey : u.keyStart ≤ u.keyPos := by
      unfold Plan.keyPos
      rw [key]
      change keyAt c page l.length ≤ ke - k.length
      unfold ke
      rw [Nat.add_sub_cancel_right]
      exact Nat.le_add_right _ _
    have hiTab : u.valCell ≤ u.valTarget - u.valSlot := by
      rw [other, valCell]
      change b ≤ b + (slot c.keyWidth + slot c.valueWidth) - slot c.valueWidth
      rw [← Nat.add_assoc, Nat.add_sub_cancel_right]
      exact Nat.le_add_right _ _
    have countFit := Nat.lt_trans (Nat.lt_of_succ_lt limit)
      (by decide : 65536 < 2 ^ 64)
    have less : b < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans bk (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_add_right _ _))) (Nat.lt_trans small.2 (by decide))
    have slots : Offsets u :=
      ⟨countFit, Nat.lt_of_le_of_lt hi countFit, stride _, stride _,
        by rw [cell]; exact Nat.lt_of_le_of_lt ab less,
        by rw [other]; exact less⟩
    let d := EditContext.Data.mk c.keyWidth c.valueWidth mid bs
    have layout : Layout u d :=
      ⟨limit, header, slots, rfl, rfl, by rw [key]; exact small.2,
        by rw [value]; exact small.1, hiVal, hiKey, hiTab⟩
    refine prove stored layout ?_
    rw [value, key, valCell, keyCell, cell, other]
    exact moves
  · nomatch moves

end InsertTail
