-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemoveFrame
import RemoveEncode
import EditTemp

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith

variable {a : Plan}

namespace Plan

abbrev next (a : Plan) := a.i + 1
abbrev key (a : Plan) := 4 + a.kw * a.i
abbrev afterKey (a : Plan) := 4 + a.kw * a.next
abbrev table (a : Plan) := 4 + a.kw * a.n
abbrev value (a : Plan) := a.table + a.vw * a.i
abbrev afterValue (a : Plan) := a.table + a.vw * a.next
abbrev base (a : Plan) := 4 + (a.kw + a.vw) * a.n

abbrev first (a : Plan) := a.key + (a.value - a.afterKey)
abbrev second (a : Plan) := a.first + (a.row.key.start - a.afterValue)
abbrev third (a : Plan) := a.second + (a.row.value.start - a.row.key.stop)
abbrev preceding (a : Plan) := a.row.key.start - a.base
abbrev precedingData (a : Plan) := a.row.value.start - a.base - a.row.key.len

end Plan

-- Fields that remain live across multiple moves. These bounds also cover
-- the intermediate lengths computed outside the debug-only branches.
structure Bounds (a : Plan) : Prop where
  index : a.next ≤ a.n
  count : a.n < 65536
  keyGap : a.afterKey ≤ a.value
  valueGap : a.afterValue ≤ a.row.key.start
  before : a.base ≤ a.row.key.start
  keyOrder : a.row.key.start ≤ a.row.key.stop
  nextField : a.row.key.stop ≤ a.row.value.start
  valueOrder : a.row.value.start ≤ a.row.value.stop
  tail : a.row.value.stop ≤ a.limit
  keys : a.row.key.len ≤ a.row.value.start - a.base
  one : a.first ≤ a.value
  two : a.second ≤ a.row.key.start
  three : a.third ≤ a.row.value.start
  limit : a.limit < 2 ^ 64

namespace Bounds

private theorem stride (w : Option Nat) : LeafErase.stride w ≤ 4 := by
  cases w with
  | none => exact Nat.le_refl _
  | some _ => exact Nat.zero_le _

theorem kw (a : Plan) : a.kw < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (stride a.c.keyWidth) (by decide)

theorem vw (a : Plan) : a.vw < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (stride a.c.valueWidth) (by decide)

theorem sum (a : Plan) : a.kw + a.vw < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (stride _) (stride _)) (by decide)

theorem n (h : Bounds a) : a.n < 2 ^ 64 :=
  Nat.lt_trans h.count (by decide)

theorem next (h : Bounds a) : a.next < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.index h.n

theorem i (h : Bounds a) : a.i < 2 ^ 64 :=
  Nat.lt_of_succ_lt h.next

theorem vStop (h : Bounds a) : a.row.value.stop < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.tail h.limit

theorem vStart (h : Bounds a) : a.row.value.start < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.valueOrder h.vStop

theorem kStop (h : Bounds a) : a.row.key.stop < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.nextField h.vStart

theorem kStart (h : Bounds a) : a.row.key.start < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.keyOrder h.kStop

theorem base (h : Bounds a) : a.base < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.before h.kStart

theorem afterValue (h : Bounds a) : a.afterValue < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.valueGap h.kStart

theorem value (h : Bounds a) : a.value < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_left a.vw (Nat.le_succ a.i)) a.table) h.afterValue

theorem table (h : Bounds a) : a.table < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h.value

theorem afterKey (h : Bounds a) : a.afterKey < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.keyGap h.value

theorem key (h : Bounds a) : a.key < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_left a.kw (Nat.le_succ a.i)) 4) h.afterKey

theorem first (h : Bounds a) : a.first < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.one h.value

theorem second (h : Bounds a) : a.second < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.two h.kStart

theorem third (h : Bounds a) : a.third < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.three h.vStart

theorem beforeValue (h : Bounds a) : a.base ≤ a.row.value.start :=
  Nat.le_trans h.before (Nat.le_trans h.keyOrder h.nextField)

end Bounds

theorem factor {n m : Nat} (h : n + m < 2 ^ 64) : m < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h

theorem less {n : Nat} (h : n < 2 ^ 64) (m : Nat) : n - m < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.sub_le n m) h

end RemoveTail

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u v : Nat} {id q : Nat}
open WriterSpill (allocation pointer)

abbrev numBytes (a : Plan) := little 2 (a.n - 1)

abbrev buf (a : Plan) (id : Nat) :=
  allocation id ⟨2, 0⟩ (storage (numBytes a))

abbrev addr (id : Nat) := slot (.ptr (pointer id))

abbrev refs (t u q : Nat) := (stampTags t u).set 149 (tag q)

abbrev heldSlots (a : Plan) (d : Data) (id : Nat) (dest : LocalSlot) :=
  stamp a d [blank, dest, addr id, .indirect ⟨id, 0⟩, .dead, .dead, .dead]

private theorem hold (h : Running d .none d.page s x) (owner : Owner x u)
    (next : ∀ st y, let id := s.mem.nextAllocId
      Running d .none d.page st y [buf a id] → Owner y u →
      Held y st (buf a id) x.next → (y.path id).reader (x.next + 1) →
      run post st y 71 2 (heldSlots a d id blank) (refs t u (x.next + 1))) :
    run post s x 71 1 (encoded a d) (stampTags t u) := by
  have len : (numBytes a).length = 2 := rfl
  let st := WriterSpill.state s x.next ⟨2, 0⟩ (storage (numBytes a))
  refine h.hold (.array len) rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _)
    rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  intro y made
  have go := next st y made.running (made.owner owner) made.held made.reader
  refine runEq (s := st) (x := y) go ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev ptrTags (t u q v : Nat) := (refs t u q).set 148 (tag v)

theorem spill (h : Running d .none d.page s x) (owner : Owner x u)
    (next : ∀ st z v, let id := s.mem.nextAllocId
      Running d .none d.page st z [buf a id] → Owner z u →
      Held z st (buf a id) x.next → (z.path id).reader v →
      run post st z 71 3 (heldSlots a d id (addr id))
        (ptrTags t u (x.next + 1) v)) :
    run post s x 71 1 (encoded a d) (stampTags t u) := by
  refine hold h owner ?_
  intro st y id live own kept reader
  have len : (numBytes a).length = 2 := rfl
  refine WriterSteps.read (x := y) (m := st.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (WriterArray.refDeref live.valid reader kept.lookup len
      (by decide) (by decide) rfl rfl rfl)
    rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  intro z ok more active
  have go := next st z y.next (live.extend ok more)
    (own.extend more) (kept.extend more) active
  refine runEq (s := st) (x := z) go ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

end RemoveTail

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u v : Nat} {id q root : Nat}
open WriterSpill (pointer)

abbrev copySlots (a : Plan) (d : Data) (id : Nat) :=
  stamp a d [slot (.slicePtr (pointer id) 2), .dead, addr id, .indirect ⟨id, 0⟩,
    .dead, .dead, .dead]

abbrev copyTags (t u q v : Nat) := (refs t u q).set 147 (tag v)

private theorem cast (h : Running d .none d.page s x [buf a id])
    (held : Held x s (buf a id) root) (reader : (x.path id).reader v)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      (y.path id).reader x.next →
      run post s y 71 5 (copySlots a d id) (copyTags t u q x.next)) :
    run post s x 71 3 (heldSlots a d id (addr id)) (ptrTags t u q v) := by
  let ls := heldSlots a d id (addr id)
  let ts := ptrTags t u q v
  let st := atFrame s {id := 1} x 0 71 3 ls ts
  have len : (numBytes a).length = 2 := rfl
  let ⟨y, step, ok, more, fresh⟩ := WriterArray.unsize
    (i := 148) (dst := 147) (tys := body_0.locals) (ls := ls) (ts := ts)
    h.valid reader held.lookup len (by decide) (by decide) rfl rfl rfl st rfl
  refine TbTrace.assign rfl rfl rfl rfl rfl step rfl
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := y) (next y ok more fresh) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev copied (a : Plan) (d : Data) (id : Nat) :=
  head a ([slot .unit, blank, slot (part 2 2), .dead, .dead, blank, .dead,
    addr id, .indirect ⟨id, 0⟩, .dead, .dead, .dead] ++ scratch d)

abbrev doneTags (t q : Nat) := (indexedTags t).set 149 (tag q)

abbrev pageWithCount (a : Plan) (d : Data) :=
  LeafEdit.write d.page 2 (numBytes a)

theorem record (h : Running d .none d.page s x)
    (owner : Owner x u) (bound : 4 ≤ d.page.length)
    (next : ∀ st y, let id := s.mem.nextAllocId
      Running d .none (pageWithCount a d) st y [buf a id] →
      Held y st (buf a id) x.next →
      run post st y 72 0 (copied a d id) (doneTags t (x.next + 1))) :
    run post s x 71 1 (encoded a d) (stampTags t u) := by
  refine spill h owner ?_
  intro st z v id live own held reader
  refine cast live held reader ?_
  intro w ok more active
  have outside : id ≠ 1 := Nat.ne_of_gt (Nat.lt_trans
    (by decide : 1 < 2) h.next)
  have saved := held.extend more
  have before := live.extend ok more
  refine before.copy (data := numBytes a) (k := 2) (own.extend more)
    (.inr active) saved.lookup outside bound
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl))
    rfl rfl rfl rfl (putLive rfl rfl) ?_
  intro y page' running keeps
  let st' := update st page'
  have go := next st' y running (saved.update outside keeps page')
  refine runEq (s := st') (x := y) go ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

end RemoveTail

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open EditTail (idle)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u : Nat} {id q root : Nat}

abbrev counted (a : Plan) (d : Data) :=
  head a (idle 12 (scratch d))

private abbrev retired (a : Plan) (d : Data) (id : Nat) :=
  head a ([slot .unit, .dead, slot (part 2 2), .dead, .dead, .dead, .dead,
    addr id, .dead, .dead, .dead, .dead] ++ scratch d)

private theorem close
    (next : run post s x 72 6 (counted a d) savedRef) :
    run post s x 72 3 (retired a d id) (doneTags t q) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem retire (h : Running d .none page s x [buf a id])
    (kept : Held x s (buf a id) root) (fresh : 2 < id)
    (next : ∀ st y, Running d .none page st y →
      run post st y 72 6 (counted a d) savedRef) :
    run post s x 72 0 (copied a d id) (doneTags t q) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine h.dead kept rfl rfl fresh rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _) ?_
  intro y live _
  let st := dispose s (buf a id)
  have ok := live.collected
  have go := close (id := id) (t := t) (q := q) (next st y ok)
  refine runEq (s := st) (x := y) go ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem writeCount (h : Running d .none d.page s x)
    (tip : (x.path 1).tip = 2) (pos : 1 ≤ a.n)
    (small : a.n < 65536)
    (bound : 4 ≤ d.page.length)
    (next : ∀ st y, Running d .none (pageWithCount a d) st y →
      run post st y 72 6 (counted a d) savedRef) :
    run post s x 52 7 (slots a) tags := by
  refine select h tip pos small bound ?_
  intro y t u hy own
  refine encode (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small) (record hy own bound ?_)
  intro st z id hz kept
  exact retire hz kept hy.next next

end RemoveTail

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open EditTail (idle blank)

variable {d : Data} {a : Plan} {page : Bytes}

-- Local 364 is dead to the suffix. Locals 365 through 369 each cache
-- the page reference for a separate mutable borrow.
abbrev views (d : Data) (n : Nat) :=
  blank :: (List.replicate n (slot (view d.page)) ++
    List.replicate (11 - n) blank)

abbrev savedTags (n : Nat) : TbTrace.Tags :=
  .none :: tag 3 :: (List.replicate 363 .none ++
    List.replicate n (tag 2) ++ List.replicate (11 - n) .none)

abbrev keyTable (a : Plan) (dst : Nat) (rest : Slots) :=
  head a (idle 12 (slot (word dst) :: idle 3 (blank :: blank :: slot (word a.afterKey) ::
    idle 4 (blank :: blank :: blank :: slot (word a.value) :: idle 4 (
    blank :: blank :: idle 3 (blank :: blank :: rest))))))

abbrev valueBase (a : Plan) (dst : Nat) (rest : Slots) :=
  keyTable a dst (idle 9 (blank :: blank :: idle 32 (rest)))

abbrev valueTable (a : Plan) (dst : Nat) (rest : Slots) :=
  valueBase a dst (slot (word a.afterValue) :: idle 4 (blank :: blank :: idle 4 (blank ::
    blank :: blank :: slot (word a.row.key.start) :: rest)))

abbrev precedingKey (a : Plan) (dst : Nat) (rest : Slots) :=
  valueTable a dst (idle 9 (blank :: blank :: rest))

abbrev keyBase (a : Plan) (dst : Nat) (rest : Slots) :=
  precedingKey a dst (slot (word a.preceding) :: idle 6 (blank :: .dead :: blank :: blank ::
    blank :: idle 32 (rest)))

abbrev keyData (a : Plan) (dst : Nat) (rest : Slots) :=
  keyBase a dst (slot (word a.row.key.stop) :: slot (word a.row.value.start) :: rest)

abbrev precedingValue (a : Plan) (dst : Nat) (rest : Slots) :=
  keyData a dst (idle 9 (blank :: blank :: rest))

abbrev valueData (a : Plan) (dst : Nat) (rest : Slots) :=
  precedingValue a dst (slot (word a.precedingData) :: idle 7 (blank :: .dead :: blank ::
    blank :: blank :: idle 3 (blank :: blank :: idle 32 (rest))))

abbrev finalData (a : Plan) (rest : Slots) :=
  valueData a a.third (slot (word a.row.value.stop) :: slot (word a.limit) :: rest)

abbrev at223 (rest : Slots) :=
  temp223 (temp249 (temp293 (temp306 (idle 8 rest))))

abbrev at249 (rest : Slots) := temp249 (temp293 (temp306 (idle 8 rest)))

abbrev at293 (rest : Slots) := temp293 (temp306 (idle 8 rest))

abbrev at306 (rest : Slots) := temp306 (idle 8 rest)

abbrev rangeSlot (start stop : Nat) :=
  slot (.range (UInt64.ofNat start) (UInt64.ofNat stop))

end RemoveTail
