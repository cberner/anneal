-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TailBorrow
import EditStart

namespace EditTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t : Nat}
open WriterEntry (byte slice)
open LeafInput (arg)
variable {k : Nat}

noncomputable abbrev sized (a : Plan) (d : Data) (k : Nat) :=
  window a d k [blank, slot (word k), blank, slot (word k),
    slot (word a.data.length), .dead]

private theorem length (h : Running d (.one a.data) page s x)
    (owner : Owner x t) (small : a.data.length < 2 ^ 63)
    (next : ∀ y, Running d (.one a.data) page s y → Owner y t →
      run post s y 48 1 (sized a d k) (target t)) :
    run post s x 47 14 (secondBound a d k) (target t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafSlice.refDeref h.valid (.inr (sourceTag h))
      (LeafTypes.sliceRef (source h) small) rfl rfl rfl)
    rfl (putLive rfl rfl) rfl ?_
  intro y ok more active
  have hy := h.extend ok more
  refine WriterSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl) rfl rfl rfl
    (WriterSource.length ok (source h) small active _)
    (word_ok (Nat.lt_trans small (by decide))) (putLive rfl rfl) ?_
  intro z valid kept
  have hz := hy.extend valid kept
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact next z hz ((owner.extend more).extend kept)

noncomputable abbrev bounds (a : Plan) (d : Data) (k : Nat) :=
  window a d k [blank, slot (word k), slot (word (k + a.data.length)),
    .dead, .dead, .dead]

private theorem addLength (lo : k < 2 ^ 64) (hi : k + a.data.length < 2 ^ 64)
    (next : run post s x 49 3 (bounds a d k) (target t)) :
    run post s x 48 1 (sized a d k) (target t) := by
  have len := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hi
  refine TbTrace.assign rfl rfl rfl rfl rfl (binary rfl rfl (add lo len hi))
    (pair_ok hi) (putLive rfl rfl) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok hi)
    (putLive rfl rfl) rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact next

noncomputable abbrev indexing (a : Plan) (d : Data) (k : Nat) :=
  window a d k [slot (.range (UInt64.ofNat k) (UInt64.ofNat (k + a.data.length))),
    .dead, .dead, .dead, .dead, .dead]

private theorem makeRange (lo : k < 2 ^ 64) (hi : k + a.data.length < 2 ^ 64)
    (next : run post s x 49 6 (indexing a d k) (target t)) :
    run post s x 49 3 (bounds a d k) (target t) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange lo hi (moved rfl rfl rfl rfl)
      (moved rfl rfl rfl rfl)) rfl (putLive rfl rfl) rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact next

theorem windowEnd (h : Running d (.one a.data) page s x)
    (owner : Owner x t) (bound : k + a.data.length ≤ page.length)
    (next : ∀ y, Running d (.one a.data) page s y → Owner y t →
      run post s y 49 6 (indexing a d k) (target t)) :
    run post s x 47 14 (secondBound a d k) (target t) := by
  have room := Nat.lt_of_le_of_lt bound h.small
  have hi := Nat.lt_trans room (by decide : 9223372036854775808 < 2 ^ 64)
  have lo := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi
  exact length h owner (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) room)
    fun y hy own => addLength lo hi (makeRange lo hi (next y hy own))

end EditTail

namespace EditTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t : Nat}
open WriterEntry (byte slice)
open LeafInput (arg)
variable {k : Nat}

-- The indexed view is kept in 112. The mutable reborrow in 111 and
-- shared reborrow in 121 are consumed by copy_from_slice.
noncomputable abbrev finalSlots (a : Plan) (d : Data) (k : Nat)
    (xs : Slots) (src : LocalSlot) :=
  writing a k .dead (xs ++ idle 5 [blank, src, blank, blank,
    slot (view d.page), slot (view d.page), blank, blank])

noncomputable abbrev indexed (a : Plan) (d : Data) (k : Nat) :=
  finalSlots a d k [slot .unit, blank, slot (part k a.data.length),
    blank, blank] .dead

abbrev indexedTags (t : Nat) := both.set 112 (tag t)

private theorem index (h : Running d (.one a.data) page s x)
    (owner : Owner x t) (bound : k + a.data.length ≤ page.length)
    (next : ∀ y u, Running d (.one a.data) page s y → Owner y u →
      run post s y 50 0 (indexed a d k) (indexedTags u)) :
    run post s x 49 6 (indexing a d k) (target t) := by
  refine h.index (us := indexedTags) owner bound rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl))
    rfl rfl rfl rfl (fun _ => putLive rfl rfl) ?_
  intro y u hy own _
  exact next y u hy own

noncomputable abbrev writeArgs (a : Plan) (d : Data) (k : Nat)
    (src : LocalSlot) :=
  let view := slot (part k a.data.length)
  finalSlots a d k [slot .unit, view, view, .dead, .dead] src

abbrev argTags (t u : Nat) := (indexedTags t).set 111 (tag u)

private theorem destination (h : Running d (.one a.data) page s x)
    (owner : Owner x t) (bound : k + a.data.length ≤ page.length)
    (next : ∀ y u, Running d (.one a.data) page s y → Owner y u →
      run post s y 50 4 (writeArgs a d k blank) (argTags t u)) :
    run post s x 50 0 (indexed a d k) (indexedTags t) := by
  refine h.reborrow owner bound rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (putLive rfl rfl) ?_
  intro y hy own _
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  exact next y x.next hy own

theorem prepare (h : Running d (.one a.data) page s x)
    (bound : k + a.data.length ≤ page.length)
    (next : ∀ y t u, Running d (.one a.data) page s y → Owner y u →
      run post s y 50 4 (writeArgs a d k blank) (argTags t u)) :
    run post s x 47 2 (writing a k .dead (lastSlots d)) keepPage := by
  have small := Nat.lt_trans (Nat.lt_of_le_of_lt bound h.small)
    (by decide : 9223372036854775808 < 2 ^ 64)
  have pos := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) small
  refine windowStart h pos fun y t hy own => windowEnd hy own bound ?_
  intro z hz oz
  exact index hz oz bound fun w v hw ow =>
    destination hw ow bound fun b u hb ob => next b v u hb ob

end EditTail

namespace EditTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t : Nat}
open WriterEntry (byte slice)
open LeafInput (arg)
variable {k : Nat}
variable {u v : Nat}

noncomputable abbrev written (a : Plan) (d : Data) (k : Nat) :=
  finalSlots a d k [slot .unit, blank, slot (part k a.data.length),
    .dead, .dead] blank

abbrev copyTags (t u v : Nat) := (argTags t u).set 121 (tag v)

private theorem fill (h : Running d (.one a.data) page s x)
    (owner : Owner x u) (reader : (x.path 3).reader v)
    (bound : k + a.data.length ≤ page.length)
    (next : ∀ y, let page' := LeafEdit.write page k a.data
      Running d (.one a.data) page' (update s page') y →
      run post (update s page') y 51 0 (written a d k) (indexedTags t)) :
    run post s x 50 5 (writeArgs a d k (slot (arg 3 a.data)))
      (copyTags t u v) := by
  refine h.copy owner (.inr reader) (source h) (by decide) bound
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl))
    rfl rfl rfl rfl (putLive rfl rfl) ?_
  intro y page' live _
  exact next y live

theorem copyValue (h : Running d (.one a.data) page s x)
    (owner : Owner x u) (bound : k + a.data.length ≤ page.length)
    (next : ∀ y, let page' := LeafEdit.write page k a.data
      Running d (.one a.data) page' (update s page') y →
      run post (update s page') y 51 0 (written a d k) (indexedTags t)) :
    run post s x 50 4 (writeArgs a d k blank) (argTags t u) := by
  have small := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) bound)
    h.small
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafSlice.refDeref h.valid (.inr (sourceTag h))
      (LeafTypes.sliceRef (source h) small) rfl rfl rfl)
    rfl (putLive rfl rfl) rfl ?_
  intro y ok more active
  have hy := h.extend ok more
  exact fill (s := s) hy (owner.extend more) active bound next

end EditTail

namespace EditTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t : Nat}
open WriterEntry (byte slice)
open LeafInput (arg)
variable {k : Nat}

noncomputable abbrev ready (a : Plan) (d : Data) (k : Nat) :=
  writing a k .dead (idle 10 [blank, .dead, blank, blank,
    slot (view d.page), slot (view d.page), blank, blank])

private theorem unload (next : run post s x 51 5 (ready a d k) both) :
    run post s x 51 0 (written a d k) (indexedTags t) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl rfl (putLive rfl rfl) rfl ?_
  exact next

noncomputable abbrev finalFrame (a : Plan) (d : Data) :=
  slot .unit :: slot (.ptr LeafInput.builder) :: slot (word a.index) ::
  slot (arg 3 a.data) :: idle 96 (blank :: idle 8 (blank :: idle 10
    [blank, .dead, blank, blank, slot (view d.page), slot (view d.page),
      blank, blank]))

private theorem release (next : run post s x 51 12 (finalFrame a d) both) :
    run post s x 51 5 (ready a d k) both := by
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact next

theorem finish (h : Running d (.one a.data) page s x) :
    run (EditReturn.post (EditInput.caller page d.bs (.one a.data)))
      s x 51 0 (written a d k) (indexedTags t) := by
  apply unload
  apply release
  exact EditReturn.finish (s := s) (x := x) (fn := 0) (pc := 51) (stmt := 12)
    (ls := finalFrame a d) (ts := both) h rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl (fun _ => rfl)

end EditTail

namespace EditTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {dst : Nat} {page : Bytes}
open WriterEntry (byte slice)
open LeafInput (arg)

-- The overlap-safe move was proved against the bytes before the copy.
-- This last write consumes the entire shared value slice, including
-- the zero-length case.
private theorem write (h : Running d (.one a.data) page s x)
    (size : a.data.length ≤ dst) (fit : dst ≤ page.length) :
    let out := LeafEdit.write page (offset a dst) a.data
    run (EditReturn.post (EditInput.caller out d.bs (.one a.data)))
      s x 45 4 (afterCopy a d dst) keepPage := by
  intro out
  have cap := Nat.lt_of_le_of_lt fit h.small
  have small := Nat.lt_of_le_of_lt size cap
  have bound : offset a dst + a.data.length ≤ page.length := by
    rw [offset, Nat.sub_add_cancel size]
    exact fit
  refine measure h small ?_
  intro y hy
  refine subtract size (Nat.lt_trans cap (by decide)) ?_
  refine prepare hy bound ?_
  intro z q u hz own
  refine copyValue hz own bound ?_
  intro w page' hw
  exact finish hw

theorem prove {kw vw : Option Nat} {bs : List AllocByte}
    (stored : EditShape.Stored kw vw page bs)
    (idx : a.index < 2 ^ 64) (r : Room a dst page)
    (hd : EditExec.Signed (diff a))
    (sum : Int.ofNat a.start + diff a = Int.ofNat dst) :
    let out := LeafEdit.write (LeafEdit.copyWithin page a.start a.stop dst)
      (offset a dst) a.data
    Replaced a bs page out := by
  intro out
  have small := Nat.lt_of_le_of_lt (Nat.le_trans r.size r.limit) stored.small
  refine EditStart.replaceFrom stored a idx small ?_
  intro initial y live tip
  refine moveBytes live tip r hd sum ?_
  intro z moved after
  exact write after r.size (after.length.symm ▸ r.limit)

end EditTail
