-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditTailSpec
import EditBlit
import EditSlice
import GuardConvert
import EditReturn
import WriterSource

namespace EditTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {a : Plan}
  {dst : Nat}

def diff (a : Plan) := LeafEdit.delta a.old a.data.length

noncomputable def startCopy (a : Plan) (dst : Nat) :=
  (slots a).set 93 (saved (word dst))

abbrev run (post : TerminalOut → Prop) (s : StateTb) (x : Heap)
    (bb stmt : Nat) (ls : Slots) (ts : TbTrace.Tags) :=
  Runs (api 0) tbProgramMeta post (atFrame s {id := 1} x 0 bb stmt ls ts)

noncomputable abbrev regs (a : Plan) (xs : Slots) :=
  prefixSlots a (xs ++ (blank :: idle 8 (blank :: idle 10
    [blank, .dead, blank, blank, blank, blank, blank, blank])))

noncomputable abbrev fromStart (a : Plan) :=
  regs a [blank, blank, blank, blank, blank, slot (word a.start), .dead]

private theorem setup (lo : a.start < 2 ^ 63)
    (next : run post s x 38 14 (fromStart a) tags) :
    run post s x 38 7 (slots a) tags := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl
    (word_ok (Nat.lt_trans lo (by decide))) (putLive rfl rfl) rfl ?_
  exact next

noncomputable abbrev converted (a : Plan) :=
  regs a [blank, blank, blank, slot (EditSigned.signed (Int.ofNat a.start)),
    blank, .dead, .dead]

private theorem convert (lo : a.start < 2 ^ 63)
    (next : run post s x 41 0 (converted a) tags) :
    run post s x 38 14 (fromStart a) tags := by
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl rfl) rfl rfl
    (GuardConvert.toSigned _ _ lo rfl rfl) rfl
    (EditSigned.result_ok (EditSigned.signed_ok _)) (putLive rfl rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl rfl) rfl rfl
    (EditSigned.resultUnwrap _ _ (EditSigned.signed_ok _) rfl) rfl
    (EditSigned.signed_ok _) (putLive rfl rfl) ?_
  exact next

noncomputable abbrev sumSlots (a : Plan) (dst : Nat) :=
  prefixSlots a ([blank, blank, slot (EditSigned.signed (Int.ofNat dst)),
    .dead, .dead, .dead, .dead, blank] ++ idle 8 (blank :: idle 10
    [blank, .dead, blank, blank, blank, blank, blank, blank]))

private theorem signedAdd (lo : a.start < 2 ^ 63) (hi : dst < 2 ^ 63)
    (hd : EditExec.Signed (diff a))
    (sum : Int.ofNat a.start + diff a = Int.ofNat dst)
    (next : run post s x 42 3 (sumSlots a dst) tags) :
    run post s x 41 0 (converted a) tags := by
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl
    (EditSigned.signed_ok _) (putLive rfl rfl) rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (EditSigned.addRvalue rfl rfl (EditSigned.addWord lo hd hi sum))
    (EditSigned.pair_ok _) (putLive rfl rfl) rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl
    (EditSigned.signed_ok _) (putLive rfl rfl) rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact next

private theorem back (hi : dst < 2 ^ 63)
    (next : run post s x 44 1 (startCopy a dst) tags) :
    run post s x 42 3 (sumSlots a dst) tags := by
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl rfl) rfl rfl
    (GuardConvert.toWord _ _ hi rfl rfl) rfl
    (EditSigned.result_ok (word_ok (Nat.lt_trans hi (by decide))))
    (putLive rfl rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl rfl) rfl rfl
    (EditSigned.resultUnwrap _ _ (word_ok (Nat.lt_trans hi (by decide))) rfl)
    rfl (word_ok (Nat.lt_trans hi (by decide))) (putLive rfl rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact next

theorem dest (lo : a.start < 2 ^ 63) (hi : dst < 2 ^ 63)
    (hd : EditExec.Signed (diff a))
    (sum : Int.ofNat a.start + diff a = Int.ofNat dst)
    (next : run post s x 44 1 (startCopy a dst) tags) :
    run post s x 38 7 (slots a) tags := by
  exact setup lo (convert lo (signedAdd lo hi hd sum (back hi next)))

end EditTail

namespace EditTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {dst : Nat} {page : Bytes} {t : Nat}
open WriterEntry (byte slice)
open LeafInput (arg)

-- Locals 101..106 receive the arguments to copy_within. The compiler
-- keeps a copy of the page reference in local 124.
noncomputable abbrev shifting (a : Plan) (d : Data) (dst : Nat) (xs : Slots) :=
  prefixSlots a (slot (word dst) :: idle 6 (blank :: (xs ++
    (.dead :: .dead :: blank :: idle 10
      [blank, .dead, blank, blank, slot (view d.page), blank,
      blank, blank]))))

abbrev whole (t : Nat) := (tags.set 124 (tag 2)).set 102 (tag t)
noncomputable abbrev borrowed (a : Plan) (d : Data) (dst : Nat) :=
  shifting a d dst [slot .unit, slot (view d.page), .dead, .dead, .dead, .dead]

private theorem pageLoan (h : Running d (.one a.data) d.page s x)
    (tip : (x.path 1).tip = 2)
    (next : ∀ y t, Running d (.one a.data) d.page s y → Owner y t →
      run post s y 44 5 (borrowed a d dst) (whole t)) :
    run post s x 44 1 (startCopy a dst) tags := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  have pageRef := EditSlice.pageRef h.ready h.backing h.length
  refine EditSlice.copy (mode := .mut) h.ready (h.live tip) pageRef
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (putLive rfl rfl) ?_
  intro y valid grows
  have hy := h.extend valid grows
  refine hy.reborrow (k := 0) (n := d.page.length) hy.owner
    (Nat.le_of_eq ((Nat.zero_add _).trans h.length.symm))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (putLive rfl rfl) ?_
  intro z hz full unchanged
  exact next z y.next hz full

noncomputable abbrev ends (a : Plan) (d : Data) (dst : Nat) :=
  shifting a d dst [slot .unit, slot (view d.page), blank,
    slot (word a.start), slot (word a.stop), .dead]

private theorem load (lo : a.start < 2 ^ 64) (hi : a.stop < 2 ^ 64)
    (next : run post s x 44 10 (ends a d dst) (whole t)) :
    run post s x 44 5 (borrowed a d dst) (whole t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok lo)
    (putLive rfl rfl) rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok hi)
    (putLive rfl rfl) rfl ?_
  exact next

noncomputable abbrev toCopy (a : Plan) (d : Data) (dst : Nat) :=
  shifting a d dst [slot .unit, slot (view d.page),
    slot (.range (UInt64.ofNat a.start) (UInt64.ofNat a.stop)),
    .dead, .dead, slot (word dst)]

private theorem range (lo : a.start < 2 ^ 64) (hi : a.stop < 2 ^ 64)
    (hk : dst < 2 ^ 64)
    (next : run post s x 44 15 (toCopy a d dst) (whole t)) :
    run post s x 44 10 (ends a d dst) (whole t) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange lo hi (moved rfl rfl rfl rfl)
      (moved rfl rfl rfl rfl)) rfl (putLive rfl rfl) rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok hk)
    (putLive rfl rfl) rfl ?_
  exact next

theorem toRange (h : Running d (.one a.data) d.page s x)
    (tip : (x.path 1).tip = 2)
    (lo : a.start < 2 ^ 64) (hi : a.stop < 2 ^ 64)
    (hk : dst < 2 ^ 64)
    (next : ∀ y t, Running d (.one a.data) d.page s y → Owner y t →
      run post s y 44 15 (toCopy a d dst) (whole t)) :
    run post s x 44 1 (startCopy a dst) tags :=
  pageLoan h tip fun y t hy owner =>
    load lo hi (range lo hi hk (next y t hy owner))

end EditTail

namespace EditTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {dst : Nat} {page : Bytes} {t : Nat}
open WriterEntry (byte slice)
open LeafInput (arg)

noncomputable abbrev shifted (a : Plan) (d : Data) (dst : Nat) :=
  LeafEdit.copyWithin d.page a.start a.stop dst

noncomputable abbrev consumed (a : Plan) (d : Data) (dst : Nat) :=
  shifting a d dst [slot .unit, blank, blank, .dead, .dead, blank]

abbrev keepPage := tags.set 124 (tag 2)

private theorem copy (h : Running d (.one a.data) d.page s x)
    (owner : Owner x t) (order : a.start ≤ a.stop) (stop : a.stop ≤ d.page.length)
    (room : dst + (a.stop - a.start) ≤ d.page.length)
    (next : ∀ y, let page' := shifted a d dst
      Running d (.one a.data) page' (update s page') y →
      run post (update s page') y 45 0 (consumed a d dst) keepPage) :
    run post s x 44 15 (toCopy a d dst) (whole t) := by
  refine h.within owner order stop room rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl)))
    rfl rfl rfl rfl (putLive rfl rfl) ?_
  intro y page' live kept
  exact next y live

noncomputable abbrev afterCopy (a : Plan) (d : Data) (dst : Nat) :=
  shifting a d dst (idle 6 [])

theorem cleanup
    (next : run post s x 45 4 (afterCopy a d dst) keepPage) :
    run post s x 45 0 (consumed a d dst) keepPage := by
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact next

structure Room (a : Plan) (dst : Nat) (page : Bytes) : Prop where
  order : a.start ≤ a.stop
  stop : a.stop ≤ page.length
  size : a.data.length ≤ dst
  cap : dst + (a.stop - a.start) ≤ page.length

theorem Room.limit (h : Room a dst page) : dst ≤ page.length :=
  Nat.le_trans (Nat.le_add_right _ _) h.cap

theorem moveBytes (h : Running d (.one a.data) d.page s x)
    (tip : (x.path 1).tip = 2) (r : Room a dst d.page)
    (hd : EditExec.Signed (diff a))
    (sum : Int.ofNat a.start + diff a = Int.ofNat dst)
    (next : ∀ y, let page' := shifted a d dst
      Running d (.one a.data) page' (update s page') y →
      run post (update s page') y 45 4 (afterCopy a d dst) keepPage) :
    run post s x 38 7 (slots a) tags := by
  have cc := Nat.lt_of_le_of_lt r.stop h.small
  have lo := Nat.lt_of_le_of_lt r.order cc
  have hi := Nat.lt_of_le_of_lt r.limit h.small
  have gt : 9223372036854775808 < 2 ^ 64 := by decide
  exact dest lo hi hd sum (toRange h tip (Nat.lt_trans lo gt)
    (Nat.lt_trans cc gt) (Nat.lt_trans hi gt) fun y t hy owner =>
      copy hy owner r.order r.stop r.cap fun z hz => cleanup (next z hz))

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

theorem source {data : Bytes} (h : Running d (.one data) page s x) :
    findAllocation 3 s.mem.allocations =
      some ⟨3, 0, .shared, storage data, true⟩ := by
  let ⟨_, _, eq⟩ := h.allocs
  rw [eq]
  rfl

theorem sourceTag {data : Bytes} (h : Running d (.one data) page s x) :
    (x.path 3).reader 5 :=
  h.shared 3 (by decide) (Nat.le_refl _)

noncomputable abbrev writing (a : Plan) (k : Nat)
    (size : LocalSlot) (rest : Slots) :=
  prefixSlots a (slot (word k) :: idle 6 (blank :: idle 6
    (size :: .dead :: blank :: rest)))

noncomputable abbrev lastSlots (d : Data) :=
  idle 10 [blank, .dead, blank, blank, slot (view d.page), blank,
      blank, blank]

noncomputable abbrev measured (a : Plan) (d : Data) (dst : Nat) :=
  writing a dst (slot (word a.data.length)) (lastSlots d)

theorem measure (h : Running d (.one a.data) page s x)
    (small : a.data.length < 2 ^ 63)
    (next : ∀ y, Running d (.one a.data) page s y →
      run post s y 46 1 (measured a d dst) keepPage) :
    run post s x 45 4 (afterCopy a d dst) keepPage := by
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
  exact next z hz

abbrev offset (a : Plan) (dst : Nat) := dst - a.data.length

theorem subtract (size : a.data.length ≤ dst) (hi : dst < 2 ^ 64)
    (next : run post s x 47 2 (writing a (offset a dst) .dead (lastSlots d))
      keepPage) :
    run post s x 46 1 (measured a d dst) keepPage := by
  have count := Nat.lt_of_le_of_lt size hi
  have pos := Nat.lt_of_le_of_lt (Nat.sub_le dst a.data.length) hi
  refine TbTrace.assign rfl rfl rfl rfl rfl (binary rfl rfl (sub hi count size))
    (pair_ok pos) (putLive rfl rfl) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok pos)
    (putLive rfl rfl) rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact next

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

noncomputable abbrev window (a : Plan) (d : Data) (k : Nat) (args : Slots) :=
  writing a k .dead ([slot .unit, blank, blank, slot (view d.page)] ++
    args ++ [blank, .dead, blank, blank, slot (view d.page), slot (view d.page),
      blank, blank])

abbrev both := keepPage.set 125 (tag 2)
abbrev target (t : Nat) := both.set 113 (tag t)

private theorem borrow (live : Running d (.one a.data) page s x)
    (next : ∀ y t, Running d (.one a.data) page s y → Owner y t →
      run post s y 47 8 (window a d k (idle 6 [])) (target t)) :
    run post s x 47 2 (writing a k .dead (lastSlots d)) keepPage := by
  let ⟨h, tip⟩ := live.resetPage
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  have pageRef := EditSlice.pageRef h.ready h.backing h.length
  refine EditSlice.copy (mode := .mut) h.ready (h.live tip) pageRef
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (putLive rfl rfl) ?_
  intro y valid grows
  have hy := h.extend valid grows
  refine hy.reborrow (k := 0) (n := d.page.length) hy.owner
    (Nat.le_of_eq ((Nat.zero_add _).trans h.length.symm))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (putLive rfl rfl) ?_
  intro z hz full unchanged
  exact next z y.next hz full

noncomputable abbrev firstBound (a : Plan) (d : Data) (k : Nat) :=
  window a d k [blank, slot (word k), .dead, .dead, .dead, .dead]

private theorem beginRange (fit : k < 2 ^ 64)
    (next : run post s x 47 11 (firstBound a d k) (target t)) :
    run post s x 47 8 (window a d k (idle 6 [])) (target t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok fit)
    (putLive rfl rfl) rfl ?_
  exact next

noncomputable abbrev secondBound (a : Plan) (d : Data) (k : Nat) :=
  window a d k [blank, slot (word k), blank, slot (word k), .dead, .dead]

private theorem stopRange (fit : k < 2 ^ 64)
    (next : run post s x 47 14 (secondBound a d k) (target t)) :
    run post s x 47 11 (firstBound a d k) (target t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok fit)
    (putLive rfl rfl) rfl ?_
  exact next

theorem windowStart (live : Running d (.one a.data) page s x)
    (fit : k < 2 ^ 64)
    (next : ∀ y t, Running d (.one a.data) page s y → Owner y t →
      run post s y 47 14 (secondBound a d k) (target t)) :
    run post s x 47 2 (writing a k .dead (lastSlots d)) keepPage :=
  borrow live fun y t hy own =>
    beginRange fit (stopRange fit (next y t hy own))

end EditTail
