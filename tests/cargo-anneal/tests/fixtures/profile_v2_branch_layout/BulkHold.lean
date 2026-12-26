-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BulkTailSpec
import EditBlit
import EditSlice
import WriterSource
import WriterSlots
import WriterArray
import EditSigned
import EditTemp

namespace BulkTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop}

abbrev run (post : TerminalOut → Prop) (s : StateTb) (x : Heap)
    (bb stmt : Nat) (ls : Slots) (ts : TbTrace.Tags) :=
  Runs (entryProgForBody program 13) tbProgramMeta post
    (atFrame s {id := 1} x 13 bb stmt ls ts)

theorem runEq {ls ls' : Slots} {ts ts' : TbTrace.Tags} {bb stmt : Nat}
    (next : run post s x bb stmt ls' ts')
    (slotsEq : ls = ls') (tagsEq : ts = ts') :
    run post s x bb stmt ls ts := by
  rw [slotsEq, tagsEq]
  exact next

end BulkTail

namespace BulkTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t : Nat}

abbrev head (a : Plan) (last : Slots) :=
  prefixSlots a last

abbrev countStart (a : Plan) :=
  head a (idle 12 (List.replicate 16 blank))

abbrev countPage (a : Plan) (d : Data) :=
  head a (slot .unit :: blank :: blank :: slot (view d.page) :: idle 8
    (List.replicate 9 blank ++ [slot (view d.page)] ++ List.replicate 6 blank))

abbrev savedRef := tags.set 271 (tag 2)
abbrev countTags (t : Nat) := savedRef.set 253 (tag t)

theorem pageLoan (h : Running d .none d.page s x)
    (tip : (x.path 1).tip = 2)
    (next : ∀ y t, Running d .none d.page s y → Owner y t →
      run post s y 98 8 (countPage a d) (countTags t)) :
    run post s x 98 2 (countStart a) tags := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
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
  refine runEq (s := s) (x := z) (bb := 98) (stmt := 8)
    (next z y.next hz full) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

end BulkTail

namespace BulkTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u v : Nat}

abbrev scratch (d : Data) :=
  List.replicate 9 blank ++ [slot (view d.page)] ++ List.replicate 6 blank

abbrev countArgs (a : Plan) (d : Data) (view range : LocalSlot) :=
  head a (slot .unit :: blank :: blank :: view :: range :: idle 7 (scratch d))

abbrev indexed (a : Plan) (d : Data) :=
  head a (slot .unit :: blank :: slot (part 2 2) ::
    blank :: blank :: idle 7 (scratch d))

abbrev indexedTags (t : Nat) := savedRef.set 252 (tag t)

private theorem range (next : run post s x 98 10
    (countArgs a d (slot (view d.page)) (slot (.range 2 4))) (countTags t)) :
    run post s x 98 8 (countPage a d) (countTags t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem index (h : Running d .none d.page s x)
    (owner : Owner x t) (bound : 4 ≤ d.page.length)
    (next : ∀ y u, Running d .none d.page s y → Owner y u →
      run post s y 99 0 (indexed a d) (indexedTags u)) :
    run post s x 98 10 (countArgs a d (slot (view d.page))
      (slot (.range 2 4))) (countTags t) := by
  let moved := ((countTags t).set 253 .none).set 254 .none
  refine h.index (k := 2) (n := 2)
    (us := fun u => moved.set 252 (tag u)) owner bound
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl))
    rfl rfl rfl rfl (fun _ => putLive rfl rfl) ?_
  intro y u hy own _
  refine runEq (s := s) (x := y) (next y u hy own) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev stamp (a : Plan) (d : Data) (args : Slots) :=
  head a (slot .unit :: slot (part 2 2) :: slot (part 2 2) ::
    .dead :: .dead :: (args ++ scratch d))

abbrev stampTags (t u : Nat) := (indexedTags t).set 251 (tag u)

private theorem borrow (h : Running d .none d.page s x)
    (owner : Owner x t) (bound : 4 ≤ d.page.length)
    (next : ∀ y u, Running d .none d.page s y → Owner y u →
      run post s y 99 3 (stamp a d (idle 7 [])) (stampTags t u)) :
    run post s x 99 0 (indexed a d) (indexedTags t) := by
  refine h.reborrow (k := 2) (n := 2) owner bound rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (putLive rfl rfl) ?_
  intro y hy own _
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := y) (next y x.next hy own) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem select (h : Running d .none d.page s x)
    (tip : (x.path 1).tip = 2)
    (bound : 4 ≤ d.page.length)
    (next : ∀ y t u, Running d .none d.page s y → Owner y u →
      run post s y 99 3 (stamp a d (idle 7 [])) (stampTags t u)) :
    run post s x 98 2 (slots a) tags := by
  refine pageLoan h tip ?_
  intro y t hy own
  exact range (index hy own bound fun z u hz oz => borrow hz oz bound
    fun w v hw ow => next w u v hw ow)

end BulkTail

namespace BulkTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {t u : Nat}

private abbrev buffer (a : Plan) (d : Data) :=
  stamp a d [blank, blank, blank, blank, blank, blank, .dead]

private abbrev before (a : Plan) (d : Data) :=
  stamp a d [blank, blank, blank, blank, blank, blank, slot (word (a.n - a.removed))]

private abbrev after (a : Plan) (d : Data) :=
  stamp a d [blank, blank, blank, blank, slot (WriterArray.half (a.n - a.removed)),
    blank, .dead]

abbrev encoded (a : Plan) (d : Data) :=
  stamp a d [blank, blank, blank, slot (arrayVal (little 2 (a.n - a.removed))),
    .dead, .dead, .dead]

private theorem storage
    (next : run post s x 99 9 (buffer a d) (stampTags t u)) :
    run post s x 99 3 (stamp a d (idle 7 [])) (stampTags t u) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem countArg (small : a.n - a.removed < 65536)
    (next : run post s x 99 11 (before a d) (stampTags t u)) :
    run post s x 99 9 (buffer a d) (stampTags t u) := by
  have fit := Nat.lt_trans small (by decide : 65536 < 2 ^ 64)
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private abbrev wrapped (a : Plan) (d : Data) :=
  stamp a d [blank, blank, blank, blank, blank,
    slot (EditSigned.success (WriterArray.half (a.n - a.removed))), blank]

private theorem convert (small : a.n - a.removed < 65536)
    (next : run post s x 100 0 (wrapped a d) (stampTags t u)) :
    run post s x 99 11 (before a d) (stampTags t u) := by
  have ok := SharedArray.int_ok .i16 small
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl rfl) rfl rfl
    (WriterArray.count _ _ small) rfl
    (EditSigned.result_ok ok) (putLive rfl rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem narrow (small : a.n - a.removed < 65536)
    (next : run post s x 101 0 (after a d) (stampTags t u)) :
    run post s x 100 0 (wrapped a d) (stampTags t u) := by
  have ok := SharedArray.int_ok .i16 small
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl rfl) rfl rfl
    (EditSigned.resultUnwrap _ _ ok rfl) rfl ok (putLive rfl rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem encode (small : a.n - a.removed < 65536)
    (next : run post s x 102 1 (encoded a d) (stampTags t u)) :
    run post s x 99 3 (stamp a d (idle 7 [])) (stampTags t u) := by
  refine storage (countArg small (convert small (narrow small ?_)))
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl rfl) rfl rfl
    (WriterArray.countBytes _ _ small) rfl
    (SharedArray.array_ok _ _) (putLive rfl rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

end BulkTail

namespace BulkTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t u v : Nat} {id q : Nat}
open WriterSpill (allocation pointer)

abbrev numBytes (a : Plan) := little 2 (a.n - a.removed)

abbrev buf (a : Plan) (id : Nat) :=
  allocation id ⟨2, 0⟩ (PageInput.storage (numBytes a))

abbrev addr (id : Nat) := slot (.ptr (pointer id))

abbrev refs (t u q : Nat) := (stampTags t u).set 257 (tag q)

abbrev heldSlots (a : Plan) (d : Data) (id : Nat) (dest : LocalSlot) :=
  stamp a d [blank, dest, addr id, .indirect ⟨id, 0⟩, .dead, .dead, .dead]

private theorem hold (h : Running d .none d.page s x) (owner : Owner x u)
    (next : ∀ st y, let id := s.mem.nextAllocId
      Running d .none d.page st y [buf a id] → Owner y u →
      Held y st (buf a id) x.next → (y.path id).reader (x.next + 1) →
      run post st y 102 2 (heldSlots a d id blank) (refs t u (x.next + 1))) :
    run post s x 102 1 (encoded a d) (stampTags t u) := by
  have len : (numBytes a).length = 2 := rfl
  let st := WriterSpill.state s x.next ⟨2, 0⟩ (PageInput.storage (numBytes a))
  refine h.hold (.array len) rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _)
    rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  intro y made
  have go := next st y made.running (made.owner owner) made.held made.reader
  refine runEq (s := st) (x := y) go ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

abbrev ptrTags (t u q v : Nat) := (refs t u q).set 256 (tag v)

theorem spill (h : Running d .none d.page s x) (owner : Owner x u)
    (next : ∀ st z v, let id := s.mem.nextAllocId
      Running d .none d.page st z [buf a id] → Owner z u →
      Held z st (buf a id) x.next → (z.path id).reader v →
      run post st z 102 3 (heldSlots a d id (addr id))
        (ptrTags t u (x.next + 1) v)) :
    run post s x 102 1 (encoded a d) (stampTags t u) := by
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

end BulkTail
