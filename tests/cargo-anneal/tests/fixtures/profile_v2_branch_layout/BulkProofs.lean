-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BulkHold
import RemoveEntry
import CursorCheck
import CompactStart
import EditStart
import EditReturn

namespace BulkTail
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

abbrev copyTags (t u q v : Nat) := (refs t u q).set 255 (tag v)

private theorem cast (h : Running d .none d.page s x [buf a id])
    (held : Held x s (buf a id) root) (reader : (x.path id).reader v)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      (y.path id).reader x.next →
      run post s y 102 5 (copySlots a d id) (copyTags t u q x.next)) :
    run post s x 102 3 (heldSlots a d id (addr id)) (ptrTags t u q v) := by
  let ls := heldSlots a d id (addr id)
  let ts := ptrTags t u q v
  let st := atFrame s {id := 1} x 13 102 3 ls ts
  have len : (numBytes a).length = 2 := rfl
  let ⟨y, step, ok, more, fresh⟩ := WriterArray.unsize
    (i := 256) (dst := 255) (tys := body_13.locals) (ls := ls) (ts := ts)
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

abbrev doneTags (t q : Nat) := (indexedTags t).set 257 (tag q)

abbrev pageWithCount (a : Plan) (d : Data) :=
  LeafEdit.write d.page 2 (numBytes a)

theorem record (h : Running d .none d.page s x)
    (owner : Owner x u) (bound : 4 ≤ d.page.length)
    (next : ∀ st y, let id := s.mem.nextAllocId
      Running d .none (pageWithCount a d) st y [buf a id] →
      Held y st (buf a id) x.next →
      run post st y 103 0 (copied a d id) (doneTags t (x.next + 1))) :
    run post s x 102 1 (encoded a d) (stampTags t u) := by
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

end BulkTail

namespace BulkTail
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
    (next : run post s x 103 6 (counted a d) savedRef) :
    run post s x 103 3 (retired a d id) (doneTags t q) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem retire (h : Running d .none page s x [buf a id])
    (kept : Held x s (buf a id) root) (fresh : 2 < id)
    (next : ∀ st y, Running d .none page st y →
      run post st y 103 6 (counted a d) savedRef) :
    run post s x 103 0 (copied a d id) (doneTags t q) := by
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
    (tip : (x.path 1).tip = 2)
    (small : a.n < 65536)
    (bound : 4 ≤ d.page.length)
    (next : ∀ st y, Running d .none (pageWithCount a d) st y →
      run post st y 103 6 (counted a d) savedRef) :
    run post s x 98 2 (slots a) tags := by
  refine select h tip bound ?_
  intro y t u hy own
  refine encode (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small) (record hy own bound ?_)
  intro st z id hz kept
  exact retire hz kept hy.next next

end BulkTail

namespace BulkTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes}

private theorem rangeLocals :
    body_13.locals.length = 278 ∧
    body_13.locals.all isSupportedTbLocalTy = true ∧
    body_13.locals.any tyHasHeapHandleTb = false ∧
    tyListHasHandleSlicePtrV2 body_13.locals = false ∧
    body_13.locals.any isTxnLocal = false ∧
    tyListDynTraitIdsAdmittedV2 program.vtables body_13.locals = true := by
  simp only [body_13, EditTypes.dynTypes, EditTypes.handlePointers,
    List.append_eq, List.length_append, List.all_append, List.any_append]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem admitted : BodyStaticAdmittedTb program body_13 = true := by
  let ⟨len, supported, noHeap, noPtrs, noTxn, dyn⟩ := rangeLocals
  have it : bodyIteratorUsesValidV2 body_13 = true := CursorCheck.valid13
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  unfold storageAnnotationsInBounds bodyMixesHeapHandleAndRawPtrTb
  unfold programVTablesAdmittedV2 bodyDynTraitIdsAdmittedV2
  rw [CompactStart.types, len, supported, it, noHeap, noPtrs, noTxn, dyn,
    show vtablesHaveHeapHandleTb program.vtables = false from rfl,
    Bool.and_false]
  decide

theorem enter (stored : EditShape.Stored d.kw d.vw d.page d.bs)
    {out : Bytes}
    (exec : ∀ s x, Running d .none d.page s x → (x.path 1).tip = 2 →
      run (EditReturn.post (EditInput.caller out d.bs .none)) s x
        98 2 (slots a) tags) :
    Written a d.bs d.page out := by
  let next := fun s => Runs (entryProgForBody program 13) tbProgramMeta
    (EditReturn.post (EditInput.caller out d.bs .none)) (resume a s)
  let ⟨_, initial, init, run⟩ :=
    EditStart.remove (fn := 0) (mi := tbProgramMeta) (i := 0) stored
      (by decide) RemoveTail.admitted rfl rfl rfl rfl rfl rfl rfl rfl next exec
  let ⟨last, o, reached, step, ok⟩ := Runs.result run
  exact ⟨⟨body_13, rfl, rfl, admitted⟩, initial, last,
    init, reached, ok ▸ step⟩

end BulkTail

namespace BulkTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open EditTail (idle blank)
open LeafSlice (putLive)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes}

private abbrev done (d : Data) :=
  slot .unit :: slot (.ptr LeafInput.builder) :: blank :: idle 259 (scratch d)

private theorem clear
    (next : run post s x 103 14 (done d) savedRef) :
    run post s x 103 6 (counted a d) savedRef := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem clean (d : Data) (z : StateTb) :
    tbRetireSlots z (done d) = .ok z :=
  partClean 130 rfl (partClean 130 rfl rfl)

theorem prove (stored : EditShape.Stored d.kw d.vw d.page d.bs)
    (small : a.n < 65536) (bound : 4 ≤ d.page.length) :
    Written a d.bs d.page
      (LeafErase.countWrite d.page (a.n - a.removed)) := by
  refine enter (d := d) stored ?_
  intro s x ready tip
  refine writeCount ready tip small bound ?_
  intro st y live
  refine clear ?_
  exact EditReturn.finish live rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (clean d)

end BulkTail
