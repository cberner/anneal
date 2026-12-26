-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchPage

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Child

abbrev somePage (xs : Bytes) := Val.adtVal 1 (.tuple [number xs])
abbrev someTag := TbTagVal.some (.seq [numberTag])
abbrev returnSlots (b : Indexed) (xs : Bytes) (object : Val) :=
  [live (somePage xs),live b.ac,word b.i,dead,dead,dead,dead,dead,unset,
   dead,dead,dead,dead,dead,dead,unset,unset,dead,dead,dead,unset,unset] ++
    List.replicate 13 dead ++ [unset,live object]

abbrev done (b : Indexed) (s : StateTb) (xs : Bytes) (object : Val) (tag : TbTagVal) :=
  b.k.atPc s 3 18 0 (returnSlots b xs object) ([someTag,b.t] ++ List.replicate 34 .none ++ [tag])

variable {xs raw : Bytes} {s : StateTb}

theorem someValid (size : xs.length = 8) : checkValV2 (somePage xs) ty_14 = true := by
  change (checkValV2 (number xs) pageTy && true) = true
  rw [valid size]
  rfl

theorem pack {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} (size : xs.length = 8)
    (eval : evalRvalueTb {} (some 0) body_3.locals ls ts s ty_14
      (.aggregateAdtEnum ty_14 1 [.move (localPlace 22)]) [] =
      if !true || !(checkValV2 (number xs) pageTy && true) then Except.error FaultKind.unsupported
      else .ok (somePage xs,someTag,ls',ts',s)) :
    evalRvalueTb {} (some 0) body_3.locals ls ts s ty_14
      (.aggregateAdtEnum ty_14 1 [.move (localPlace 22)]) [] =
        .ok (somePage xs,someTag,ls',ts',s) := by
  rw [eval,valid size]
  rfl

theorem finish (h : Access.Chunk) (s : StateTb) (size : xs.length = 8) :
    Steps h.c.b.prog (h.decoded s xs) (done h.c.b s xs h.c.w.object h.c.w.original) := by
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (pack size rfl) (someValid size) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

end Child
end Branch

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Child

variable {s : StateTb} {n : Nat} {b : Indexed} {raw : Bytes} {xs : Bytes}

theorem below {u : StateTb} (fresh : Below s.nextFrameId s.tbState.frames) (keep : Stable s u) :
    Below u.nextFrameId u.tbState.frames := by
  rw [keep.frames]
  exact fun f hf => Nat.lt_of_lt_of_le (fresh f hf) keep.next

theorem from_bytes (h : Access.Chunk) (view : View s h.v h.t xs)
    (fresh : Below s.nextFrameId s.tbState.frames) (size : xs.length = 8) :
    ∃ u, Steps h.c.b.prog (h.c.result s h.v h.t)
      (done h.c.b u xs h.c.w.object h.c.w.original) ∧ Stable s u := by
  let ⟨v,copy,kv⟩ := h.copy view fresh size
  let ⟨u,call,ku⟩ := h.decode (below fresh kv) size
  exact ⟨u,Steps.thenDo copy (Steps.thenDo call (finish h u size)),kv.trans ku⟩

theorem from_window (h : Access) (view : View s h.w.page h.w.loan raw)
    (limit : LimitedAt s.mem h.w.ptr) (fresh : Below s.nextFrameId s.tbState.frames)
    (bound : h.x+8 ≤ raw.length) :
    ∃ u, Steps h.b.prog (h.begin s) (done h.b u (h.part raw) h.w.object h.w.original) ∧
      Stable s u := by
  have size := slice_size (a := h.x) bound
  rw [Nat.add_sub_cancel_left] at size
  let ⟨v,x,t,index,kv,loan⟩ := h.run view limit fresh bound
  let ⟨u,call,ku⟩ := from_bytes ⟨h,x,t⟩ loan (below fresh kv) size
  exact ⟨u,Steps.thenDo index call,kv.trans ku⟩

theorem page_size {i : Nat} (ok : childOffset n i + 8 ≤ raw.length) :
    (childBytes raw n i).length = 8 := by
  have size := slice_size (a := childOffset n i) ok
  rw [Nat.add_sub_cancel_left] at size
  exact size

/-- `child_page` traverses the checksum array and reads exactly the
chosen eight-byte field before invoking `PageNumber::from_le_bytes`. -/
theorem child_page (h : Receiver s b.ac b.t n) (table : Table s b.ac raw) (clear : Clear b.k)
    (hi : b.i ≤ n) (ok : childOffset n b.i + 8 ≤ raw.length) :
    ∃ u object tag, Steps b.prog (Column.pages.begin b s)
      (done b u (childBytes raw n b.i) object tag) ∧ Stable s u := by
  let ⟨v,first,kv⟩ := offset (b := b) h clear hi
  let a := Load.child (childOffset n b.i)
  let ⟨z,w,load,kz,view,limit⟩ := a.window (b := b) (h.keep kv)
    (table.keep kv.toPreserve) clear
  have keep := kv.trans kz
  let ⟨u,piece,ku⟩ := from_window ⟨b,childOffset n b.i,w⟩ view limit (h.keep keep).below ok
  exact ⟨u,w.object,w.original,Steps.thenDo first (Steps.thenDo load piece),keep.trans ku⟩

end Child
end Branch
