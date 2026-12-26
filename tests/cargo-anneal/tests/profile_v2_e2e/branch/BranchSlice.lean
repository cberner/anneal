-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchRead
public import LeafSlice

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

/-- A returned page and its short reborrow for a range operation. -/
structure Window where
  object : Val
  original : TbTagVal
  ptr : PtrVal
  len : UInt64
  returned : TbTagVal
  loan : TbTagVal

abbrev Window.page (w : Window) := Val.slicePtr w.ptr w.len

namespace Load

abbrev slotWindow (a : Load) (b : Indexed) (w : Window) :=
  let ls := a.slots b (live w.page) unset (live w.object)
  (List.take (a.dst-1) ls) ++ [live w.page] ++ (List.drop a.dst ls)

abbrev tagWindow (a : Load) (b : Indexed) (w : Window) (t : TbTagVal) :=
  [TbTagVal.none,b.t] ++ List.replicate (a.dst-3) .none ++ [t,w.returned,.none] ++
    List.replicate (a.field-a.dst-2) .none ++ [w.original]

abbrev windowAt (a : Load) (b : Indexed) (s : StateTb) (w : Window) :=
  b.k.atPc s a.caller a.resume 1 (a.slotWindow b w) (a.tagWindow b w w.loan)

variable {s : StateTb} {b : Indexed} {raw : Bytes}

theorem window (a : Load) {n : Nat} (self : Receiver s b.ac b.t n)
    (table : Table s b.ac raw) (clear : Clear b.k) :
    ∃ u w, Steps b.prog (a.before b s) (a.windowAt b u w) ∧ Stable s u ∧
      View u w.page w.loan raw ∧ LimitedAt u.mem w.ptr := by
  let ⟨v,page,tag,p,len,t,load,pres,view,limit⟩ := a.run (b := b) self table clear
  let w := Window.mk page tag p len t
  have step : ∃ z x, Steps b.prog (a.done b v page (.slicePtr p len) tag t)
      (a.windowAt b z (w x)) ∧ Stable v z ∧ Ref z bytes (.slicePtr p len) x := by
    cases a with
    | child i =>
      exact borrow (p := b.prog) (k := b.k) (id := (Load.child i).caller)
        (body := (Load.child i).body) (b := (Load.child i).resume) (i := 0)
        (src := (Load.child i).dst) (dst := (Load.child i).dst-1)
        (ls := (Load.child i).slots b (live (.slicePtr p len)) unset (live page))
        (ts := (Load.child i).tags b t .none tag)
        (ls' := (Load.child i).slotWindow b (w .none))
        (ts' := fun k => (Load.child i).tagWindow b (w k) k) view.ref
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
    | key i j =>
      exact borrow (p := b.prog) (k := b.k) (id := (Load.key i j).caller)
        (body := (Load.key i j).body) (b := (Load.key i j).resume) (i := 0)
        (src := (Load.key i j).dst) (dst := (Load.key i j).dst-1)
        (ls := (Load.key i j).slots b (live (.slicePtr p len)) unset (live page))
        (ts := (Load.key i j).tags b t .none tag)
        (ls' := (Load.key i j).slotWindow b (w .none))
        (ts' := fun k => (Load.key i j).tagWindow b (w k) k) view.ref
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
    | endpoint i =>
      exact borrow (p := b.prog) (k := b.k) (id := (Load.endpoint i).caller)
        (body := (Load.endpoint i).body) (b := (Load.endpoint i).resume) (i := 0)
        (src := (Load.endpoint i).dst) (dst := (Load.endpoint i).dst-1)
        (ls := (Load.endpoint i).slots b (live (.slicePtr p len)) unset (live page))
        (ts := (Load.endpoint i).tags b t .none tag)
        (ls' := (Load.endpoint i).slotWindow b (w .none))
        (ts' := fun k => (Load.endpoint i).tagWindow b (w k) k) view.ref
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨z,x,moves,keep,loan⟩ := step
  exact ⟨z,w x,Steps.thenDo load moves,pres.trans keep,view.retag keep.mem loan.live,
    by rw [keep.mem]; exact limit⟩

end Load
end Branch
