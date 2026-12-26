-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchSize

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

/-- Both key and child_page reject an index at or above the respective
column count. The binary search reaches only the in-bounds arm. -/
inductive Column where
  | pages
  | keys

namespace Column

abbrev id : Column → Nat
  | .pages => 3
  | .keys => 5

noncomputable abbrev body : Column → Body
  | .pages => body_3
  | .keys => body_5

abbrev capacity (c : Column) (n : Nat) := match c with
  | .pages => n+1
  | .keys => n

noncomputable abbrev getter : Column → Getter
  | .pages => children
  | .keys => count

abbrev tailSlots : Column → List LocalSlot
  | .pages => [unset,dead,dead,dead,dead,dead,dead,unset,unset,dead,dead,dead,unset,unset,
      dead,dead,dead,dead,dead,dead,dead,dead,dead,dead,dead,dead,dead,unset,unset]
  | .keys => [unset,dead,dead,dead,dead,dead,dead,dead,dead,unset,dead,unset,dead,dead,
      dead,dead,dead,dead,dead,dead,dead,dead,dead,unset]

abbrev tags (c : Column) (b : Indexed) (t : TbTagVal) :=
  [TbTagVal.none,b.t,.none,.none,.none,.none,.none,t] ++
    List.replicate (match c with | .pages => 29 | .keys => 24) .none

abbrev slots (c : Column) (b : Indexed) (result arg : LocalSlot) :=
  [unset,live b.ac,word b.i,unit,unset,word b.i,result,arg] ++ c.tailSlots

noncomputable abbrev site (c : Column) (b : Indexed) : Site :=
  ⟨b.entry,b.k,c.id,c.body.locals,0,7,6,c.slots b,c.tags b⟩

noncomputable abbrev begin (c : Column) (b : Indexed) (s : StateTb) :=
  b.k.atPc s c.id 0 0 (initLocalsLoop c.body [b.ac,usize b.i] 0 c.body.locals)
    (tbInitCallLocalTags c.body.argumentCount [b.t,.none] 0 c.body.locals)

abbrev checked (c : Column) (b : Indexed) (s : StateTb) :=
  b.k.atPc s c.id 3 5 ([unset,live b.ac,word b.i,dead,dead,dead,dead,dead] ++ c.tailSlots)
    (c.tags b .none)

variable {n : Nat} {s : StateTb} {b : Indexed}

theorem fits (c : Column) (hn : n ≤ 65535) : Fits (c.capacity n) := by
  cases c with
  | pages => exact children_fits hn
  | keys => exact fit_count hn

theorem read_capacity (c : Column) (s : StateTb) (v : Val) (hn : n ≤ 65535) :
    c.getter.Reads s v n (c.capacity n) := by
  cases c with
  | pages => exact read_children s v n hn
  | keys => exact read_count s v n hn

theorem prepare (c : Column) (b : Indexed) (s : StateTb) (hi : Fits b.i) :
    Steps b.prog (c.begin b s) ((c.site b).before s) := by
  let middle := b.k.atPc s c.id 0 3
    ([unset,live b.ac,word b.i,unit,unset,unset,dead,dead] ++ c.tailSlots)
    (c.tags b .none)
  have first : Steps b.prog (c.begin b s) middle := by
    cases c <;> exact Steps.move rfl (Steps.move rfl (Steps.one rfl))
  refine first.thenDo ?_
  cases c <;> (
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl hi.valid rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

theorem count_call (c : Column) (h : Receiver s b.ac b.t n) (clear : Clear b.k) :
    ∃ u, Steps b.prog ((c.site b).before s) ((c.site b).after u (c.capacity n)) ∧
      Stable s u := by
  refine (c.site b).run h (c.read_capacity s b.ac h.header.fit) clear ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · cases c <;> exact fun _ => clear
  · cases c with
    | pages =>
      exact borrow (ts' := Column.tags .pages b) (h.header.ref h.shared)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
    | keys =>
      exact borrow (ts' := Column.tags .keys b) (h.header.ref h.shared)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  all_goals cases c <;> intros <;> rfl

theorem take (c : Column) (b : Indexed) (s : StateTb) (hn : n ≤ 65535)
    (hi : b.i < c.capacity n) :
    Steps b.prog ((c.site b).after s (c.capacity n)) (c.checked b s) := by
  have bound := c.fits hn
  have fit : Fits b.i := Nat.lt_trans hi bound
  have test := fit.ge_false bound hi
  let middle := b.k.atPc s c.id 3 0
    ([unset,live b.ac,word b.i,unit,unset,unset,unset,dead] ++ c.tailSlots)
    (c.tags b .none)
  have taken : Steps b.prog ((c.site b).after s (c.capacity n)) middle := by
    cases c <;> (
      refine Steps.move rfl ?_
      refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
        (sizeOp (.inr (.inr rfl)) rfl rfl test) rfl rfl rfl rfl rfl) ?_
      exact Steps.one rfl)
  refine taken.thenDo ?_
  cases c <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

theorem check (c : Column) (h : Receiver s b.ac b.t n) (clear : Clear b.k)
    (hi : b.i < c.capacity n) :
    ∃ u, Steps b.prog (c.begin b s) (c.checked b u) ∧ Stable s u := by
  let ⟨u,call,keep⟩ := c.count_call (b := b) h clear
  exact ⟨u,Steps.thenDo (c.prepare b s (Nat.lt_trans hi (c.fits h.header.fit)))
    (Steps.thenDo call (c.take b u h.header.fit hi)),keep⟩

end Column
end Branch
