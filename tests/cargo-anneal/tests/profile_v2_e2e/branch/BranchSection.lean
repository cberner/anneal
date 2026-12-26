-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchWidth

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Section

abbrev startRow (b : Indexed) (full : Bool) (items : List LocalSlot) :=
  [unset,live b.ac,unset,dead] ++
  if full then unset :: items ++ extra ++ shortRow else row ++ extra ++ items

abbrev sizeSlots (b : Indexed) (full : Bool) (x _ : LocalSlot) :=
  startRow b full [unset,unset,x,dead,unset,dead,dead,unset,unset]

noncomputable abbrev sizeSite (b : Indexed) (full : Bool) : Site :=
  ⟨b.entry,b.k,8,body_8.locals,if full then 2 else 13,if full then 5 else 4,
    if full then 7 else 22,sizeSlots b full,fun _ => tags b.t .none⟩

abbrev childSlots (b : Indexed) (full : Bool) (x t : LocalSlot) :=
  startRow b full [unset,word 24,dead,dead,unset,x,t,unset,unset]

abbrev childTags (b : Indexed) (full : Bool) (t : TbTagVal) :=
  [TbTagVal.none,b.t] ++ List.replicate (if full then 9 else 24) .none ++ [t] ++
    List.replicate (if full then 17 else 2) .none

noncomputable abbrev childrenSite (b : Indexed) (full : Bool) : Site :=
  ⟨b.entry,b.k,8,body_8.locals,if full then 5 else 16,6,if full then 10 else 25,
    childSlots b full,childTags b full⟩

abbrev moreSlots (b : Indexed) (n : Nat) (x t : LocalSlot) :=
  [unset,live b.ac,unset,dead,word (branchTable n)] ++ row.tail ++
    [unset,word 4,x,t,unset,unset] ++ shortRow

abbrev moreTags (b : Indexed) (t : TbTagVal) :=
  [TbTagVal.none,b.t] ++ List.replicate 15 .none ++ [t] ++ List.replicate 11 .none

noncomputable abbrev moreSite (b : Indexed) (n : Nat) : Site :=
  ⟨b.entry,b.k,8,body_8.locals,9,3,16,moreSlots b n,moreTags b⟩

noncomputable abbrev finish (b : Indexed) (s : StateTb) (x : Nat) := beginning.done b.k s b.ac b.t x

noncomputable abbrev boundary (b : Indexed) (s : StateTb) (full : Bool) (n : Nat) :=
  if full then (moreSite b n).before s else finish b s (branchTable n)

variable {s : StateTb} {b : Indexed} {n : Nat} {w : Option Nat}

theorem prepare (b : Indexed) (s : StateTb) (full : Bool) :
    Steps b.prog (switch b s full) ((sizeSite b full).startSize s) := by
  cases full
  · exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl))))
  · exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.move rfl
      (Steps.one rfl)))))

theorem size_call (b : Indexed) (full : Bool) (fresh : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps b.prog (switch b s full) ((sizeSite b full).after u 8) ∧ Stable s u := by
  have call : ∃ u, Steps b.prog ((sizeSite b full).startSize s)
      ((sizeSite b full).after u 8) ∧ Stable s u := by
    cases full
    · exact (sizeSite b false).size fresh rfl (fun _ => rfl) rfl rfl rfl (fun _ => rfl)
    · exact (sizeSite b true).size fresh rfl (fun _ => rfl) rfl rfl rfl (fun _ => rfl)
  let ⟨u,steps,keep⟩ := call
  exact ⟨u,Steps.thenDo (prepare b s full) steps,keep⟩

theorem to_count (b : Indexed) (s : StateTb) (full : Bool) :
    Steps b.prog ((sizeSite b full).after s 8) ((childrenSite b full).before s) := by
  let operands := b.k.atPc s 8 (if full then 4 else 15) 0
    (startRow b full [unset,unset,word 8,word 16,unset,dead,dead,unset,unset])
    (tags b.t .none)
  let total := b.k.atPc s 8 (if full then 5 else 16) 1
    (startRow b full [unset,word 24,word 8,word 16,unset,dead,dead,unset,unset])
    (tags b.t .none)
  have ready : Steps b.prog ((sizeSite b full).after s 8) operands := by
    cases full <;> exact Steps.move rfl (Steps.one rfl)
  have fit : Fits (8 + 16) := by unfold Fits; decide
  have plus := Fits.add (fit_count (by decide : 8 ≤ 65535))
    (fit_count (by decide : 16 ≤ 65535)) fit
  have add : Steps b.prog operands total := by
    cases full <;> (
      refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
        (binary (.inr rfl) rfl rfl plus) fit.pair rfl rfl rfl rfl) ?_
      refine Steps.move rfl ?_
      exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl))
  refine ready.thenDo (add.thenDo ?_)
  cases full <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

theorem count_call (full : Bool) (h : Receiver s b.ac b.t n) (clear : Clear b.k) :
    ∃ u, Steps b.prog ((childrenSite b full).before s) ((childrenSite b full).after u (n+1)) ∧
      Stable s u := by
  refine (childrenSite b full).run h (read_children s b.ac n h.header.fit) clear
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ => clear
  · cases full
    · exact borrow (ts' := childTags b false) (h.header.ref h.shared)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
    · exact borrow (ts' := childTags b true) (h.header.ref h.shared)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  all_goals cases full <;> intros <;> rfl

theorem scale (b : Indexed) (s : StateTb) (full : Bool) (hn : n ≤ 65535) :
    Steps b.prog ((childrenSite b full).after s (n+1)) (boundary b s full n) := by
  have prod := fit_product (Nat.le_refl 24) (Nat.succ_le_succ hn)
  have base := fit_header (Nat.le_refl 24) (Nat.succ_le_succ hn)
  have mul := Fits.mul (fit_count (by decide : 24 ≤ 65535)) (children_fits hn) prod
  have add := Fits.add (fit_count (by decide : 8 ≤ 65535)) prod base
  let product := b.k.atPc s 8 (if full then 7 else 18) 1
    (startRow b full [word (24*(n+1)),word 24,dead,dead,unset,word (n+1),dead,unset,unset])
    (tags b.t .none)
  let total := b.k.atPc s 8 (if full then 8 else 19) 2
    ([if full then unset else word (8 + 24*(n+1)),live b.ac,unset,dead] ++
      (if full then word (8 + 24*(n+1)) else dead) :: row.tail ++ extra ++ shortRow)
    (tags b.t .none)
  have scaleAll : Steps b.prog ((childrenSite b full).after s (n+1)) product := by
    cases full <;> (
      refine Steps.move rfl ?_
      refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
        (sizeOp (.inl rfl) rfl rfl mul) prod.pair rfl rfl rfl rfl) ?_
      refine Steps.move rfl ?_
      exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl prod.valid rfl rfl rfl rfl))
  have plus : Steps b.prog product total := by
    cases full <;> (
      refine Steps.move rfl ?_
      refine Steps.move rfl ?_
      refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
        (binary (.inr rfl) rfl rfl add) base.pair rfl rfl rfl rfl) ?_
      refine Steps.move rfl ?_
      refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl base.valid rfl rfl rfl rfl) ?_
      exact Steps.one rfl)
  refine scaleAll.thenDo (plus.thenDo ?_)
  unfold boundary Site.before moreSite moreSlots
  rw [branch_table]
  cases full
  · exact Steps.move rfl (Steps.one rfl)
  · exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl))))

end Section
end Branch

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Section

variable {s : StateTb} {b : Indexed} {n : Nat} {w : Option Nat}

theorem more (b : Indexed) (s : StateTb) (hn : n ≤ 65535) :
    Steps b.prog ((moreSite b n).after s n) (finish b s (branchStart none n)) := by
  have prod := fit_product (by decide : 4 ≤ 24) (Nat.le_trans hn (by decide))
  have start : Fits (branchTable n) := by
    rw [branch_table]
    exact fit_header (Nat.le_refl _) (Nat.succ_le_succ hn)
  have base := fit_separator hn (Nat.le_refl _)
  have mul := Fits.mul (fit_count (by decide : 4 ≤ 65535)) (fit_count hn) prod
  have add := Fits.add start prod base
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (sizeOp (.inl rfl) rfl rfl mul) prod.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 8 11 1
    ([unset,live b.ac,unset,dead,word (branchTable n)] ++ row.tail ++
      [word (4*n),word 4,word n,dead,unset,unset] ++ shortRow) (tags b.t .none))
    (assignAt rfl rfl rfl rfl rfl rfl rfl prod.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr rfl) rfl rfl add) base.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 8 12 1
    ([word (branchTable n + 4*n),live b.ac,unset,dead,word (branchTable n)] ++ row.tail ++
      [word (4*n),dead,dead,dead,unset,unset] ++ shortRow) (tags b.t .none))
    (assignAt rfl rfl rfl rfl rfl rfl rfl base.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem finish_choice (w : Option Nat) (h : Receiver s b.ac b.t n) (clear : Clear b.k) :
    ∃ u, Steps b.prog (boundary b s w.isNone n) (finish b u (branchStart w n)) ∧ Stable s u := by
  cases w with
  | some _ => exact ⟨s,.refl _,.refl _⟩
  | none =>
    let ⟨u,call,keep⟩ := (moreSite b n).run h (read_count s b.ac n h.header.fit)
      clear (fun _ => clear) (borrow (ts' := moreTags b) (h.header.ref h.shared)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (fun _ _ => rfl) (fun _ => rfl) rfl rfl rfl (fun _ _ _ => rfl)
    exact ⟨u,Steps.thenDo call (more b u h.header.fit),keep⟩

theorem section_start (h : Receiver s b.ac b.t n) (width : Widths s.mem b.ac w) (clear : Clear b.k) :
    ∃ u, Steps b.prog (beginning.start b.k s b.ac b.t)
      (finish b u (branchStart w n)) ∧ Stable s u := by
  let ⟨x,tag,kx⟩ := test (b := b) h width
  let ⟨y,size,ky⟩ := size_call b w.isNone (h.keep kx).below
  let ⟨z,count,kz⟩ := count_call (b := b) w.isNone (h.keep (kx.trans ky)) clear
  have keep := kx.trans (ky.trans kz)
  let ⟨u,last,ku⟩ := finish_choice (b := b) w (h.keep keep) clear
  refine ⟨u,?_,keep.trans ku⟩
  exact Steps.thenDo tag (Steps.thenDo size (Steps.thenDo (to_count b y w.isNone)
    (Steps.thenDo count (Steps.thenDo (scale b z w.isNone h.header.fit) last))))

/-- A separator starts after all child checksums and page numbers, plus
one four-byte endpoint per separator when no fixed key width exists. -/
theorem read_start (h : Widths s.mem b.ac w) (hn : n ≤ 65535) :
    beginning.Reads s b.ac n (branchStart w n) where
  fit := fit_base hn w
  tm := rfl
  args := rfl
  retire _ := rfl
  run e k {_u t} clear keep self :=
    section_start (b := ⟨e,k,b.ac,t,0⟩) self (h.keep keep) clear

end Section
end Branch
