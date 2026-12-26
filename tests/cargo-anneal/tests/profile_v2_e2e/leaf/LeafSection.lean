-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafBase
public import ReadProject

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

/-- The two width fields agree with the decoder's layout. Only the key
width is used for arithmetic or read separately via a payload projection. -/
def Widths (m : MemoryState) (v : Val) (fmt : Layout) : Prop :=
  ∃ aid off, v = argument aid off ∧ Width m aid off 0 fmt.keyWidth ∧
    Width m aid off 2 fmt.valueWidth ∧
    ∀ w, fmt.keyWidth = some w → Fits w ∧ Field m aid off 1 8 uint (usize w)

variable {s u : StateTb} {m : MemoryState} {aid d : Nat} {off : UInt64} {w : Option Nat}
    {t : TbTagVal} {v : Val} {fmt : Layout}

theorem Widths.keep (h : Widths s.mem v fmt) (pres : Preserve s u) : Widths u.mem v fmt := by
  rw [pres.mem]
  exact h

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

abbrev emptyPhase := [dead, dead, dead, dead, dead, dead, unset, unset]

/-- The compiler emits identical tests for the two width slots, seven
blocks and eight temporary locals apart. -/
abbrev phaseBlock (values : Bool) (base : Nat) := if values then 7 + base else base
abbrev phaseLocal (values : Bool) (base : Nat) := if values then 8 + base else base
abbrev phaseDelta (values : Bool) := if values then 2 else 0
abbrev phaseField (values : Bool) := if values then 2 else 1

abbrev Key.phaseLocals (b : Key) (values : Bool) (offset : Nat) (row : List LocalSlot) :=
  [unset, live b.ac, word offset] ++
    (if values then emptyPhase ++ row else row ++ emptyPhase)

abbrev Key.phaseTags (b : Key) (values : Bool) (borrowed : TbTagVal) :=
  [.none,b.t] ++ (if values then List.replicate 11 .none ++ [borrowed] ++ List.replicate 5 .none
    else List.replicate 3 .none ++ [borrowed] ++ List.replicate 13 .none)

abbrev Key.phase (b : Key) (s : StateTb) (values : Bool) (block pc offset : Nat)
    (row : List LocalSlot) (tag : TbTagVal := .none) :=
  b.k.atPc s sectionId (phaseBlock values block) pc
    (b.phaseLocals values offset row) (b.phaseTags values tag)

abbrev widthRow (slot : LocalSlot) :=
  [unit, unset, slot, dead, dead, dead, unset, unset]

abbrev Key.beforeWidth (b : Key) (s : StateTb) (values : Bool) (offset : Nat) :=
  b.phase s values 0 5 offset (widthRow unset)

abbrev Key.widthArg (b : Key) (s : StateTb) (values : Bool) (offset : Nat)
    (p : PtrVal) (t : TbTagVal) :=
  b.phase s values 0 6 offset (widthRow (live (.ptr p))) t

abbrev Key.afterWidth (b : Key) (s : StateTb) (values : Bool) (offset : Nat) (w : Option Nat) :=
  b.phase s values 1 0 offset
    [unit, flag w.isNone, unset, dead, dead, dead, unset, unset]

abbrev Key.phaseEnd (b : Key) (s : StateTb) (values : Bool) (offset : Nat) :=
  b.phase s values 7 0 offset [unit, unset, dead, dead, dead, dead, unset, unset]

noncomputable abbrev Key.sectionBegin (b : Key) (s : StateTb) :=
  b.k.atPc s sectionId 0 0 (initLocalsLoop sectionBody [b.ac] 0 sectionBody.locals)
    (tbInitCallLocalTags sectionBody.argumentCount [b.t] 0 sectionBody.locals)

abbrev Key.sectionDone (b : Key) (s : StateTb) (offset : Nat) :=
  b.k.atPc s sectionId 14 4 ([word offset, live b.ac, dead] ++ emptyPhase ++ emptyPhase)
    (b.phaseTags false .none)

theorem section_enter (b : Key) (s : StateTb) :
    Steps b.prog (b.sectionBegin s) (b.beforeWidth s false 4) :=
  Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl))))

theorem section_next (b : Key) (s : StateTb) (x : Nat) :
    Steps b.prog (b.phaseEnd s false x) (b.beforeWidth s true x) :=
  Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl))))

theorem section_exit (b : Key) (s : StateTb) {x : Nat} (fit : Fits x) :
    Steps b.prog (b.phaseEnd s true x) (b.sectionDone s x) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  exact Steps.one rfl

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {s : StateTb} {b : Key} {values : Bool} {x n aid : Nat} {off : UInt64}
  {w : Option Nat} {t : TbTagVal}

theorem width_project (h : Width s.mem aid off (phaseDelta values) w)
    (arg : b.ac = argument aid off) (shared : Shared s Anneal.Redb.LeafField.leaf b.ac b.t) (x : Nat) :
    let p := widthPtr aid off (phaseDelta values)
    ∃ u t, Steps b.prog (b.beforeWidth s values x) (b.widthArg u values x p t) ∧
      Stable s u ∧ Shared u widthTy (.ptr p) t := by
  let st := b.beforeWidth s values x
  let ls := b.phaseLocals values x (widthRow unset)
  let ts := b.phaseTags values .none
  have ready : Stable s st := overlay _ _
  have base := shared.keep ready.toPreserve
  rw [arg] at base
  let ⟨u,t,step,keep,loan⟩ := Width.project (branch := false) (locals := sectionBody.locals) (s := st) (i := phaseField values)
    (ls := ls) (ts := ts) h (phaseLocal values 5) base rfl (by cases values <;> rfl)
    (by cases values <;> rfl) (by rw [← arg]; cases values <;> rfl) (by cases values <;> rfl)
  refine ⟨u,t,Steps.one ?_, ready.trans keep,loan⟩
  cases values <;> exact statement (body := sectionBody) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl step (write_local rfl rfl rfl rfl) rfl)

theorem width_core (h : Width s.mem aid off (phaseDelta values) w) (x : Nat)
    (loan : Shared s widthTy (.ptr (widthPtr aid off (phaseDelta values))) t)
    (below : Below s.nextFrameId s.tbState.frames) (b : Key) :
    let p := widthPtr aid off (phaseDelta values)
    ∃ u, Steps b.prog (b.widthArg s values x p t) (b.afterWidth u values x w) ∧
      Stable s u := by
  let st := b.widthArg s values x (widthPtr aid off (phaseDelta values)) t
  have ready : Stable s st := overlay _ _
  let ⟨u,step,keep⟩ := Width.core (s := st) h (loan.keep ready.toPreserve) below
    (phaseLocal values 4)
  refine ⟨u,Steps.one ?_,ready.trans keep⟩
  cases values <;> exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl step (write_at rfl rfl rfl rfl rfl)

theorem phase_read (h : Width s.mem aid off (phaseDelta values) w)
    (arg : b.ac = argument aid off) (self : Receiver s b.ac b.t n) (x : Nat) :
    ∃ u, Steps b.prog (b.beforeWidth s values x) (b.afterWidth u values x w) ∧ Stable s u := by
  let ⟨v,t,project,keep,loan⟩ := width_project (b := b) h arg self.shared x
  have data : Width v.mem aid off (phaseDelta values) w := by rw [keep.mem]; exact h
  let ⟨u,test,stable⟩ := width_core data x loan (self.keep keep).below b
  exact ⟨u, Steps.thenDo project test, keep.trans stable⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {s : StateTb} {b : Key} {values : Bool} {x n : Nat}

theorem fixed_phase (b : Key) (s : StateTb) (values : Bool) (x w : Nat) :
    Steps b.prog (b.afterWidth s values x (some w)) (b.phaseEnd s values x) := by
  cases values <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

abbrev countRow (count : LocalSlot) := [unit, unset, dead, unset, word 4, count, unset, unset]

abbrev Key.copySize (b : Key) (s : StateTb) (values : Bool) (offset : Nat) :=
  b.phase s values 3 1 offset (countRow unset)

abbrev Key.haveSize (b : Key) (s : StateTb) (values : Bool) (offset n : Nat) :=
  b.phase s values 3 2 offset (countRow (word n))

theorem offset_phase (b : Key) (s : StateTb) (values : Bool) (x : Nat) :
    Steps b.prog (b.afterWidth s values x none) (b.copySize s values x) := by
  cases values <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one rfl)

theorem count_phase (self : Receiver s b.ac b.t n) (values : Bool) (x : Nat) :
    ∃ u, Steps b.prog (b.copySize s values x) (b.haveSize u values x n) ∧ Stable s u := by
  let st := b.copySize s values x
  have ready : Stable s st := overlay _ _
  let ⟨aid, off, a, arg, h⟩ := self.header.count
  have field : Field st.mem aid off 6 8 uint (usize n) :=
    ⟨rfl, Nat.le_refl _, a, h.baseOk, h.limit, h.decoded, h.plain⟩
  have live := self.shared.keep ready.toPreserve
  rw [arg] at live
  let ls := b.phaseLocals values x (countRow unset)
  let ts := b.phaseTags values .none
  let ⟨u, copy, keep⟩ := field.copy live ls ts
  let op := Operand.copy Anneal.Redb.LeafHeader.countPlace
  have read : evalOperandToSlotTb sectionBody.locals ls ts st op =
      .ok (uint, some (usize n), .none, ls, ts, u) := by
    unfold ls Key.phaseLocals
    rw [arg]
    unfold ls Key.phaseLocals at copy
    rw [arg] at copy
    exact copy
  have rhs : evalRvalueTb {} (some (phaseLocal values 8)) sectionBody.locals ls ts st uint
      (.use op) [] = .ok (usize n, .none, ls, ts, u) := by
    unfold evalRvalueTb
    dsimp only
    rw [read]
    rfl
  refine ⟨u,Steps.one ?_,ready.trans keep⟩
  cases values <;> exact statement (body := sectionBody) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl rhs (write_local (small self.header.fit) rfl rfl rfl) rfl)

abbrev Key.tableSize (b : Key) (s : StateTb) (values : Bool) (x d : Nat) :=
  b.phase s values 4 3 x [unit,unset,dead,word d,dead,dead,unset,unset]

abbrev Key.tableEnd (b : Key) (s : StateTb) (values : Bool) (y d : Nat) :=
  b.phase s values 5 1 y [unit,unset,dead,word d,dead,dead,unset,unset]

private theorem phase_mul (b : Key) (s : StateTb) (values : Bool)
    (fit : Fits n) (prod : Fits (4*n)) :
    Steps b.prog (b.haveSize s values x n) (b.tableSize s values x (4*n)) := by
  have mul := Fits.mul (show Fits 4 from by unfold Fits; decide) fit prod
  cases values <;> (
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
      (sizeOp (.inl rfl) rfl rfl mul) prod.pair rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl prod.valid rfl rfl rfl rfl) ?_
    exact Steps.move rfl (Steps.one rfl))

private theorem phase_add (b : Key) (s : StateTb) (values : Bool) {d : Nat}
    (start : Fits x) (prod : Fits d) (to : Fits (x + d)) :
    Steps b.prog (b.tableSize s values x d) (b.tableEnd s values (x+d) d) := by
  have add := Fits.add start prod to
  cases values <;> (
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
      (binary (.inr rfl) rfl rfl add) to.pair rfl rfl rfl rfl) ?_
    refine Steps.move rfl ?_
    exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl to.valid rfl rfl rfl rfl))

private theorem phase_close (b : Key) (s : StateTb) (values : Bool) (x d : Nat) :
    Steps b.prog (b.tableEnd s values x d) (b.phaseEnd s values x) := by
  cases values <;> exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

theorem finish_phase (b : Key) (s : StateTb) (values : Bool)
    (size : n ≤ 65535) (start : Fits x) (to : Fits (x + 4*n)) :
    Steps b.prog (b.haveSize s values x n) (b.phaseEnd s values (x + 4*n)) := by
  have fit : Fits n := Nat.lt_of_le_of_lt size (by decide)
  have prod : Fits (4*n) := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) to
  exact (phase_mul b s values fit prod).thenDo ((phase_add b s values start prod to).thenDo
    (phase_close b s values _ _))

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {s : StateTb} {b : Key} {values : Bool} {x n aid : Nat} {off : UInt64}
  {w : Option Nat} {fmt : Layout}

theorem run_phase (h : Width s.mem aid off (phaseDelta values) w)
    (arg : b.ac = argument aid off) (self : Receiver s b.ac b.t n)
    (start : Fits x) (stop : Fits (x + offsets w n)) :
    ∃ u, Steps b.prog (b.beforeWidth s values x)
      (b.phaseEnd u values (x + offsets w n)) ∧ Stable s u := by
  let ⟨v, phaseTest, pres⟩ := phase_read (b := b) h arg self x
  cases w with
  | some width => exact ⟨v, Steps.thenDo phaseTest (fixed_phase b v values x width), pres⟩
  | none =>
    let ⟨u, calcRun, keep⟩ := count_phase (b := b) (self.keep pres) values x
    exact ⟨u, Steps.thenDo phaseTest (Steps.thenDo (offset_phase b v values x) (Steps.thenDo calcRun
      (finish_phase b u values self.header.fit start stop))), pres.trans keep⟩

abbrev keyBase (fmt : Layout) (n : Nat) :=
  4 + offsets fmt.keyWidth n + offsets fmt.valueWidth n

theorem small_column (h : n ≤ 65535) (w : Option Nat) : offsets w n ≤ 4 * 65535 := by
  cases w with
  | some _ => exact Nat.zero_le _
  | none => exact Nat.mul_le_mul_left 4 h

theorem base_fits (h : n ≤ 65535) (fmt : Layout) : Fits (keyBase fmt n) :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left (small_column h fmt.keyWidth) 4)
    (small_column h fmt.valueWidth)) (by decide)

theorem key_section_start (self : Receiver s b.ac b.t n) (widths : Widths s.mem b.ac fmt) :
    ∃ u, Steps b.prog (b.sectionBegin s) (b.sectionDone u (keyBase fmt n)) ∧ Stable s u := by
  let ⟨id, off, arg, key, value, _⟩ := widths
  have last := base_fits self.header.fit fmt
  have middle : Fits (4 + offsets fmt.keyWidth n) :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) last
  have first : Fits 4 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) middle
  let ⟨v, start, keep⟩ := run_phase (b := b) (values := false) key arg self first middle
  have data : Width v.mem id off 2 fmt.valueWidth := by rw [keep.mem]; exact value
  let ⟨u, stop, pres⟩ := run_phase (b := b) (values := true) data arg (self.keep keep) middle last
  exact ⟨u, Steps.thenDo (section_enter b s) (Steps.thenDo start
    (Steps.thenDo (section_next b v _) (Steps.thenDo stop (section_exit b u last)))), keep.trans pres⟩

end Search
