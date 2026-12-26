-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OffsetRead
import KeyFixed
import ValueFixed
import KeyStart
import ValueStart
import ReadTypes
import ReaderRanges
import EntryCall
import FieldBounds

namespace ReaderEnds
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith

open ReaderBounds OffsetRead

variable {d : Data} {s : StateTb} {i : Nat}

theorem keyEnd (h : Ready d s) (hi : i < d.rows.length) :
    Call s 1 body_1 (some i) opt
      (.optionVal (some (word (key d (i + 1))))) (.some .none) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fits (h.index hi), Plain.someWord
      (endBound h.fields.keys h.small (keys hi)), ?_⟩
  intro root x t live stack post next
  refine KeyCheck.check h live hi ?_
  intro y vy xy
  have active := live.extend vy xy
  cases width : d.c.keyWidth with
  | some w =>
    refine KeyFixed.run h active hi width ?_
    exact fun z vz yz => next z vz (xy.trans yz)
  | none =>
    have bytes := field h.fields.keys width (keys hi)
    refine KeyTable.position h hi ?_
    refine OffsetRead.take (col := .keys) (i := i) (t := t) h active
      bytes.bound ?_
    intro z u vz yz known
    refine OffsetRead.copy h vz known bytes ?_
    intro w a b vw zw
    refine OffsetRead.finish vw bytes ?_
    exact fun v vv wv => next v vv (((xy.trans yz).trans zw).trans wv)

theorem valueEnd (h : Ready d s) (hi : i < d.rows.length) :
    Call s 2 body_2 (some i) opt
      (.optionVal (some (word (value d (i + 1))))) (.some .none) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fits (h.index hi), Plain.someWord
      (endBound h.fields.values h.small (values hi)), ?_⟩
  intro root x t live stack post next
  refine ValueCheck.check h live hi ?_
  intro y vy xy
  have active := live.extend vy xy
  cases width : d.c.valueWidth with
  | some w =>
    refine ValueFixed.run h active hi width (fun _ => keyEnd h) ?_
    exact fun z vz yz => next z vz (xy.trans yz)
  | none =>
    have bytes := field h.fields.values width (values hi)
    refine ValueTable.run h active hi width ?_
    intro z vz yz
    refine OffsetRead.take (col := .values) (i := i) (t := t) h
      (active.extend vz yz) bytes.bound ?_
    intro w u vw zw known
    refine OffsetRead.copy h vw known bytes ?_
    intro a ta tb va wa
    refine OffsetRead.finish va bytes ?_
    exact fun v vv av =>
      next v vv ((((xy.trans yz).trans zw).trans wa).trans av)

end ReaderEnds

namespace Reader
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith

open ReaderEntry ReaderBounds ReaderEnds

noncomputable abbrev state (d : Data) (index : Option Nat) :=
  seed d.page d.bs index

variable {d : Data} {index : Option Nat} {fn : Nat} {b : Body} {ty : MirTy}
  {v : Val} {tv : TbTagVal} {name : String}

theorem ready (fields : Fields.LeafFields d.c d.page d.rows)
    (small : d.page.length < 9223372036854775808)
    (stored : CountReceiver.Fields d.page d.c.keyWidth d.c.valueWidth
      d.rows.length d.bs)
    (valid : ValidEntryArgsTb body_3 (Count.receiver d.page d.bs))
    (clean : Count.Clean (Count.receiver d.page d.bs).callerMem Count.ptr)
    (index : Option Nat) : Ready d (state d index) := by
  have bound : d.rows.length < 65536 := fields.header.count.fits
  have read := conditions (c := d.c) fields.keys.fixedWidth
    fields.values.fixedWidth bound stored clean
  have page : Found (memory d.page d.bs) 1 d.page.length :=
    ⟨⟨1, 0, .shared, PageInput.storage d.page, true⟩, rfl, rfl,
      List.length_map _⟩
  refine ⟨fields, small, stored, valid, rfl, ?_, read, page⟩
  cases index with
  | none => exact SharedData.seed (m := memory d.page d.bs) rfl stored
  | some i => exact SharedData.seedIndex (m := memory d.page d.bs) rfl stored i

-- Supply the root frame and the initial page tag to the same proof
-- used by callers of this method.
theorem result (h : Ready d (state d index))
    (cert : Call (state d index) fn b index ty v tv)
    (identity : b.identity = name)
    (static : BodyStaticAdmittedTb program b = true)
    (support : Supported b) :
    Result fn name (query d.page d.bs index) v := by
  let m := cert.method
  refine ReaderEntry.run h.entry h.read.key.found cert.small m.body
    identity static m.args m.tm m.empty support ?_
  intro x prior valid active
  have root : (initial d.page d.bs).known 1 2 := ⟨_, h.found, rfl⟩
  refine cert.execute fn x 3
    ⟨valid, active.tagged, active.keep _ _ root⟩ _ _ ?_
  have metadata : lookupBodyTbMeta fn b.tbMeta tbProgramMeta.bodyMeta = {} := m.tm
  exact SharedFinish.top (s := state d index) prior h.read.key.found active
    m.body m.ret metadata m.empty h.entry.1 rfl cert.plain

end Reader

namespace Reader
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith

open ReaderEntry ReaderBounds ReaderEnds

theorem row {d : Data} {i : Nat} (hi : i < d.rows.length)
    (h : Ready d (state d (some i))) :
    Row (query d.page d.bs (some i)) (key d i) (key d (i + 1))
      (value d i) (value d (i + 1)) := by
  have ks := KeyStart.run h hi (keySection h) (fun _ => keyEnd h)
  have ke := keyEnd h hi
  have vs := ValueStart.run h hi (count h) (fun _ => keyEnd h)
    (fun _ => valueEnd h)
  have ve := valueEnd h hi
  refine ⟨result h ks rfl ReadTypes.keyStart rfl,
    result h ke rfl ReadTypes.keyEnd rfl,
    result h vs rfl ReadTypes.valueStart rfl,
    result h ve rfl ReadTypes.valueEnd rfl,
    result h (ReaderRanges.valueRange h hi vs ve) rfl ReadTypes.valueRange rfl,
    result h (ReaderRanges.entryRanges h hi ks ke vs ve) rfl
      ReadTypes.ranges rfl, ?_⟩
  let ⟨k, v⟩ := h.fields.entry hi
  have ko : key d i ≤ key d (i + 1) :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq k.size.symm)
  have vo : value d i ≤ value d (i + 1) :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq v.size.symm)
  refine ReaderEntry.run (b := body_5) h.entry h.read.key.found ks.small
    rfl rfl ReadTypes.entry rfl rfl rfl rfl ?_
  intro x prior valid active
  have root : (initial d.page d.bs).known 1 2 := ⟨_, h.found, rfl⟩
  refine EntrySlices.run (s := state d (some i)) h hi ks ke vs ve
    ko k.bound vo v.bound ⟨valid, active.tagged, active.keep _ _ root⟩ ?_
  intro y u l j a w b ok xy left right
  refine EntryCall.invoke (s := state d (some i)) (x := y) h
    ko k.bound vo v.bound ok left right ?_
  intro z t r _ yz keyTag valueTag
  exact EntryReturn.top (s := state d (some i)) h rfl prior
    (active.extend (xy.trans yz)) keyTag valueTag ko k.bound vo v.bound

theorem leaf {page : Bytes} {bs : List AllocByte} {c : Config}
    {rows : List Entry}
    (fields : Fields.LeafFields c page rows)
    (small : page.length < 9223372036854775808)
    (record : CountReceiver.Fields page c.keyWidth c.valueWidth rows.length bs)
    (valid : ValidEntryArgsTb body_3 (Count.receiver page bs))
    (clean : Count.Clean (Count.receiver page bs).callerMem Count.ptr) :
    Leaf c page rows bs := by
  let d : Data := ⟨c, rows, page, bs⟩
  have h := ready (d := d) fields small record valid clean
  exact ⟨fields, result (h none) (keySection (h none)) rfl ReadTypes.key rfl,
    fun i hi => row (d := d) hi (h (some i))⟩

end Reader
