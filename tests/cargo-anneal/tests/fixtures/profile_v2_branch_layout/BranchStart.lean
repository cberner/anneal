-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReadTypes
import BranchMir
import BranchCall
import BranchReceiver
import BranchReaderSpec
import SharedEntry

namespace BranchTypes
open BranchMir Trusted.MirSemantics Trusted.MirAst

private theorem valid : ReadTypes.Checked program.bodies (.leaf, .leaf) := by
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  refine ReadTypes.step rfl ?_
  exact ⟨_, rfl⟩

theorem all : programRecTysAdmittedV2 program = true :=
  ReadTypes.checked rfl valid

theorem checksum : BodyStaticAdmittedTb program body_0 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem child : BodyStaticAdmittedTb program body_1 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem children : BodyStaticAdmittedTb program body_2 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem key : BodyStaticAdmittedTb program body_3 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem create : BodyStaticAdmittedTb program body_4 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem keys : BodyStaticAdmittedTb program body_5 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

end BranchTypes

namespace BranchEntry
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec BranchMir TbTrace
open BranchInput SharedHeap SharedUse SharedFrame SharedReturn SharedArith

open BranchContext BranchCall SharedEntry

abbrev cm (d : Data) := (query d.page d.ws d.bs none).callerMem
abbrev initCm (d : Data) := (input d.page d.ws d.c.keyWidth).callerMem

noncomputable abbrev state (d : Data) (index : Option Nat) :=
  seed (cm d) (params index) (actual index)

noncomputable abbrev start (d : Data) :=
  seed (initCm d) [.ref .shared ty_0, opt]
    [.ptr wrapper, PageInput.width d.c.keyWidth]

structure Source (d : Data) : Prop where
  fields : Fields.BranchFields d.c d.page d.used d.children d.keys
  small : d.page.length < 9223372036854775808
  fits : PageInput.fits d.c.keyWidth
  stored : BranchReceiver.Fields d.page d.c.keyWidth d.keys.length d.ws d.bs
  valid : ∀ p, p ∈ d.children → p.valid
  create : ValidEntryArgsTb body_4 (input d.page d.ws d.c.keyWidth)
  entry : ValidEntryArgsTb body_5 (query d.page d.ws d.bs none)

variable {d : Data} {s : StateTb} {index : Option Nat} {fn : Nat} {b : Body}
  {name : String} {ty : MirTy} {v : Val} {tv : TbTagVal}

private theorem backing {pg : Nat} (h : Source d)
    (mem : s.mem = entryMemoryWithCaller s.callerMem)
    (page : findAllocation 1 s.callerMem.allocations =
      some ⟨1, 0, .shared, PageInput.storage d.page, true⟩)
    (wrap : findAllocation 2 s.callerMem.allocations =
      some ⟨2, 3, .shared, d.ws, true⟩)
    (tagged : tbLookupMemTag 2 0 s.memTags = some pg) :
    Backing d s pg := by
  refine ⟨h.fields, h.small, h.stored, mem, page, wrap, tagged, ?_, ?_, ?_⟩
  · rw [mem]
    exact ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans page,
      rfl, List.length_map _⟩
  · rw [mem]
    exact ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans wrap,
      rfl, h.stored.wrapperLength⟩
  · rw [mem]
    exact (h.stored.wrapperRef wrap).1

theorem Source.backing (h : Source d) : Backing d (start d) 2 := by
  refine BranchEntry.backing h rfl rfl rfl ?_
  have tags : (start d).memTags = [⟨2, 0, 2⟩] :=
    BranchReceiver.seedInput (m := entryMemoryWithCaller (initCm d)) rfl
      h.stored
  rw [tags]
  rfl

theorem Source.ready (h : Source d) (index : Option Nat) :
    Ready d (state d index) := by
  have tags : (state d index).memTags = [⟨2, 0, 3⟩, ⟨3, 16, 2⟩] := by
    cases index with
    | none =>
      exact BranchReceiver.seed
        (m := entryMemoryWithCaller (cm d)) rfl h.stored
    | some i =>
      exact BranchReceiver.seedIndex
        (m := entryMemoryWithCaller (cm d)) rfl h.stored i
  refine ⟨BranchEntry.backing h rfl rfl rfl ?_, h.valid, h.entry, rfl, ?_,
    ⟨⟨3, 3, .shared, d.bs, true⟩, rfl, rfl, h.stored.length⟩, ?_⟩
  · rw [tags]
    rfl
  · rw [tags]
    rfl
  · exact (h.stored.accessorRef rfl).1

theorem accepted (h : Ready d (state d index)) (small : PageInput.fits index)
    (args : (b.locals.drop 1).take b.argumentCount = params index)
    (tm : b.tbMeta = {}) (vt : b.vtables = []) :
    ValidEntryArgsTb b (query d.page d.ws d.bs index) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  rw [args, tm, vt]
  cases index with
  | none => exact h.entry
  | some i =>
    exact ⟨h.entry.1, typed small, refs h (some i), fun _ => rfl, rfl⟩

-- Installing a root protector for the accessor leaves both referenced
-- allocations live. Their root tags were seeded in the wrapper and in
-- the first field of the accessor.
theorem run (h : Ready d (state d index)) (small : PageInput.fits index)
    (body : Trusted.MirSemantics.getElem? program.bodies fn = some b)
    (identity : b.identity = BranchReader.method name)
    (static : BodyStaticAdmittedTb program b = true)
    (args : (b.locals.drop 1).take b.argumentCount = params index)
    (tm : b.tbMeta = {}) (vt : b.vtables = []) (support : Supported b)
    (exec : ∀ x, Valid (state d index).mem (SharedRoots.initial (cm d)) →
      Active (SharedRoots.initial (cm d)) x 3 → Live (state d index) x 4 →
      Runs (entryProgForBody program fn) tbProgramMeta
        (fun o => o = .returned ⟨v, cm d⟩)
        (first (state d index) {id := 1} x fn b (actual index)
          (tags 4 index))) :
    BranchReader.Result fn name (query d.page d.ws d.bs index) v := by
  refine SharedEntry.run (obj := ty_2) (id := 3) (index := index) (cm := cm d)
    ?_ (accepted h small args tm vt) body identity static rfl rfl args
    tm vt support rfl rfl ?_ ?_ ?_ ?_ rfl h.receiver rfl ?_
  · cases index <;> rfl
  · cases index <;> rfl
  · cases index <;> rfl
  · cases index <;> rfl
  · cases index <;> rfl
  intro x prior valid active
  have page : (SharedRoots.initial (cm d)).known 1 3 := ⟨_, h.found, rfl⟩
  have wrapper : (SharedRoots.initial (cm d)).known 2 2 := ⟨_, h.wrapped, rfl⟩
  exact exec x prior active
    ⟨valid, active.tagged, active.keep _ _ page, active.keep _ _ wrapper⟩

theorem result (h : Ready d (state d index))
    (cert : Call (state d index) fn b index ty v tv)
    (identity : b.identity = BranchReader.method name)
    (static : BodyStaticAdmittedTb program b = true)
    (support : Supported b) :
    BranchReader.Result fn name (query d.page d.ws d.bs index) v := by
  let m := cert.method
  refine run h cert.small m.body identity static m.args m.tm m.empty support ?_
  intro x prior active live
  refine cert.execute fn x 4 live _ _ ?_
  have ctl : lookupBodyTbMeta fn b.tbMeta tbProgramMeta.bodyMeta = {} := m.tm
  exact SharedFinish.top (s := state d index) prior h.receiver active
    m.body m.ret ctl m.empty h.entry.1 rfl cert.plain

end BranchEntry

namespace BranchEntry
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec BranchMir TbTrace
open BranchInput SharedHeap SharedUse SharedFrame SharedReturn SharedArith

open BranchContext

abbrev widthTag : Option Nat → TbTagVal
  | none => .none
  | some _ => .some .none

variable {d : Data}

theorem create (h : Source d)
    (exec : ∀ x, Valid (start d).mem (SharedRoots.initial (initCm d)) →
      Valid (start d).mem x →
      Active (SharedRoots.initial (initCm d)) x 2 → x.known 1 2 →
      Runs (entryProgForBody program 4) tbProgramMeta
        (fun o => o = .returned
          ⟨record d.keys.length d.c.keyWidth, (start d).callerMem⟩)
        (first (start d) {id := 1} x 4 body_4
          [.ptr wrapper, PageInput.width d.c.keyWidth]
          [tag 3, widthTag d.c.keyWidth])) :
    BranchReader.Result 4 "new" (input d.page d.ws d.c.keyWidth)
      (record d.keys.length d.c.keyWidth) := by
  refine ⟨⟨body_4, rfl, rfl, BranchTypes.create, h.create⟩, ?_⟩
  let x := SharedRoots.initial (initCm d)
  have prior : Valid (start d).mem x := SharedRoots.valid _
  have root : x.known 2 1 := ⟨_, h.backing.wrapped, rfl⟩
  have page : x.known 1 2 := ⟨_, h.backing.found, rfl⟩
  let ⟨tree, y, ok, active, enter, step⟩ :=
    SharedCall.receiver (s := start d) ty_0 SharedRules.shared prior
      h.backing.wrapped root rfl
  have init : initStateTbWith (entryProgForBody program 4) tbProgramMeta
      (input d.page d.ws d.c.keyWidth) = .ok
        (first (start d) {id := 1} y 4 body_4
          [.ptr wrapper, PageInput.width d.c.keyWidth]
          [tag 3, widthTag d.c.keyWidth]) := by
    let m := entryMemoryWithCaller (initCm d)
    let ⟨loans, roots⟩ := h.stored.wrapperLoans (m := m) rfl
    have owned : ownedRootsWithVTablesV2 [] m (.ref .shared ty_0) (.ptr wrapper) =
        some [(false, some 2, []), (false, some 1, [])] := roots
    refine SharedEntry.enter (b := body_4) (cm := initCm d)
      (tys := [.ref .shared ty_0, opt])
      (vals := [.ptr wrapper, PageInput.width d.c.keyWidth])
      (ts := [tag 1, widthTag d.c.keyWidth])
      h.create rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ enter ?_
    · cases d.c.keyWidth <;> rfl
    · rw [ownedTreeOkWithVTablesV2, ownedRootsListWithVTablesV2, owned]
      cases d.c.keyWidth <;> rfl
    · unfold tbEntryValueSpans
      rw [loans]
      cases d.c.keyWidth <;> rfl
    · cases d.c.keyWidth <;> rfl
    · rw [tbRetagParamsLoop]
      dsimp only [lookupLocalFacts, lookupPointeeSize]
      change tbReborrowVal { start d with nextFrameId := 2, tbState := tree }
        (some 1) .fnEntry true (.ref .shared ty_0) (.ptr wrapper)
        (tag 1) {} none [] [] = .ok (y.apply (start d), tag 3) at step
      rw [step]
      unfold start
      cases d.c.keyWidth <;> rfl
  exact TbTrace.outcome init (exec y prior ok active (active.keep _ _ page))

end BranchEntry
