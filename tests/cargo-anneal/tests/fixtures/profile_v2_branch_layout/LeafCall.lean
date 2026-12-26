-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import WriterFrame

namespace LeafCall
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext SharedCall
open SharedMethod (actual params)
open SharedReturn (Plain AtReturn)

noncomputable abbrev api (root : Nat) := entryProgForBody program root

def Resume (p : Program) (mi : TbProgramMeta) (post : TerminalOut → Prop)
    (s : StateTb) (c : Stack) (x : Heap) (fn : Nat) (b : Body)
    (v : Val) (tv : TbTagVal) : Prop :=
  ∀ y, Valid s.mem y → Preserves x y →
    AtReturn p mi post s c (loans y) fn b v tv

def Executes (p : Program) (mi : TbProgramMeta) (s : StateTb)
    (x : Heap) (fn : Nat) (b : Body) (args : List Val) (tags : TbTrace.Tags)
    (v : Val) (tv : TbTagVal) : Prop :=
  ∀ c post, Resume p mi post s c x fn b v tv →
    Runs p mi post (first s c x fn b args tags)

abbrev Method := SharedMethod.Method program ty_2

structure Call (s : StateTb) (fn : Nat) (b : Body) (index : Option Nat)
    (v : Val) (tv : TbTagVal) : Prop where
  method : Method fn b index usize
  small : fits index
  plain : Plain usize v
  execute : ∀ root x t, Live s x t →
    Executes (api root) tbProgramMeta s x fn b
      (actual 2 index) (argTags t index) v tv

-- A nested call can follow any number of writes. Check its embedded
-- slice against the bytes currently in the allocation.
structure Accessible (d : Data) (s : StateTb) : Prop extends Ready d s where
  initialized : ∃ page, page.length = d.page.length ∧
    findAllocation 1 s.mem.allocations =
      some ⟨1, 0, .mut, storage page, true⟩

variable {d : Data} {s u : StateTb} {x : Heap} {t tagId root fn : Nat}
  {b : Body} {index : Option Nat} {v : Val} {tv : TbTagVal}
  {post : TerminalOut → Prop} {f : FrameTb} {rest : List FrameTb}
  {parent : Body} {bb : BasicBlock} {dst target : Nat} {args : List Operand}
  {aa : UnwindAction} {old : Option Val} {xs ys : Slots} {ts us : TbTrace.Tags}

theorem accessible (h : Backing d s) : Accessible d s :=
  ⟨h.toReady, d.page, rfl, h.page⟩

theorem refs (h : Accessible d s) (index : Option Nat) :
    entryRefsValidTb {} s.mem 1 (params ty_2 index) (actual 2 index)
      [] = true := by
  let ⟨outer, load⟩ := LeafTypes.builderRef .shared d.state d.layout d.bs
    h.stored.length h.stored.decoded h.found
  have slice : refValidInMemTb s.mem .mut (.slice (.int .i8 false))
      (view d.page) {} none = .ok () := by
    let ⟨page, len, atPage⟩ := h.initialized
    have bound : page.length < isizeMaxBytes := by
      rw [len]
      exact h.stored.small
    have ptr : view d.page = arg 1 page := by unfold view arg; rw [len]
    rw [ptr]
    exact LeafTypes.sliceRef atPage bound
  have nested : tbEntryNestedRefsValid s.mem (.ref .shared ty_2)
      (.ptr builder) = .ok () := by
    change (match tbLoadRefPointee s.mem ty_2 (.ptr builder) with
      | .error k => Except.error k
      | .ok none => .ok ()
      | .ok (some dv) => tbNestedRefsValidAt s.mem 2 ty_2 dv) = _
    rw [load]
    dsimp only [record, tbNestedRefsValidAt, tbNestedRefsWalk,
      tbNestedRefsWalkList]
    rw [tbNestedRefsWalk, slice]
    cases d.layout.config.keyWidth <;> cases d.layout.config.valueWidth <;> rfl
  have guard : entryRefsValidTb {} s.mem 1 (params ty_2 none)
      (actual 2 none) [] = true := by
    change refsValidInMemTb s.mem (.ref .shared ty_2) (.ptr builder)
      (lookupLocalFacts 1 []) (lookupPointeeSize 1 []) [] [] = .ok () at outer
    dsimp only [entryRefsValidTb, tbRefsValidList, params, actual]
    rw [outer, nested]
    rfl
  cases index <;> exact guard

theorem retag (valid : Valid s.mem x) (found : Found s.mem 2 72)
    (known : (x.path 2).active t) (index : Option Nat) :
    ∃ y, Valid s.mem y ∧ Active x y 2 ∧
      tbRetagParamsLoop {} ((beginHeap x).apply s) (some x.frame) 1
        (argTypes (typedArgs 2 ty_2 index)) (argValues (typedArgs 2 ty_2 index))
        (argTags t index) [] = .ok (y.apply s, argTags x.next index) := by
  let ⟨y, step, ok, active⟩ := protect (p := builder) (len := 72)
    valid found known rfl (Nat.le_refl 72) true
  have tagged : tbReborrowVal ((beginHeap x).apply s) (some x.frame)
      .fnEntry true (.ref .shared ty_2) (.ptr builder) (tag t)
      {} none [] [] = .ok (y.apply s, tag x.next) := step
  refine ⟨y, ok, active, ?_⟩
  dsimp only [typedArgs, argTypes, argValues, argTags]
  rw [tbRetagParamsLoop]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  rw [tagged]
  cases index <;> rfl

theorem invoke (h : Accessible d s) (live : Live s x t) (known : (x.path 2).active tagId)
    (cert : Call s fn b index v tv)
    (head : u.frames = f :: rest) (same : x.apply {s with frames := u.frames} = u)
    (body : activeFrameBody (entryProgForBody program root) f.frame =
      some parent)
    (block : Trusted.MirSemantics.getElem? parent.basicBlocks
      f.frame.blockIdx = some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .call fn args ⟨dst, []⟩ (some target) aa)
    (unwind : callUnwindAllowedV2 program.panicStrategy aa = true)
    (place : (!moveDefinitelyDisjoint args ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? parent.locals dst = some usize)
    (pending : f.pending = none)
    (operands : evalArgOperandsTb parent.locals f.frame.locals f.localTags
      u args = .ok (typedArgs 2 ty_2 index, argTags tagId index, xs, ts, u))
    (out : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (saved : put dst xs ts v tv = some (ys, us))
    (next : ∀ z, Valid s.mem z → Preserves x z →
      Runs (entryProgForBody program root) tbProgramMeta post
        (jump f rest (z.apply s) target ys us)) :
    Runs (entryProgForBody program root) tbProgramMeta post u := by
  let p := api root
  let m := cert.method
  let st := x.apply {s with frames := f :: rest}
  have shape : st = u := by rw [head] at same; exact same
  rw [← shape] at operands ⊢
  have tm : lookupBodyTbMeta fn b.tbMeta tbProgramMeta.bodyMeta = {} := by
    rw [m.tm]; rfl
  have types : argTypes (typedArgs 2 ty_2 index) = params ty_2 index := by
    cases index <;> rfl
  have values : argValues (typedArgs 2 ty_2 index) = actual 2 index := by
    cases index <;> rfl
  have check := SharedMethod.typed (id := 2) (obj := ty_2) rfl cert.small
  have references := refs h index
  have matched : typedArgsMatchV2 (typedArgs 2 ty_2 index) (params ty_2 index) =
      true := by cases index <;> rfl
  have owns : ownedTreeOkWithVTablesV2 [] s.mem (params ty_2 index)
      (actual 2 index) = true := by cases index <;> rfl
  have spans : spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 1
      (params ty_2 index) (actual 2 index) []) = true := by cases index <;> rfl
  rw [← types, ← values] at check references owns spans
  rw [← types] at matched
  let ⟨y, ok, active, retagged⟩ := retag (s := st) (x := x)
    live.valid h.recordAlloc known index
  have entered := dispatch (s := st) (prog := p) (mi := tbProgramMeta)
    (x := loans x) (y := loans y) rfl rfl body block last term unwind place
    dest m.body m.admitted m.raw m.heap rfl m.empty m.ret m.same operands out tm
    (m.args.trans types.symm) matched check references owns spans
    (beginFrame live.valid).1 retagged
  rw [values] at entered
  let caller := { f with frame := { f.frame with locals := xs }, localTags := ts }
  have body' : activeFrameBody p caller.frame = some parent := body
  refine .step entered ?_
  refine cert.execute root y x.next
    ⟨ok, .inr active.tagged, active.keep live.page⟩ _ _ ?_
  intro w valid grows
  let ⟨tree, exit, validZ, kept⟩ :=
    releaseCall live.valid valid (active.extend grows)
  let z := { w with tree }
  let plain := cert.plain
  refine SharedReturn.transfer (x := loans x) (caller := caller) rfl
    m.body m.ret tm plain.typed (plain.valid _) (plain.spans _) (plain.owned _)
    body' block last term pending dest ?_
  exact ⟨loans z, exit, rfl, rfl, fun st _ =>
    ⟨loans z, tv, ys, us, plain.reborrow _ _, saved, next z validZ kept⟩⟩

end LeafCall
