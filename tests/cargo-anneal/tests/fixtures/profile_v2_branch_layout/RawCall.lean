-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawContext
import RawTypesEntry
import WriterFrame

namespace RawCall
open Trusted.MirAst Trusted.MirSemantics TbTrace
open RawMir RawContext WriterHeap SharedCall
open SharedHeap (Found)
open SharedFrame (Stack)
open SharedMethod (actual params)
open SharedUse (usize)
open LeafInput (builder)

def Resume (p : Program) (mi : TbProgramMeta) (post : TerminalOut → Prop)
    (s : StateTb) (c : Stack) (x : Heap) (fn : Nat) (b : Body)
    (v : Val) (tv : TbTagVal) : Prop :=
  ∀ y, Valid s.mem y → Preserves x y →
    SharedReturn.AtReturn p mi post s c (loans y) fn b v tv

def Executes (p : Program) (mi : TbProgramMeta) (s : StateTb)
    (x : Heap) (fn : Nat) (b : Body) (args : List Val) (tags : TbTrace.Tags)
    (v : Val) (tv : TbTagVal) : Prop :=
  ∀ c post, Resume p mi post s c x fn b v tv →
    Runs p mi post (first s c x fn b args tags)

structure Call (ty : MirTy) (s : StateTb) (fn : Nat) (b : Body)
    (index : Option Nat) (v : Val) (tv : TbTagVal) : Prop where
  method : SharedMethod.Method program ty fn b index usize
  small : PageInput.fits index
  plain : SharedReturn.Plain usize v
  execute : ∀ root x t, Live s x t →
    Executes (api root) tbProgramMeta s x fn b
      (actual 2 index) (argTags t index) v tv

-- A caller may have written to the page since entry. The slice in the
-- receiver still describes the whole allocation if its length is unchanged.
structure Accessible (d : Data) (s : StateTb) : Prop extends Ready d s where
  initialized : ∃ page, page.length = d.page.length ∧
    findAllocation 1 s.mem.allocations =
      some ⟨1, 0, .mut, PageInput.storage page, true⟩

variable {d : Data} {s u : StateTb} {x : Heap} {t tagId root fn : Nat}
  {b : Body} {index : Option Nat} {v : Val} {tv : TbTagVal}
  {post : TerminalOut → Prop} {f : FrameTb} {rest : List FrameTb}
  {parent : Body} {bb : BasicBlock} {dst target : Nat} {args : List Operand}
  {aa : UnwindAction} {old : Option Val} {xs ys : Slots} {ts us : TbTrace.Tags}

theorem accessible (h : Backing d s) : Accessible d s :=
  ⟨h.toReady, d.page, rfl, h.page⟩

private theorem refs (h : Accessible d s) (index : Option Nat) :
    entryRefsValidTb {} s.mem 1 (params d.kind.ty index) (actual 2 index)
      [] = true := by
  let ⟨outer, load⟩ := RawTypes.receiverRef .shared h.stored h.found
  have slice : refValidInMemTb s.mem .mut (.slice (.int .i8 false))
      (PageInput.view d.page) {} none = .ok () := by
    let ⟨page, len, atPage⟩ := h.initialized
    unfold PageInput.view
    rw [← len]
    exact LeafTypes.sliceRef atPage (by rw [len]; exact h.stored.small)
  have nested := RawTypes.nested (mode := .shared) load slice
  change refsValidInMemTb s.mem (.ref .shared d.kind.ty) (.ptr builder)
    (lookupLocalFacts 1 []) (lookupPointeeSize 1 []) [] [] = .ok () at outer
  dsimp only [entryRefsValidTb, tbRefsValidList, params, actual]
  rw [outer, nested]
  cases d.kind <;> cases index <;> rfl

-- The two capture layouts and the optional scalar argument determine
-- all argument checks except the validity of the references in memory.
private theorem arguments (kind : RawInput.Kind) (m : MemoryState)
    (small : PageInput.fits index) :
    let args := typedArgs 2 kind.ty index
    let tys := argTypes args
    let vs := argValues args
    tys = params kind.ty index ∧ vs = actual 2 index ∧
    typedArgsMatchV2 args tys = true ∧ checkArgsMatchV2 vs tys = true ∧
    ownedTreeOkWithVTablesV2 [] m tys vs = true ∧
    spansPairwiseDisjoint (tbEntryValueSpans {} m 1 tys vs []) = true := by
  have check := SharedMethod.typed (id := 2) (obj := kind.ty)
    (by cases kind <;> rfl) small
  cases kind <;> cases index <;> exact ⟨rfl, rfl, rfl, check, rfl, rfl⟩

-- Only the shared receiver gets a protector. The optional index carries
-- no provenance and consumes no tag.
private theorem retag {ty : MirTy} {size : Nat} (valid : Valid s.mem x)
    (found : Found s.mem 2 size) (known : (x.path 2).active t)
    (layout : tbPointeeSize ty none none = some size) (index : Option Nat) :
    ∃ y, Valid s.mem y ∧ Active x y 2 ∧
      tbRetagParamsLoop {} ((beginHeap x).apply s) (some x.frame) 1
        (argTypes (typedArgs 2 ty index)) (argValues (typedArgs 2 ty index))
        (argTags t index) [] = .ok (y.apply s, argTags x.next index) := by
  let ⟨y, step, ok, active⟩ := protect (p := builder) (len := size)
    valid found known rfl (Nat.le_of_eq (Nat.zero_add _)) true
  have tagged : tbReborrowVal ((beginHeap x).apply s) (some x.frame)
      .fnEntry true (.ref .shared ty) (.ptr builder) (tag t)
      {} none [] [] = .ok (y.apply s, tag x.next) := by
    change (match tbPointeeSize ty none none with
      | none => Except.error FaultKind.unsupported
      | some n => tbReborrowOnePtr ((beginHeap x).apply s) (some x.frame)
          .fnEntry true .shared false builder (tag t) {} n) = _
    rw [layout]
    exact step
  refine ⟨y, ok, active, ?_⟩
  dsimp only [typedArgs, argTypes, argValues, argTags]
  rw [tbRetagParamsLoop]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  rw [tagged]
  cases index <;> rfl

/-- Enter a shared method on either receiver and resume the caller after
releasing the method's protector. The caller keeps its active tags. -/
theorem invoke (h : Accessible d s) (live : Live s x t)
    (known : (x.path 2).active tagId) (cert : Call d.kind.ty s fn b index v tv)
    (head : u.frames = f :: rest)
    (same : x.apply {s with frames := u.frames} = u)
    (body : activeFrameBody (api root) f.frame = some parent)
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
      u args = .ok (typedArgs 2 d.kind.ty index, argTags tagId index,
        xs, ts, u))
    (out : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (saved : put dst xs ts v tv = some (ys, us))
    (next : ∀ z, Valid s.mem z → Preserves x z →
      Runs (api root) tbProgramMeta post
        (jump f rest (z.apply s) target ys us)) :
    Runs (api root) tbProgramMeta post u := by
  let m := cert.method
  let st := x.apply {s with frames := f :: rest}
  have shape : st = u := by rw [head] at same; exact same
  rw [← shape] at operands ⊢
  have tm : lookupBodyTbMeta fn b.tbMeta tbProgramMeta.bodyMeta = {} := by
    rw [m.tm]; rfl
  let ⟨types, values, matched, check, owns, spans⟩ :=
    arguments d.kind s.mem cert.small
  have references := refs h index
  rw [← types, ← values] at references
  let ⟨y, ok, active, retagged⟩ := retag (s := st) (x := x) (ty := d.kind.ty)
    live.valid h.recordAlloc known (by cases d.kind <;> rfl) index
  have entered := dispatch (s := st) (prog := api root) (mi := tbProgramMeta)
    (x := loans x) (y := loans y) rfl rfl body block last term unwind place
    dest m.body m.admitted m.raw m.heap rfl m.empty m.ret m.same operands out tm
    (m.args.trans types.symm) matched check references owns spans
    (beginFrame live.valid).1 retagged
  rw [values] at entered
  let caller := { f with
    frame := { f.frame with locals := xs }, localTags := ts }
  have body' : activeFrameBody (api root) caller.frame = some parent := body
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

end RawCall
