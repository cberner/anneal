-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedCall
import SharedReturn
import SharedRules
import SharedArith

namespace SharedMethod
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open SharedHeap SharedFrame SharedUse SharedCall SharedRules SharedReturn

abbrev actual (id : Nat) (index : Option Nat) : List Val :=
  .ptr (pointer id) :: match index with
    | none => []
    | some i => [word i]

abbrev params (obj : MirTy) (index : Option Nat) : List MirTy :=
  .ref .shared obj :: match index with
    | none => []
    | some _ => [usize]

variable {id size : Nat} {obj : MirTy} {code : Program} {mi : TbProgramMeta}
  {index : Option Nat}

theorem typed
    (ok : checkValV2 (.ptr (pointer id)) (.ref .shared obj) = true)
    (small : PageInput.fits index) :
    checkArgsMatchV2 (actual id index) (params obj index) = true := by
  cases index with
  | none => exact Bool.and_eq_true_iff.mpr ⟨ok, rfl⟩
  | some i =>
    have w := SharedArith.word_ok (small i rfl)
    exact Bool.and_eq_true_iff.mpr ⟨ok, Bool.and_eq_true_iff.mpr ⟨w, rfl⟩⟩

structure Method (code : Program) (obj : MirTy) (fn : Nat) (b : Body)
    (index : Option Nat) (ty : MirTy) : Prop where
  body : Trusted.MirSemantics.getElem? code.bodies fn = some b
  admitted : bodyCallAdmittedTb b = true
  raw : bodyHasRawPtrLocalTb b = false
  heap : b.locals.any tyHasHeapHandleTb = false
  empty : b.vtables = []
  ret : Trusted.MirSemantics.getElem? b.locals 0 = some ty
  same : MirTy.beq ty ty = true
  tm : b.tbMeta = {}
  args : (b.locals.drop 1).take b.argumentCount = params obj index

-- A body certificate can be instantiated in any caller with this page
-- and receiver. The body has to reach return after any nested reads.
structure Call (code : Program) (mi : TbProgramMeta) (id : Nat)
    (obj : MirTy) (Live : StateTb → Loans → Nat → Prop)
    (s : StateTb) (fn : Nat) (b : Body) (index : Option Nat)
    (ty : MirTy) (v : Val) (tv : TbTagVal) : Prop where
  method : Method code obj fn b index ty
  small : PageInput.fits index
  plain : Plain ty v
  execute : ∀ root x t, Live s x t →
    Executes (entryProgForBody code root) mi s x fn b
      (actual id index) (argTags t index) v tv

variable {Live : StateTb → Loans → Nat → Prop} {s u : StateTb} {x : Loans}
  {tagId root fn : Nat} {b : Body} {ty : MirTy} {v : Val} {tv : TbTagVal}
  {post : TerminalOut → Prop} {f : FrameTb} {rest : List FrameTb}
  {parent : Body} {bb : BasicBlock} {dst target : Nat} {args : List Operand}
  {aa : UnwindAction} {old : Option Val} {xs ys : Slots} {ts us : TbTrace.Tags}

theorem invoke (valid : Valid s.mem x)
    (known : x.known id tagId) (found : Found s.mem id size)
    (layout : tbPointeeSize obj none none = some size)
    (vt : code.vtables = [])
    (ctl : lookupBodyTbMeta fn {} mi.bodyMeta = {})
    (refs : entryRefsValidTb {} s.mem 1 (params obj index) (actual id index)
      [] = true)
    (matched : typedArgsMatchV2 (typedArgs id obj index) (params obj index) =
      true)
    (ok : checkValV2 (.ptr (pointer id)) (.ref .shared obj) = true)
    (owns : ownedTreeOkWithVTablesV2 [] s.mem (params obj index)
      (actual id index) = true)
    (spans : spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 1
      (params obj index) (actual id index) []) = true)
    (live : ∀ y, Valid s.mem y → Active x y id → Live s y x.next)
    (cert : Call code mi id obj Live s fn b index ty v tv)
    (head : u.frames = f :: rest) (same : x.apply {s with frames := u.frames} = u)
    (body : activeFrameBody (entryProgForBody code root) f.frame =
      some parent)
    (block : Trusted.MirSemantics.getElem? parent.basicBlocks
      f.frame.blockIdx = some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .call fn args ⟨dst, []⟩ (some target) aa)
    (unwind : callUnwindAllowedV2 code.panicStrategy aa = true)
    (place : (!moveDefinitelyDisjoint args ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? parent.locals dst = some ty)
    (pending : f.pending = none)
    (operands : evalArgOperandsTb parent.locals f.frame.locals f.localTags
      u args = .ok (typedArgs id obj index, argTags tagId index, xs, ts, u))
    (out : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (saved : put dst xs ts v tv = some (ys, us))
    (next : ∀ z, Valid s.mem z → Extends x z →
      Runs (entryProgForBody code root) mi post
        (jump f rest (z.apply s) target ys us)) :
    Runs (entryProgForBody code root) mi post u := by
  let p := entryProgForBody code root
  let m := cert.method
  let st := x.apply {s with frames := f :: rest}
  have shape : st = u := by rw [head] at same; exact same
  rw [← shape] at operands ⊢
  have tm : lookupBodyTbMeta fn b.tbMeta mi.bodyMeta = {} := by
    rw [m.tm]; exact ctl
  have types : argTypes (typedArgs id obj index) = params obj index := by
    cases index <;> rfl
  have values : argValues (typedArgs id obj index) = actual id index := by
    cases index <;> rfl
  have check := typed ok cert.small
  rw [← types, ← values] at check refs owns spans
  rw [← types] at matched
  let ⟨tree, y, ok, active, start, retagged⟩ :=
    SharedCall.retag (s := st) obj index shared valid found known layout
  have entered := dispatch (s := st) (prog := p) (mi := mi)
    (x := x) (y := y) rfl rfl body block last term unwind place dest
    m.body m.admitted m.raw m.heap vt m.empty m.ret m.same operands out tm
    (m.args.trans types.symm) matched check refs owns spans start retagged
  rw [values] at entered
  let caller := { f with frame := { f.frame with locals := xs }, localTags := ts }
  have body' : activeFrameBody p caller.frame = some parent := body
  refine .step entered ?_
  refine cert.execute root y x.next
    (live y ok active) _ _ ?_
  exact SharedReturn.resume shared valid active found vt m.body m.ret
    tm cert.plain body' block last term pending dest saved next

end SharedMethod
