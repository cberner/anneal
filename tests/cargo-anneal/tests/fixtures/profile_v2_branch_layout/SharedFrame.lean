-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedUse

namespace SharedSteps
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace SharedHeap

variable {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
  {s : StateTb} {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock}
  {i : Nat} {rv : Rvalue} {ty : MirTy} {v : Val} {tv : TbTagVal} {xs ys : Slots}
  {ts us : TbTrace.Tags} {x : Loans} {m : MemoryState}

-- Reads in this fragment only change the borrow trees and tags. Thread
-- these through the actual steps, abstracting them at each continuation.
def Reads (x : Loans) (m : MemoryState) (tm : TbTypeMeta) (dst : Nat)
    (tys : List MirTy) (xs : Slots) (ts : TbTrace.Tags) (ty : MirTy)
    (rv : Rvalue) (v : Val) (tv : TbTagVal) (extra : Loans → Prop) : Prop :=
  ∀ st : StateTb, st.mem = m → ∃ y,
    evalRvalueTb tm (some dst) tys xs ts (x.apply st) ty rv [] =
        .ok (v, tv, xs, ts, y.apply st) ∧
      Valid m y ∧ Extends x y ∧ extra y

theorem read {extra : Loans → Prop} (same : x.apply s = s)
    (mem : s.mem = m) (head : s.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨i, []⟩ rv))
    (dest : placeStaticTyV2 b.locals ⟨i, []⟩ = some ty)
    (vt : b.vtables = [])
    (rhs : Reads x m (facts mi f b) i b.locals f.frame.locals
      f.localTags ty rv v tv extra)
    (ok : checkValV2 v ty = true)
    (saved : put i f.frame.locals f.localTags v tv = some (ys, us))
    (safe : checkAssignCopyHazardV2 b.locals f.frame.locals s.mem
      (.local i) ty rv = .ok ())
    (next : ∀ y, Valid m y → Extends x y → extra y →
      Runs p mi post (advance f rest (y.apply s) ys us)) :
    Runs p mi post s := by
  let ⟨y, step, valid, grows, other⟩ := rhs s mem
  rw [same, ← vt] at step
  exact TbTrace.assign head body block stmt dest step ok saved safe
    (next y valid grows other)

def Calls (x : Loans) (m : MemoryState) (tm : TbTypeMeta) (dst : Nat)
    (r : MiriTypeFacts) (op : CoreCallOp) (values : List (MirTy × Val))
    (ts : TbTrace.Tags) (ty : MirTy) (v : Val) (tv : TbTagVal) : Prop :=
  ∀ st : StateTb, st.mem = m → ∃ y,
    execCoreCallTb tm dst r (x.apply st) op values ts ty [] =
        (.ok v m, tv, y.apply st) ∧ Valid m y ∧ Extends x y

theorem call {op : CoreCallOp} {args : List Operand} {target : Nat}
    {values : List (MirTy × Val)} {tags : TbTrace.Tags}
    {aa : UnwindAction} {r : MiriTypeFacts} {old : Option Val}
    (same : x.apply s = s) (mem : s.mem = m)
    (head : s.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .coreCall op args ⟨i, []⟩ (some target) aa)
    (admitted : coreCallOperandsAdmittedV2 f.frame.locals op args
      ⟨i, []⟩ = true)
    (place : (!moveDefinitelyDisjoint args ⟨i, []⟩ ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals i) = false)
    (dest : Trusted.MirSemantics.getElem? b.locals i = some ty)
    (actual : evalArgOperandsTb b.locals f.frame.locals f.localTags s args =
      .ok (values, tags, xs, ts, s))
    (live : Trusted.MirSemantics.getElem? xs i = some (.immediate old))
    (recv : tbCoreRecvFacts (facts mi f b) args values = .ok r)
    (vt : b.vtables = [])
    (run : Calls x m (facts mi f b) i r op values tags ty v tv)
    (ok : checkValV2 v ty = true)
    (saved : put i xs ts v tv = some (ys, us))
    (next : ∀ y, Valid m y → Extends x y →
      Runs p mi post (jump f rest (y.apply s) target ys us)) :
    Runs p mi post s := by
  let ⟨y, step, valid, grows⟩ := run s mem
  rw [same, ← vt] at step
  exact TbTrace.core head body block last term admitted place dest actual live
    recv step mem ok saved (next y valid grows)

open SharedUse

abbrev ptr (off : Nat) : PtrVal := ⟨some 2, UInt64.ofNat off, .isize⟩

structure Width (m : MemoryState) (off size : Nat) (answer : Bool) : Prop where
  found : Found m 2 size
  room : (ptr off).offsetBytes.toNat + 16 ≤ size
  good : refValidInMemTb m .shared opt (.ptr (ptr off)) {} none [] = .ok ()
  clean : ∀ a, findAllocation 2 m.allocations = some a →
    tbBytesHaveNoProv ((a.bytes.drop (ptr off).offsetBytes.toNat).take 8) = true
  exec : execCoreCallOpWithMemOutcome m (.optionIsNone usize)
    [(refOpt, .ptr (ptr off))] .bool = .ok (.bool answer) m

theorem widthRef {obj : MirTy} {off j k t size align : Nat} {answer : Bool}
    {tys : List MirTy} {a : Allocation}
    (rules : Rules) (valid : Valid m x) (root : x.known 2 t)
    (w : Width m off size answer)
    (find : findAllocation 2 m.allocations = some a)
    (live : a.live = true) (room : isInBounds a 0 size = true)
    (alg : isAligned a 0 align = true)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared obj))
    (val : Trusted.MirSemantics.getElem? xs 1 =
      some (slot (.ptr (ptr 0))))
    (tagged : Trusted.MirSemantics.getElem? ts 1 = some (tag t))
    (sz : isUnsizedTy obj = false)
    (lay : layoutOfTyV2 obj = some ⟨size, align⟩)
    (proj : projectMemoryLayoutV2 obj [.field j opt] = .ok (opt, off))
    (aligned : pathIsUnderAlignedV2 (.ref .shared obj)
      [.deref, .field j opt] = false) :
    Reads x m {} k tys xs ts refOpt (.ref .shared ⟨1, [.deref, .field j opt]⟩)
      (.ptr (ptr off)) (tag x.next) (fun y => y.known 2 x.next) := by
  intro st h
  subst m
  let ⟨y, step, ok, grows, fresh⟩ :=
    borrow (p := ptr off) rules valid w.found root rfl w.room
  refine ⟨y, field_ref ?_ ?_ w.good step, ok, grows, fresh⟩
  · rw [ty]
    exact aligned
  · exact field_addr ty val tagged sz lay proj find live room alg

end SharedSteps

namespace SharedFrame
open Trusted.MirAst Trusted.MirSemantics TbTrace SharedHeap

-- Execute a reader both at the public entry and inside another reader.
-- Only the return instruction distinguishes the two cases.
structure Stack where
  id : Nat
  dst : Option Place := none
  target : Option Nat := none
  rest : List FrameTb := []

def Stack.frame (c : Stack) (fn block stmt : Nat) (ls : Slots)
    (ts : TbTrace.Tags) : FrameTb :=
  FrameTb.mk c.id
    { defId := fn, blockIdx := block, stmtIdx := stmt, locals := ls,
      retDst? := c.dst, retTarget? := c.target }
    ts

def atFrame (s : StateTb) (c : Stack) (x : Loans) (fn block stmt : Nat)
    (ls : Slots) (ts : TbTrace.Tags) : StateTb :=
  x.apply { s with frames := c.frame fn block stmt ls ts :: c.rest }

noncomputable def first (s : StateTb) (c : Stack) (x : Loans) (fn : Nat)
    (b : Body) (args : List Val) (tags : TbTrace.Tags) : StateTb :=
  atFrame s c x fn 0 0 (initLocalsLoop b args 0 b.locals)
    (tbInitCallLocalTags b.argumentCount tags 0 b.locals)

-- A caller supplies the continuation at return. Callees have an immediate
-- return slot and no spilled locals. Returning needs no deallocation.
def Resume (p : Program) (mi : TbProgramMeta) (post : TerminalOut → Prop)
    (s : StateTb) (c : Stack) (x : Loans) (fn : Nat) (b : Body)
    (v : Val) (tv : TbTagVal) : Prop :=
  ∀ y, Valid s.mem y → Extends x y →
  ∀ block stmt ls ts bb,
    Trusted.MirSemantics.getElem? b.basicBlocks block = some bb →
    stmt = bb.statements.length → bb.terminator = .return_ →
    bb.cleanup = false →
    Trusted.MirSemantics.getElem? ls 0 = some (slot v) →
    Trusted.MirSemantics.getElem? ts 0 = some tv →
    (∀ z, tbRetireSlots z ls = .ok z) →
    Runs p mi post (atFrame s c y fn block stmt ls ts)

def Executes (p : Program) (mi : TbProgramMeta) (s : StateTb)
    (x : Loans) (fn : Nat) (b : Body) (args : List Val) (tags : TbTrace.Tags)
    (v : Val) (tv : TbTagVal) : Prop :=
  ∀ c post, Resume p mi post s c x fn b v tv →
    Runs p mi post (first s c x fn b args tags)

end SharedFrame
