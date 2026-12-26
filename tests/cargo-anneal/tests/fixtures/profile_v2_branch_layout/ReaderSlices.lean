-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderCall
import SharedData
import SharedTry
import SharedWord

namespace ReaderSlices
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith

open SharedGet SharedRules
variable {s : StateTb} {x : Loans} {d : Data} {t i : Nat}
  {post : TerminalOut → Prop}
variable {u : StateTb} {p : Program} {mi : TbProgramMeta} {f : FrameTb}
  {rest : List FrameTb} {b : Body} {bb : BasicBlock} {ys : Slots}
  {us : TbTrace.Tags} {l r : Nat}

theorem page (h : Ready d s) : findAllocation 1 s.mem.allocations =
    some ⟨1, 0, .shared, PageInput.storage d.page, true⟩ := by
  rw [h.mem]
  rfl

-- The copy reads the tag stored on the receiver's pointer field. It
-- does not mint a new tag until the following shared reference.
theorem copy (h : Ready d s) (live : Live s x t)
    (same : x.apply u = u) (mem : u.mem = s.mem) (tags : u.memTags = s.memTags)
    (head : u.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨i, []⟩
        (.use (.copy ⟨1, [.deref, .field 0 refBytes]⟩))))
    (dest : placeStaticTyV2 b.locals ⟨i, []⟩ = some refBytes)
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (ty : Trusted.MirSemantics.getElem? b.locals 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? f.frame.locals 1 =
      some (slot (.ptr addr)))
    (tv : Trusted.MirSemantics.getElem? f.localTags 1 = some (tag t))
    (saved : put i f.frame.locals f.localTags (PageInput.view d.page)
      (tag 2) = some (ys, us))
    (safe : checkAssignCopyHazardV2 b.locals f.frame.locals u.mem (.local i)
      refBytes (.use (.copy ⟨1, [.deref, .field 0 refBytes]⟩)) = .ok ())
    (next : ∀ y, Valid s.mem y → Extends x y →
      Runs p mi post (advance f rest (y.apply u) ys us)) :
    Runs p mi post u := by
  have valid : Valid u.mem x := mem.symm ▸ live.valid
  let ⟨y, step, ok, more⟩ := SharedData.copy (i := i) shared valid live.self
    (mem.trans h.mem) h.small h.stored (tags.trans h.tags) ty val tv
  rw [same, ← tm, ← vt] at step
  exact TbTrace.assign head body block stmt dest step rfl saved safe
    (next y (mem ▸ ok) more)

def Tagged (x : Loans) (m : MemoryState) (dst : Nat) (op : CoreCallOp)
    (values : List (MirTy × Val)) (ts : TbTrace.Tags) (ty : MirTy)
    (v : Val) (wrap : Nat → TbTagVal) : Prop :=
  ∀ st : StateTb, st.mem = m → ∃ y t,
    execCoreCallTb {} dst {} (x.apply st) op values ts ty [] =
        (.ok v m, wrap t, y.apply st) ∧ Valid m y ∧ Extends x y ∧ y.known 1 t

-- Core calls returning a slice protect their input during the call.
-- Use the tag of the returned slice after that protection ends.
theorem call {op : CoreCallOp} {args : List Operand} {target : Nat}
    {values : List (MirTy × Val)} {tags ts : TbTrace.Tags} {xs : Slots}
    {aa : UnwindAction} {old : Option Val} {m : MemoryState}
    {ty : MirTy} {v : Val} {wrap : Nat → TbTagVal}
    (same : x.apply u = u) (mem : u.mem = m)
    (head : u.frames = f :: rest)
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
    (actual : evalArgOperandsTb b.locals f.frame.locals f.localTags u args =
      .ok (values, tags, xs, ts, u))
    (live : Trusted.MirSemantics.getElem? xs i = some (.immediate old))
    (recv : tbCoreRecvFacts (facts mi f b) args values = .ok {})
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (run : Tagged x m i op values tags ty v wrap)
    (ok : checkValV2 v ty = true)
    (next : ∀ y t, Valid m y → Extends x y → y.known 1 t →
      ∃ ys us, put i xs ts v (wrap t) = some (ys, us) ∧
        Runs p mi post (jump f rest (y.apply u) target ys us)) :
    Runs p mi post u := by
  let ⟨y, t, step, valid, grows, known⟩ := run u mem
  rw [same, ← tm, ← vt] at step
  let ⟨_, _, saved, cont⟩ := next y t valid grows known
  exact TbTrace.core head body block last term admitted place dest actual live
    recv step mem ok saved cont

theorem get (h : Ready d s) (valid : Valid s.mem x) (known : x.known 1 t)
    (order : l ≤ r) (bound : r ≤ d.page.length) :
    Tagged x s.mem i (.sliceGetRange byte)
      [(refBytes, PageInput.view d.page),
       (.range usize, .range (UInt64.ofNat l) (UInt64.ofNat r))]
      [tag t, .none] ty_17 (.adtVal 1 (.tuple [slice l r])) SharedTry.wrapped := by
  intro st e
  rw [← e]
  exact sliceGetRange shared _ (e.symm ▸ valid) (e.symm ▸ h.found) known
    (e.trans h.mem) rfl rfl h.small order bound

theorem sliceIndex (h : Ready d s) (valid : Valid s.mem x) (known : x.known 1 t)
    (order : l ≤ r) (bound : r ≤ d.page.length) :
    Tagged x s.mem i (.sliceIndexRange .shared byte)
      [(refBytes, PageInput.view d.page),
       (.range usize, .range (UInt64.ofNat l) (UInt64.ofNat r))]
      [tag t, .none] refBytes (slice l r) tag := by
  intro st e
  rw [← e]
  exact sliceIndexRange shared _ (e.symm ▸ valid) (e.symm ▸ h.found) known
    (e.trans h.mem) rfl rfl h.small order bound

theorem extract {len : Nat} (h : Ready d s) (valid : Valid s.mem x)
    (known : x.known 1 t) (bound : l + len ≤ d.page.length) :
    Tagged x s.mem i (.tryBranchOption refBytes)
      [(ty_17, .adtVal 1 (.tuple [SharedTry.subslice l len]))]
      [SharedTry.wrapped t] ty_14 (.adtVal 0 (.tuple [SharedTry.subslice l len]))
      SharedTry.wrapped := by
  intro st e
  rw [← e]
  have a := page h
  rw [← e] at a
  exact SharedTry.tryBranchOption shared (e.symm ▸ valid) a known h.small bound _

theorem getBytes {len : Nat} (h : Ready d s) (valid : Valid s.mem x)
    (known : x.known 1 t) (bound : l + len ≤ d.page.length) :
    Tagged x s.mem i (.sliceGetRange byte)
      [(refBytes, PageInput.view d.page),
       (.range usize, .range (UInt64.ofNat l) (UInt64.ofNat (l + len)))]
      [tag t, .none] ty_17 (.adtVal 1 (.tuple [SharedTry.subslice l len]))
      SharedTry.wrapped := by
  have taken := get (i := i) h valid known (Nat.le_add_right l len) bound
  unfold slice at taken
  rw [Nat.add_sub_cancel_left] at taken
  exact taken

end ReaderSlices
