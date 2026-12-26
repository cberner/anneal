-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CountReceiver
import EditFlow
import EditWidth

namespace EditHold
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open TbTrace WriterHeap EditContext EditState EditFlow
open EditMir (ty_4)
open EditWidth (widthTag)
open PageInput (view width)
open Spec (Bytes word)
open WriterSpill (memory pointer state)

variable {d : Data} {s u : StateTb} {x y : Heap} {n : Nat} {bs : List AllocByte}

-- A present width carries a tag for the option payload. The payload is a
-- usize, so the page slice still contributes the only stored pointer tag.
private theorem recorded (s : StateTb) (page : Bytes) (kw vw : Option Nat)
    (n t : Nat) :
    tbRecordValTags s.mem.nextAllocId 0 ty_4
      (.tuple [view page, width kw, width vw, word n])
      (.seq [tag t, widthTag kw, widthTag vw, .none]) s.memTags =
        ⟨s.mem.nextAllocId, 32, t⟩ :: s.memTags := by
  cases kw <;> cases vw <;> rfl

-- Both captures give the accessor the same type. Use the reader's decoded
-- fields to validate the shared reference in the new stack allocation.
private theorem validRef {m : MemoryState} {page : Bytes} {kw vw : Option Nat}
    (free : findAllocation m.nextAllocId m.allocations = none)
    (fields : CountReceiver.Fields page kw vw n bs) :
    refValidInMemTb (memory m ⟨56, 3⟩ bs) .shared ty_4
      (.ptr (pointer m.nextAllocId)) {} none [] = .ok () := by
  let mem := memory m ⟨56, 3⟩ bs
  change (match checkRefAllocTb mem m.nextAllocId 0 56 (some 3) .shared with
    | .error k => Except.error k
    | .ok a => tbDecodeOwnedValid mem false [m.nextAllocId] ty_4
        ((a.bytes.drop 0).take 56)) = .ok ()
  have room : isInBounds (WriterSpill.allocation m.nextAllocId ⟨56, 3⟩ bs)
      0 56 = true := Nat.ble_eq_true_of_le (Nat.le_of_eq fields.length.symm)
  simp only [mem, checkRefAllocTb, WriterSpill.lookup free, room]
  change tbDecodeOwnedValid mem false [m.nextAllocId] ty_4 (bs.take 56) = _
  rw [List.take_of_length_le (Nat.le_of_eq fields.length),
    tbDecodeOwnedValid, fields.decoded]
  cases kw <;> cases vw <;> rfl

private theorem retain
    (p : Promoted d .none d.page s x [] ⟨56, 3⟩ bs y) (t : Nat) :
    let i : Spill := ⟨s.mem.nextAllocId, x.next, bs⟩
    let st := {state s x.next ⟨56, 3⟩ bs with
      memTags := ⟨i.id, 32, t⟩ :: s.memTags}
    Running d .none d.page st y [i.slot] ∧ Kept (some i) [i.slot] st y := by
  intro i st
  have gt : 2 < i.id := p.before.next
  have r := p.running
  have tags : Tagged st := by
    constructor
    · change tbLookupMemTag 2 32 (⟨i.id, 32, t⟩ :: s.memTags) = some 2
      rw [tbLookupMemTag, SharedBorrow.beq_false (Nat.ne_of_gt gt)]
      exact r.tags.page
    · intro a mem
      cases mem with
      | head => exact ⟨Nat.lt_trans (by decide) gt, Nat.lt_succ_self _⟩
      | tail _ h => exact r.tags.below a h
  refine ⟨{r with toImage := ⟨r.caller, r.allocs⟩, tags},
    ⟨[], (fun _ h => nomatch h), rfl⟩, ?_, ?_, ?_⟩
  · intro j eq
    cases eq
    exact ⟨gt, p.held.lookup, p.held.root, p.held.writer⟩
  · intro a mem
    rw [List.mem_singleton.mp mem]
    exact Nat.lt_succ_self _
  · intro j eq
    cases eq
    exact (WriterSpill.shared_path p.forked).2.1

variable {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
  {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock}
  {src dst : Nat} {xs ys : Slots} {ts us : TbTrace.Tags}

/-- Borrow the accessor local and keep its allocation live for the count
read and subsequent updates. The page keeps its original writer tip. -/
theorem borrow (h : Running d .none d.page s x) (tip : (x.path 1).tip = 2)
    (bound : n < 65536) (t : Nat)
    (same : x.apply {s with frames := u.frames} = u)
    (head : u.frames = f :: rest) (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨dst, []⟩ (.ref .shared ⟨src, []⟩)))
    (dest : placeStaticTyV2 b.locals ⟨dst, []⟩ = some (.ref .shared ty_4))
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (typeAt : Trusted.MirSemantics.getElem? b.locals src = some ty_4)
    (valueAt : Trusted.MirSemantics.getElem? f.frame.locals src =
      some (slot (.tuple [view d.page, width d.kw, width d.vw, word n])))
    (tagAt : Trusted.MirSemantics.getElem? f.localTags src =
      some (.seq [tag t, widthTag d.kw, widthTag d.vw, .none]))
    (saved : Trusted.MirSemantics.setElem? f.frame.locals src
      (.indirect ⟨s.mem.nextAllocId, 0⟩) = some xs)
    (cleared : Trusted.MirSemantics.setElem? f.localTags src .none = some ts)
    (putAt : put dst xs ts (.ptr (pointer s.mem.nextAllocId))
      (tag (x.next + 1)) = some (ys, us))
    (next : ∀ y st (i : Spill), i.id = s.mem.nextAllocId →
      Running d .none d.page st y [i.slot] → Kept (some i) [i.slot] st y →
      (y.path i.id).reader (x.next + 1) → (y.path 1).tip = 2 →
      CountReceiver.Fields d.page d.kw d.vw n i.bytes →
      tbBytesHaveNoProv ((i.bytes.drop 48).take 8) = true →
      Runs p mi post
        (advance f rest (y.apply {st with frames := u.frames}) ys us)) :
    Runs p mi post u := by
  let ⟨bs, enc, fields, _, clean, _⟩ := CountReceiver.materialize d.page d.kw
    d.vw n h.stored.small h.stored.keyFit h.stored.valueFit bound
  -- The reader checks allocation 2. The spill stores the same count bytes
  -- at the same offset in its own allocation.
  have cleanCount : tbBytesHaveNoProv ((bs.drop 48).take 8) = true :=
    clean 2 ⟨2, 3, .shared, bs, true⟩ rfl rfl
  have free := h.free _ (Nat.le_refl _)
  let ⟨y, rhs, ok, branch, reader⟩ :=
    WriterSpill.refLocal (s := {s with frames := u.frames}) (lay := ⟨56, 3⟩)
      (tags := ⟨s.mem.nextAllocId, 32, t⟩ :: s.memTags)
      dst h.valid (h.fresh _ (Nat.le_refl _)) free (EditSpill.clean (s := s) h)
      typeAt valueAt rfl enc fields.length
      (by rw [tagAt]; exact recorded s d.page d.kw d.vw n t) saved cleared
      (validRef free fields)
  rw [same, ← tm, ← vt] at rhs
  have made : Promoted d .none d.page s x [] ⟨56, 3⟩ bs y :=
    ⟨h, ok, branch⟩
  let ⟨run, kept⟩ := retain made t
  exact TbTrace.assign head body block stmt dest rhs rfl putAt rfl
    (next y _ _ rfl run kept reader (by rw [made.path]; exact tip)
      fields cleanCount)

end EditHold
