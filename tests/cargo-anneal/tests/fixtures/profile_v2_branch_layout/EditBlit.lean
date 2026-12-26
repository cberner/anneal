-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditWrite
import WriterWithin
import LeafEditSpec

namespace EditState
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditInput LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open EditContext
open WriterEntry (byte slice)
open SharedEntry (seed)

variable {d : Data} {e : Sources} {page : Bytes} {s st : StateTb} {x : Heap}
  {t : Nat} {locals : List Allocation}

abbrev withinArgs (page : Bytes) (i j k : Nat) :=
  [(slice .mut, view page),
   (.range usize, .range (UInt64.ofNat i) (UInt64.ofNat j)),
   (usize, word k)]

variable {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
  {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock}
  {dst k i j : Nat} {xs ys : Slots} {ts us : TbTrace.Tags} {target : Nat}
  {av : List Operand} {aa : UnwindAction} {old : Option Val}

theorem Running.within (h : Running d e page s x locals)
    (owner : Owner x t) (order : i ≤ j) (stop : j ≤ page.length)
    (room : k + (j - i) ≤ page.length)
    (same : x.apply st = st) (mem : st.mem = s.mem) (tags : st.memTags = s.memTags)
    (head : st.frames = f :: rest) (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (endBlock : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .coreCall (.sliceCopyWithin byte)
      av ⟨dst, []⟩ (some target) aa)
    (admitted : coreCallOperandsAdmittedV2 f.frame.locals
      (.sliceCopyWithin byte) av ⟨dst, []⟩ = true)
    (place : (!moveDefinitelyDisjoint av ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals av ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? b.locals dst = some .unit)
    (actual : evalArgOperandsTb b.locals f.frame.locals f.localTags st av =
      .ok (withinArgs d.page i j k, [tag t, .none, .none], xs, ts, st))
    (live : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (recv : tbCoreRecvFacts {} av (withinArgs d.page i j k) = .ok {})
    (saved : put dst xs ts .unit .none = some (ys, us))
    (next : ∀ y, let page' := LeafEdit.copyWithin page i j k
      Running d e page' (update s page') y locals →
      Preserves (x.trim 1 t) (y.trim 1 t) →
      Runs p mi post (jump f rest (y.apply (update st page')) target ys us)) :
    Runs p mi post st := by
  let page' := LeafEdit.copyWithin page i j k
  have found := h.backing
  rw [← mem] at found
  let ⟨y, call, ok, keep⟩ :=
    WriterWithin.copyWithin dst (mem.symm ▸ h.valid) owner.exclusive
      found order stop room h.small (tags ▸ h.tags.clear)
  have len : page'.length = page.length :=
    Anneal.MirSymExec.V2.listSplice_length
      (Nat.le_trans (Nat.add_le_add_left (List.length_take_le _ _) k) room)
  have argEq : view page = view d.page := by unfold view; rw [h.length]
  rw [same, argEq, ← tm, ← vt] at call
  rw [← tm] at recv
  rw [mem] at ok
  exact TbTrace.core head body block endBlock term admitted place dest actual
    live recv call rfl rfl saved (next y (h.updatePage owner.above len ok keep)
      keep)

end EditState
