-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafLoan
import WriterCopy

namespace LeafState
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)

variable {d : Data} {e : Option Entry} {page data : Bytes} {s st : StateTb}
  {x : Heap} {t : Nat} {locals : List Allocation}

noncomputable abbrev update (s : StateTb) (page : Bytes) :=
  {s with mem := WriterBytes.update s.mem page}

theorem Running.updatePage {newPage : Bytes} {y : Heap}
    (h : Running d e page s x locals) (le : 2 ≤ t)
    (len : newPage.length = page.length)
    (ok : Valid (WriterBytes.update s.mem newPage) y)
    (g : Preserves (x.trim 1 t) (y.trim 1 t)) :
    Running d e newPage (update s newPage) y locals := by
  refine ⟨⟨h.caller, ?_⟩, h.toSaved.keepPage le g, h.stored, len.trans h.length,
    h.tags, h.next, ?_, fun i hi => g.fresh i (h.fresh i hi), ok⟩
  · let ⟨retired, dead, allocs⟩ := h.allocs
    refine ⟨retired, dead, ?_⟩
    dsimp only [update, WriterBytes.update]
    rw [allocs]
    rfl
  · intro i hi
    have large : 1 < i := Nat.lt_trans
      (show 1 < lastId e from by cases e <;> simp only [lastId] <;> decide)
      (Nat.lt_of_lt_of_le h.next hi)
    exact (WriterBytes.findOther (Nat.ne_of_gt large) s.mem newPage).trans
      (h.free i hi)

abbrev copyArgs (id k : Nat) (data : Bytes) :=
  [(slice .mut, part k data.length), (slice .shared, arg id data)]

variable {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
  {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock}
  {dst k id u align : Nat} {xs ys : Slots} {ts us : TbTrace.Tags} {target : Nat}
  {av : List Operand} {aa : UnwindAction} {old : Option Val} {mode : Mutability}

theorem Running.copy (h : Running d e page s x locals)
    (owner : Owner x t) (active : (x.path id).active u)
    (source : findAllocation id s.mem.allocations =
      some ⟨id, align, mode, storage data, true⟩)
    (ne : id ≠ 1) (bound : k + data.length ≤ page.length)
    (same : x.apply st = st) (mem : st.mem = s.mem) (tags : st.memTags = s.memTags)
    (head : st.frames = f :: rest) (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (endBlock : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .coreCall (.sliceCopyFromSlice byte)
      av ⟨dst, []⟩ (some target) aa)
    (admitted : coreCallOperandsAdmittedV2 f.frame.locals
      (.sliceCopyFromSlice byte) av ⟨dst, []⟩ = true)
    (place : (!moveDefinitelyDisjoint av ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals av ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? b.locals dst = some .unit)
    (actual : evalArgOperandsTb b.locals f.frame.locals f.localTags st av =
      .ok (copyArgs id k data, [tag t, tag u], xs, ts, st))
    (live : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (recv : tbCoreRecvFacts {} av (copyArgs id k data) = .ok {})
    (saved : put dst xs ts .unit .none = some (ys, us))
    (next : ∀ y, let page' := LeafBuild.write page k data
      Running d e page' (update s page') y locals →
      Preserves (x.trim 1 t) (y.trim 1 t) →
      Runs p mi post (jump f rest (y.apply (update st page')) target ys us)) :
    Runs p mi post st := by
  let page' := LeafBuild.write page k data
  have found := h.backing
  rw [← mem] at found source
  let ⟨y, call, ok, keep⟩ :=
    WriterCopy.copyFromSlice dst (mem.symm ▸ h.valid) owner.exclusive active
      source found ne bound h.small
      (fun _ _ => by rw [tags, h.tags]; rfl)
  have len : page'.length = page.length :=
    Anneal.MirSymExec.V2.listSplice_length bound
  rw [same, ← tm, ← vt] at call
  rw [← tm] at recv
  rw [mem] at ok
  exact TbTrace.core head body block endBlock term admitted place dest actual
    live recv call rfl rfl saved (next y (h.updatePage owner.above len ok keep)
      keep)

end LeafState
