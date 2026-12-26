-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawDispose
import WriterSpill

namespace RawIndex
open SharedHeap (Found)
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp WriterHeap TbTrace
open SharedUse (usize)
open LeafRecord (wordBytes wordField)
open Spec (word)

variable {s st : StateTb} {x : Heap} {id n t : Nat}

private theorem load
    (h : RawState.Held x s (WriterSpill.allocation id ⟨8, 3⟩ (wordBytes n)) t)
    (valid : Valid s.mem x) (fit : n < 2 ^ 64) (active : (x.path id).active t)
    (mem : st.mem = s.mem) (roots : st.allocRootTags = s.allocRootTags) :
    ∃ y, loadIndirectTb (x.apply st) usize ⟨id, 0⟩
        (tbLookupRootTag id (x.apply st).allocRootTags) =
        .ok (y.apply st, some (word n), .none) ∧
      Valid s.mem y ∧ Preserves x y := by
  have hit : findAllocation id st.mem.allocations =
      some ⟨id, 3, .mut, wordBytes n, true⟩ := mem.symm ▸ h.lookup
  have found : Found st.mem id 8 :=
    ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans hit, rfl, rfl⟩
  let ⟨y, access, ok, keep⟩ := WriterHeap.read (s := st) (off := 0) (len := 8)
    rules (mem.symm ▸ valid) found active (Nat.le_refl 8)
  have root : tbLookupRootTag id (x.apply st).allocRootTags = some t :=
    roots.symm ▸ h.root
  have bytes : readBytes (y.apply st).mem ⟨id, 0⟩ 8 3 = .ok (wordBytes n) :=
    readBytes_ok_of_alloc (m := st.mem) (place := ⟨id, 0⟩)
      (size := 8) (alignLog2 := 3) hit rfl rfl rfl
  have clean : tbCheckMemProvOk (y.apply st).mem id 0 8 usize (word n) =
      true := by
    change tbCheckMemProvOk st.mem id 0 8 usize (word n) = true
    rw [tbCheckMemProvOk, hit]
    exact (wordField fit).clean
  refine ⟨y, ?_, mem ▸ ok, keep⟩
  simp only [loadIndirectTb, root, loadIndirectV2,
    show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl, access, bytes,
    (wordField fit).decoded, clean]
  rfl

theorem read {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
    {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock}
    {src dst : Nat} {ys : Slots} {us : TbTrace.Tags}
    (h : RawState.Held x s (WriterSpill.allocation id ⟨8, 3⟩ (wordBytes n)) t)
    (valid : Valid s.mem x) (fit : n < 2 ^ 64) (active : (x.path id).active t)
    (same : x.apply st = st) (mem : st.mem = s.mem)
    (roots : st.allocRootTags = s.allocRootTags) (head : st.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨dst, []⟩ (.use (.copy ⟨src, []⟩))))
    (dest : placeStaticTyV2 b.locals ⟨dst, []⟩ = some usize)
    (ty : Trusted.MirSemantics.getElem? b.locals src = some usize)
    (val : Trusted.MirSemantics.getElem? f.frame.locals src =
      some (.indirect ⟨id, 0⟩))
    (saved : put dst f.frame.locals f.localTags (word n) .none = some (ys, us))
    (next : ∀ y, Valid s.mem y → Preserves x y →
      Runs p mi post (advance f rest (y.apply st) ys us)) :
    Runs p mi post st := by
  let ⟨y, loaded, ok, keep⟩ := load h valid fit active mem roots
  rw [same] at loaded
  refine TbTrace.assign head body block stmt dest ?_ (SharedArith.word_ok fit)
    saved rfl (next y ok keep)
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  simp only [readPlaceTb, ty, val, loaded]
  rfl

end RawIndex
