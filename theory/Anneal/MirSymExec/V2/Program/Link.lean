-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Reclaim
public import Anneal.MirSymExec.V2.Program.Steps

public section

/-!
# Combining execution segments across direct calls

A summary is a proof for every return link and continuation. Instantiating
the link reuses the callee's tree with the caller still on the stack. On a
normal return the caller must accept the result in the memory left after
reclaiming stack slots. An abort finishes the entire stack.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

structure Link where
  callers : List FrameState
  dst : Option Place
  target : Option BasicBlockId

@[expose] def root : Link := ⟨[], none, none⟩

@[expose] noncomputable def enter (link : Link) (id : DefId) (body : Body)
    (cm : CallerMemory) (m : MemoryState) (vs : List Val) : State :=
  stackStateV2
    (callFrameV2 id 0 0 (initLocalsLoop body vs 0 body.locals)
      link.dst link.target :: link.callers) cm m

/-- The continuation of a direct call, including the caller's exact
destination and return block. A caller cannot choose a favorable allocation
history or discard the result. -/
@[expose] def Accepts (p : Program) (link : Link) (post : TerminalOut → Prop)
    (out : TerminalOut) : Prop :=
  match out, link.callers with
  | .returned r, c :: rest =>
    ∃ dst t b bb id args d tt uw ty ls,
      link.dst = some dst ∧ link.target = some t ∧
      activeFrameBody p c = some b ∧
      Trusted.MirSemantics.getElem? b.basicBlocks c.blockIdx = some bb ∧
      bb.terminator = .call id args d tt uw ∧
      Trusted.MirSemantics.getElem? b.locals dst.localId = some ty ∧
      Nat.beq c.stmtIdx bb.statements.length = true ∧
      dst.projection.isEmpty = true ∧
      ∀ m, Restored r.callerMem m →
        writePlaceV2 b.locals c.locals m dst ty r.ret = .ok (ls, m) ∧
        RunsV2 p post (stackStateV2
          ({ c with blockIdx := t, stmtIdx := 0, locals := ls } :: rest)
          r.callerMem m)
  | _, _ => post out

theorem accepts_root {p : Program} {post : TerminalOut → Prop}
    {out : TerminalOut} (h : post out) : Accepts p root post out := by
  cases out <;> exact h

theorem accepts_abort {p : Program} {post : TerminalOut → Prop}
    {link : Link} {cm : CallerMemory}
    (h : Accepts p link post (.aborted cm)) : post (.aborted cm) := by
  exact h

theorem accepts_direct {p : Program} {post : TerminalOut → Prop}
    {c : FrameState} {rest : List FrameState} {lid t : Nat}
    {b : Body} {bb : BasicBlock} {id : DefId} {args : List Operand}
    {d : Place} {tt : Option BasicBlockId} {uw : UnwindAction} {ty : MirTy}
    {old : Option Val} {ls : List LocalSlot} {v : Val} {cm : CallerMemory}
    (hb : activeFrameBody p c = some b)
    (hbb : Trusted.MirSemantics.getElem? b.basicBlocks c.blockIdx = some bb)
    (ht : bb.terminator = .call id args d tt uw)
    (hty : Trusted.MirSemantics.getElem? b.locals lid = some ty)
    (he : Nat.beq c.stmtIdx bb.statements.length = true)
    (hv : checkValV2 v ty = true)
    (hl : Trusted.MirSemantics.getElem? c.locals lid = some (.immediate old))
    (hw : Trusted.MirSemantics.setElem? c.locals lid (.immediate (some v)) =
      some ls)
    (next : ∀ m, Restored cm m →
      RunsV2 p post (stackStateV2
        ({ c with blockIdx := t, stmtIdx := 0, locals := ls } :: rest) cm m)) :
    Accepts p ⟨c :: rest, some ⟨lid, []⟩, some t⟩ post (.returned ⟨v, cm⟩) :=
  ⟨_, _, b, bb, id, args, d, tt, uw, ty, ls, rfl, rfl, hb, hbb,
    ht, hty, he, rfl, fun m hm =>
      ⟨writePlaceV2_immediate_ok hv hl hw, next m hm⟩⟩

/-- Discharge a stop at any clean return block, independently of the frame's
other locals. Check extraction at the root and deallocation on nested
returns. The two checks serve different parts of the operational semantics. -/
theorem close_frame {p : Program} {post : TerminalOut → Prop}
    {link : Link} {cm : CallerMemory} {m m' : MemoryState}
    {f : FrameState} {b : Body} {bb : BasicBlock} {ty : MirTy} {v : Val}
    (h : Accepts p link post (.returned ⟨v, cm⟩))
    (hb : activeFrameBody p f = some b)
    (hbb : Trusted.MirSemantics.getElem? b.basicBlocks f.blockIdx = some bb)
    (he : Nat.beq f.stmtIdx bb.statements.length = true)
    (ht : bb.terminator = .return_) (hc : bb.cleanup = false)
    (hty : Trusted.MirSemantics.getElem? b.locals 0 = some ty)
    (hv : Trusted.MirSemantics.getElem? f.locals 0 =
      some (.immediate (some v)))
    (hd : f.retDst? = link.dst) (hg : f.retTarget? = link.target)
    (clean : Cleanup cm m m' f.locals)
    (hn : tyHasDynV2 ty = false)
    (hro : hasEscapingRodataPtr cm m ty v = false)
    (hstay : refsStayInCallerMem cm ty v = true)
    (hva : refsValidInMem m ty v = true)
    (hsp : spansPairwiseDisjoint (valueAccessSpans m ty v) = true)
    (hva' : refsValidInMem m' ty v = true)
    (hsp' : spansPairwiseDisjoint (valueAccessSpans m' ty v) = true) :
    RunsV2 p post (stackStateV2 (f :: link.callers) cm m) := by
  let ⟨hm, hr, hs⟩ := clean
  have hend := Nat.eq_of_beq_eq_true he
  have hstmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx =
      none := by rw [hend]; exact getElem?_length_none _
  cases link with
  | mk callers dst target =>
    cases callers with
    | nil =>
      refine runsV2_done (out := .returned ⟨v, cm⟩) ?_ h
      rw [evalStepV2_term_single rfl hb hbb hend (by rw [ht]; rfl)]
      exact evalTerminatorV2_return_ok_of_retMem ht hc hty hv hro hstay
        hva hsp hm hn
    | cons c rest =>
      let ⟨dst', t, body, block, id, args, d, tt, uw, dstTy, ls, hdst,
        htgt, hcb, hcbb, hcall, hdest, hlen, hemp, cont⟩ := h
      let ⟨hw, hnext⟩ := cont m' hs
      exact runsV2_step (evalStepV2_return_call_ok hb hbb hstmt he ht hc
        hty hv hr hva' hsp' (hd.trans hdst) (hg.trans htgt) hcb hcbb
        hcall hdest hlen hemp hw hn) hnext

end Anneal.MirSymExec.V2.ProgramExec
