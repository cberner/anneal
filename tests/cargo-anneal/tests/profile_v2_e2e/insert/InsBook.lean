-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsLedger
public import Advance

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec
open Search.U64 (Safe)

structure Book (start s : StateTb) (pads : List Pad) : Prop where
  top : Top start 1 []
  safe : Safe start
  ledger : Ledger start.mem pads s
  frames : s.tbState.frames = start.tbState.frames
  caller : s.callerMem = start.callerMem
  next : start.nextFrameId ≤ s.nextFrameId
  grow : Grows start s

variable {start s u : StateTb} {pads : List Pad} {x : Pad}

theorem topOf (initial : Top start 1 []) (frames : s.tbState.frames = start.tbState.frames)
    (next : start.nextFrameId ≤ s.nextFrameId) (g : Grows start s) : Top s 1 [] := by
  let ⟨tags,eq,lt,below,protect⟩ := initial
  exact ⟨tags,frames.trans eq,Nat.lt_of_lt_of_le lt next,below,
    fun p hp => g.tags (protect p hp)⟩

namespace Book

theorem beginAt (top : Top s 1 []) (restored : Restored s.callerMem s.mem) :
    Book s s [] := by
  let safe := Safe.start top restored
  exact ⟨top,safe,⟨restored,rfl,fun _ lo hi => False.elim (Nat.not_lt_of_ge lo hi),safe.clear⟩,
    rfl,rfl,Nat.le_refl _,Grows.refl _⟩

theorem current (h : Book start s pads) : Top s 1 [] :=
  topOf h.top h.frames h.next h.grow

theorem stable (h : Book start s pads) (p : Stable s u) : Book start u pads :=
  ⟨h.top,h.safe,h.ledger.stable p,p.frames.trans h.frames,p.caller.trans h.caller,
    Nat.le_trans h.next p.next,h.grow.trans (Grows.ofPreserve p.toPreserve)⟩

theorem add {ty : MirTy} {v : Val} {t : TbTagVal}
    (h : Book start s pads) (size : x.bs.length = x.lay.size)
    (g : Grows s (Promotion.packed s x.lay ty v t x.bs)) :
    Book start (Promotion.packed s x.lay ty v t x.bs) (pads ++ [x]) :=
  ⟨h.top,h.safe,h.ledger.packed size g,h.frames,h.caller,h.next,h.grow.trans g⟩

theorem first (h : Book start s (x :: pads)) :
    ∃ u, deallocateLocalTb s (Ledger.resident start.mem.nextAllocId) = .ok u ∧
      Top u 1 [] ∧ u.callerMem = start.callerMem ∧ Ledger (Ledger.after start.mem x) pads u := by
  let ⟨u,step,rest,caller,frames,next,grows⟩ := h.ledger.release
  have g := grows start h.grow (unused h.safe.fresh)
  exact ⟨u,step,topOf h.top (frames.trans h.frames)
    (Nat.le_trans h.next (Nat.le_of_eq next)) g,caller.trans h.caller,rest⟩

end Book
end Insert
