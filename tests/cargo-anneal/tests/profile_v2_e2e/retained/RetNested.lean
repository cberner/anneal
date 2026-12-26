-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetDirect
public import RetResult

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search.U64 (Advance Progress Safe)

/-- A call site for a pair of retained measurements. The frame is the
caller suspended at its call terminator. -/
structure ReturnSite where
  k : Link
  owner : Nat
  block : Nat
  pc : Nat
  dst : Nat
  target : Nat
  tys : List MirTy
  ls : List LocalSlot
  ts : List TbTagVal

namespace ReturnSite

abbrev suspended (c : ReturnSite) := c.k.frame c.owner c.block c.pc c.ls c.ts
abbrev args (c : ReturnSite) (s : StateTb) (p q : PtrVal) (l : UInt64) (t w : TbTagVal) : Arguments :=
  ⟨nextLink s c.suspended c.k.rest c.dst c.target,p,q,l,t,w⟩

abbrev retTags := TbTagVal.seq [.none,.none]

abbrev slots (a : Arguments) (kept : List Entry) :=
  a.slots (live (retainedPair kept)) dead dead dead dead unset dead dead dead dead
    unset dead dead

/-- The concrete return instruction and destination in the captured
caller reduce to this equation. The pair value and state are arbitrary. -/
def ReturnsTo [UnitEntry] (c : ReturnSite) (s : StateTb) (p q : PtrVal) (l : UInt64) : Prop :=
  ∀ u t w (kept : List Entry),
    let a := c.args s p q l t w
    let st := a.atResult u kept.length (payloadBytes kept)
    evalStepTbWithState selected {} 0 st =
      retDirect st s.nextFrameId (slots a kept) c.k c.owner c.target c.dst
        c.tys c.ls c.ts retTy (retainedPair kept) retTags

private theorem validResult {fmt : Layout} {raw : Bytes} {xs kept : List Entry}
    {ids : List Nat} {cut : Nat} (fit : LeafFits fmt raw xs) (small : raw.length < Retained.limit)
    (edit : Retained.Erases 0 xs ids kept cut) :
    checkValV2 (retainedPair kept) retTy = true := by
  have count : kept.length ≤ xs.length := by rw [edit.count]; exact Nat.le_add_right _ _
  have n : kept.length < Retained.limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans count fit.2.1) (by decide)
  have b : payloadBytes kept < Retained.limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (edit.fits fit)) small
  change (checkValV2 (usize kept.length) unsigned &&
    (checkValV2 (usize (payloadBytes kept)) unsigned && true)) = true
  rw [valid n,valid b]
  rfl

/-- A nested call, including the return to the caller and installation
of the computed pair in the destination local. The two control flow
equalities depend only on the captured call site, with no assumptions
about callee behavior. -/
theorem invoke [UnitEntry] (c : ReturnSite) {s : StateTb} {p q : PtrVal} {l : UInt64} {ta ti : TbTagVal}
    {fmt : Layout} {raw : Bytes} {xs : List Entry} {ids : List Nat}
    {old : Option Val} {ls' : Val → List LocalSlot} {ts' : List TbTagVal}
    (safe : Safe s) (below : Below s.nextFrameId s.tbState.frames)
    (leaf : Shared s accessorStruct (.ptr p) ta) (query : Ref s indicesTy (.slicePtr q l) ti)
    (src : Source s (.ptr p) fmt raw xs.length)
    (decoded : decodePage fmt raw = some (.leaf xs)) (fits : LeafFits fmt raw xs)
    (small : raw.length < Retained.limit)
    (buffer : Buffer s.mem q 0 ids) (len : ids.length = l.toNat)
    (ordered : Retained.ValidIndices xs.length 0 ids)
    (call : evalStepTbWith selected {} 0 s = continuing
      (enterCalleeTb {} selected c.suspended c.k.rest s retainId retainBody
        [(accessor,.ptr p),(Retained.indexSlice,.slicePtr q l)] [ta,ti]
        (localPlace c.dst) (some c.target)))
    (ret : c.ReturnsTo s p q l)
    (dest : ∀ u, resolvePlaceDestTb c.tys c.ls c.ts u (localPlace c.dst) retTy =
      .ok (imm c.dst, u))
    (prev : get c.ls c.dst = some (.immediate old))
    (wr : ∀ v, set c.ls c.dst (live v) = some (ls' v))
    (tags : set c.ts c.dst retTags = some ts') :
    ∃ kept cut z, Retained.Erases 0 xs ids kept cut ∧
      Steps selected s (c.k.atPc z c.owner c.target 0 (ls' (retainedPair kept)) ts') ∧
      Progress s z ∧ MapperSlot s.mem z.mem := by
  let ⟨u,t,w,push,pres,top,ready⟩ :=
    push_retained safe below src.page.header leaf query call
  let a := c.args s p q l t w
  let grow := Search.Grows.ofPreserve pres
  let ⟨kept,cut,v,edit,steps,after⟩ := retained_steps (a := a) ready (src.grow grow)
    decoded fits small (buffer.grow grow) len ordered
  let cur := a.atResult v kept.length (payloadBytes kept)
  have frame : Restorable a u cur := after.keep (overlay _ _)
  let ⟨z,done,stable,frames⟩ := clean (frame.toProgress.top top)
    (slots := slots a kept) (fun _ => rfl)
  have advance := (Advance.preserve pres).trans frame.toProgress.toAdvance
  refine ⟨kept,cut,z,edit,push.thenDo (steps.thenDo (Steps.one ?_)),
    ⟨advance.trans (.preserve stable),frames⟩,?_⟩
  · unfold evalStepTbWith
    rw [ret v t w kept]
    unfold retDirect
    rw [done]
    dsimp only
    rw [write_at (validResult fits small edit) (dest z) prev (wr _) tags]
  · rw [stable.mem,← pres.mem]
    exact frame.slot

end ReturnSite
end Removals
