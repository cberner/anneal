-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsFrameRoot
public import BranchCall

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Branch (memoryBody memoryId pageImplTy pageRef Buffer data PageCall)

/-- Validity for the actual &PageImpl, including its Arc and nested
entry checks. The Arc's dynamic payload may be a subslice of a larger
caller allocation. -/
structure PageRef (s : StateTb) (d : Input) (tag : TbTagVal)
    (p : PtrVal) (len : UInt64) (raw : Bytes) : Prop where
  buffer : Buffer s d.pid d.off p len raw
  ref : Ref s pageImplTy d.page tag
  nested : tbEntryNestedRefsValid s.mem pageRef d.page = .ok ()

variable {s u : StateTb} {d : Input} {tag : TbTagVal} {p : PtrVal} {len : UInt64} {raw : Bytes}

theorem PageRef.keep (h : PageRef s d tag p len raw) (pres : Preserve s u) :
    PageRef u d tag p len raw :=
  ⟨h.buffer.keep pres,h.ref.keep pres,by rw [pres.mem]; exact h.nested⟩

theorem PageRef.valid (h : PageRef s d tag p len raw) :
    Valid s.mem [(pageRef,d.page)] [pageRef] [d.page] := by
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl⟩
  have ok : refsValidInMemTb s.mem pageRef d.page (lookupLocalFacts 1 [])
      (lookupPointeeSize 1 []) [] [] = .ok () := h.ref.valid
  dsimp only [entryRefsValidTb,tbRefsValidList]
  rw [ok,h.nested]
  rfl

abbrev readCall (d : Input) (k : Link) (t : TbTagVal) : PageCall := ⟨2,k,d.pid,d.off,t⟩

theorem PageRef.memory {ls ls' : List LocalSlot}
    {ts : List TbTagVal} {ts' : TbTagVal → List TbTagVal}
    {b i dst target : Nat} (h : PageRef s d tag p len raw)
    (below : Below s.nextFrameId s.tbState.frames)
    (call : evalStepTbWith prog {} 0 s = continuing (enterCalleeTb {} prog
      (outer.frame 2 b i ls ts) outer.rest s memoryId memoryBody [(pageRef,d.page)] [tag]
      (localPlace dst) (some target)))
    (dest : ∀ u, resolvePlaceDestTb body_2.locals ls ts u (localPlace dst) slice =
      .ok (imm dst,u))
    (prev : get ls dst = some unset)
    (wr : Borrowed.set ls dst (live (data p len)) = some ls')
    (tags : ∀ y, Borrowed.set ts dst y = some (ts' y))
    (ret : ∀ z tv y, let k := nextLink s (outer.frame 2 b i ls ts) outer.rest dst target
      let c := readCall d k tv
      let current := c.done z (data p len) y
      evalStepTbWithState prog {} 0 current = retView current s.nextFrameId
        (c.slots (live (data p len)) dead dead) outer 2 target dst
        body_2.locals ls ts (data p len) y) :
    ∃ w r, Steps prog s (outer.atPc w 2 target 0 ls' (ts' r)) ∧
      Stable s w ∧ View w (data p len) r raw := by
  exact h.buffer.memory_call (entry := 2) (outer := outer) (owner := 2)
    (b := b) (i := i) (dst := dst) (target := target) (tys := body_2.locals)
    (ls := ls) (ls' := ls') (ts := ts) (ts' := ts')
    h.ref.live h.valid below call dest prev wr tags ret

end Insert
