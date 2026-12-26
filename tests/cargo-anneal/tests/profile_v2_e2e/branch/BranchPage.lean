-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchArrayRead

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Child.Access.Chunk

abbrev caller (h : Chunk) :=
  h.c.b.k.frame 3 16 1 (h.slots unset unset dead dead) (h.tags .none .none)

abbrev decoder (h : Chunk) (s : StateTb) :=
  nextLink s h.caller h.c.b.k.rest 22 17

abbrev decoded (h : Chunk) (s : StateTb) (xs : Bytes) :=
  h.c.b.k.atPc s 3 17 0 (h.slots (live (number xs)) unset dead dead)
    (h.tags numberTag .none)

variable {s : StateTb} {xs : Bytes}

theorem input (m : MemoryState) (size : xs.length = 8) :
    Valid m [(octets,array xs)] [octets] [array xs] := by
  have octetList : ∃ a b c d e f g h, xs = [a,b,c,d,e,f,g,h] := by
    cases xs
    · cases size
    rename_i _ xs
    cases xs
    · cases size
    rename_i _ xs
    cases xs
    · cases size
    rename_i _ xs
    cases xs
    · cases size
    rename_i _ xs
    cases xs
    · cases size
    rename_i _ xs
    cases xs
    · cases size
    rename_i _ xs
    cases xs
    · cases size
    rename_i _ xs
    cases xs
    · cases size
    rename_i _ xs
    cases xs
    · exact ⟨_,_,_,_,_,_,_,_,rfl⟩
    · cases size
  have vx := valid_input size
  refine ⟨rfl,rfl,?_,rfl,?_,?_⟩
  · change (checkValV2 (array xs) octets && true) = true
    rw [vx]
    rfl
  all_goals
    let ⟨_,_,_,_,_,_,_,_,eq⟩ := octetList
    subst xs
    rfl

theorem decode (h : Chunk) (below : Below s.nextFrameId s.tbState.frames)
    (size : xs.length = 8) :
    ∃ u, Steps h.c.b.prog (h.invoke s xs) (h.decoded u xs) ∧ Stable s u := by
  let st := h.invoke s xs
  have ready : Stable s st := overlay _ _
  have params : Params st [octets] [array xs] [inputTag] := .plain rfl .nil
  have push : evalStepTbWith h.c.b.prog tbProgramMeta 0 st = continuing
      (enterCalleeTb tbProgramMeta h.c.b.prog h.caller h.c.b.k.rest st pageDef pageBody
        [(octets,array xs)] [inputTag] (localPlace 22) (some 17)) := rfl
  let ⟨u,_,call,pres,top,args⟩ := direct (input st.mem size) below params rfl rfl rfl push
  cases args with
  | plain _ tail =>
    cases tail
    have start : Steps h.c.b.prog st (pageStart (h.decoder s) u xs) := call
    let body := page_number h.c.b.entry (h.decoder s) u size
    let last := pageEnd (h.decoder s) u xs
    have finish : Stable u last := overlay _ _
    let slots := callSlots xs (live (number xs)) dead dead dead dead dead
    have ret : evalStepTbWithState h.c.b.prog tbProgramMeta 0 last =
        retDirect last s.nextFrameId slots h.c.b.k 3 17 22 body_3.locals
          (h.slots unset unset dead dead) (h.tags .none .none) pageTy (number xs) numberTag := rfl
    let ⟨z,step,keep⟩ := pop (ready.toPreserve.trans (pres.trans finish.toPreserve))
      (finish.top top) (slots := slots) (fun _ => rfl) (valid size)
      (tys := body_3.locals) (ls := h.slots unset unset dead dead) (ts := h.tags .none .none)
      (dst := 22) (tag := numberTag) (fun _ => rfl) rfl rfl rfl ret
    exact ⟨z,Steps.thenDo start (Steps.thenDo body step),keep⟩

end Child.Access.Chunk
end Branch
