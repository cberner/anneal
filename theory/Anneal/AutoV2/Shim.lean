-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.NotationExtra
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas

@[expose] public section

/-! Scratch only: stand-ins for definitions that only the lower sessions add. On
this base, no place holds a reference. -/

namespace Anneal.InitLemmas

open Trusted.MirAst Trusted.MirSemantics

@[reducible] noncomputable def optionPayloadOffsetV2 : MirTy → Option Nat :=
  optionSomeOffsetV2
noncomputable def tyHasRefLeafV2 : MirTy → Bool := fun _ => false
noncomputable def isRefHolderTyV2 : MirTy → Bool := fun _ => false
noncomputable def loadRefHolderV2 (_ : MemoryState) (_ : Bool) (_ : MirTy)
    (_ : PtrVal) : Except FaultKind (AllocId × Val) := .error .unsupported
noncomputable def refHolderValidV2 (_ : MemoryState) (_ : Mutability)
    (_ : MirTy) (_ : PtrVal) : Except FaultKind Unit := .error .unsupported
noncomputable def innerRefSpanV2 (isMut : Bool) (pt : MirTy) (v : Val) :
    List (Bool × AllocId × Nat × Nat) :=
  match pt, v with
  | .slice elem, .slicePtr p len =>
    match layoutOfTyV2 elem, p.allocId with
    | some lay, some aid => [(isMut, aid, p.offsetBytes.toNat, len.toNat * lay.size)]
    | _, _ => []
  | .str, .slicePtr p len =>
    match p.allocId with
    | some aid => [(isMut, aid, p.offsetBytes.toNat, len.toNat)]
    | none => []
  | pt, .ptr p =>
    match layoutOfTyV2 pt, p.allocId with
    | some lay, some aid => [(isMut, aid, p.offsetBytes.toNat, lay.size)]
    | _, _ => []
  | _, _ => []

end Anneal.InitLemmas

end
