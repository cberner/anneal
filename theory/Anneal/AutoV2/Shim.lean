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

noncomputable def tyHasRefLeafV2 : MirTy → Bool := fun _ => false
noncomputable def isRefHolderTyV2 : MirTy → Bool := fun _ => false
noncomputable def loadRefHolderV2 (_ : MemoryState) (_ : Bool) (_ : MirTy)
    (_ : PtrVal) : Except FaultKind (AllocId × Val) := .error .unsupported
noncomputable def refHolderValidV2 (_ : MemoryState) (_ : Mutability)
    (_ : MirTy) (_ : PtrVal) : Except FaultKind Unit := .error .unsupported
noncomputable def innerRefSpanV2 (_ : Bool) (_ : MirTy) (_ : Val) :
    List (Bool × AllocId × Nat × Nat) := []

end Anneal.InitLemmas

end
