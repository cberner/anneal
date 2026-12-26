-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageInputSpec

namespace BranchInput
open Trusted.MirAst Trusted.MirSemantics Spec PageInput

-- The generic Page implementation holds one shared slice. Keep its
-- storage distinct from the bytes and from the BranchAccessor.
abbrev wrapper : PtrVal := ⟨some 2, 0, .isize⟩
abbrev accessor : PtrVal := ⟨some 3, 0, .isize⟩

def input (page : Bytes) (ws : List AllocByte) (w : Option Nat) : Query :=
  ⟨[.ptr wrapper, width w], ⟨⟨2, 3, .shared, ws, true⟩ ::
    (supplied .shared page).allocations⟩⟩

def query (page : Bytes) (ws bs : List AllocByte) (index : Option Nat) :
    Query :=
  let args := match index with
    | none => []
    | some i => [word i]
  ⟨.ptr accessor :: args, ⟨⟨3, 3, .shared, bs, true⟩ ::
    (input page ws none).callerMem.allocations⟩⟩

def record (n : Nat) (w : Option Nat) : Val :=
  .tuple [.ptr wrapper, word n, width w]

end BranchInput
