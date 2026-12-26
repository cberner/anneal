-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditMir
import LeafInputSpec

namespace EditInput
open Trusted.MirAst Trusted.MirSemantics Spec PageInput
open LeafInput (memory builder arg)

def record (kw vw : Option Nat) (page : Bytes) :=
  Val.tuple [view page, width kw, width vw]

inductive Sources where
  | none
  | one (v : Bytes)
  | two (k v : Bytes)

def extra : Sources → List Allocation
  | .none => []
  | .one v => [⟨3, 0, .shared, storage v, true⟩]
  | .two k v => LeafInput.inputs (k, v)

def caller (page : Bytes) (bs : List AllocByte) (e : Sources) :=
  memory page bs (extra e)

noncomputable def delta (d : Int) :=
  Val.scalar ⟨.isize, true, truncateBits .isize (bvOfInt 128 d)⟩

noncomputable def shift (page : Bytes) (bs : List AllocByte) (i : Nat) (d : Int) :
    Query :=
  ⟨[.ptr builder, word i, delta d], caller page bs .none⟩

def replace (page : Bytes) (bs : List AllocByte) (i : Nat) (v : Bytes) : Query :=
  ⟨[.ptr builder, word i, arg 3 v], caller page bs (.one v)⟩

def insert (page : Bytes) (bs : List AllocByte) (i : Nat) (k v : Bytes) :
    Query :=
  ⟨[.ptr builder, word i, arg 3 k, arg 4 v], caller page bs (.two k v)⟩

end EditInput
