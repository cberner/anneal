-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageInputSpec
import LeafBuildSpec

namespace LeafInput
open Trusted.MirAst Trusted.MirSemantics Spec PageInput LeafBuild

abbrev builder : PtrVal := ⟨some 2, 0, .isize⟩

def record (l : Layout) (s : LeafBuild.State) : Val :=
  .tuple [view s.page, width l.config.keyWidth, width l.config.valueWidth,
    word l.count, word l.keyBytes, word s.written]

def arg (id : Nat) (xs : Bytes) : Val :=
  .slicePtr ⟨some id, 0, .isize⟩ (UInt64.ofNat xs.length)

-- The two inputs may be empty. They are distinct from the mutable
-- receiver and from the entire allocation being written.
def inputs (e : Entry) : List Allocation :=
  [⟨3, 0, .shared, storage e.1, true⟩, ⟨4, 0, .shared, storage e.2, true⟩]

def memory (page : Bytes) (bs : List AllocByte) (rest : List Allocation) :
    CallerMemory :=
  ⟨⟨2, 3, .mut, bs, true⟩ :: ⟨1, 0, .mut, storage page, true⟩ :: rest⟩

def append (page : Bytes) (bs : List AllocByte) (e : Entry) : Query :=
  ⟨[.ptr builder, arg 3 e.1, arg 4 e.2], memory page bs (inputs e)⟩

def finish (page : Bytes) (bs : List AllocByte) : Query :=
  ⟨[.ptr builder], memory page bs []⟩

end LeafInput
