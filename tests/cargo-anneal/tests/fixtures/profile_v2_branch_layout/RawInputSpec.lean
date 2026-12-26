-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafInputSpec
import RawMir

namespace RawInput
open Trusted.MirAst Trusted.MirSemantics Spec PageInput
open LeafInput (builder arg memory)

inductive Kind where
  | branch (w : Option Nat) (n i : Nat)
  | mutator

abbrev Kind.ty : Kind → MirTy
  | .branch .. => RawMir.ty_2
  | .mutator => RawMir.ty_10

abbrev Kind.size : Kind → Nat
  | .branch .. => 48
  | .mutator => 16

abbrev Kind.offset : Kind → Nat
  | .branch .. => 16
  | .mutator => 0

def Kind.record (kind : Kind) (page : Bytes) : Val :=
  match kind with
  | .branch w n i => .tuple [view page, width w, word n, word i]
  | .mutator => .tuple [view page]

def check (sum : BitVec 128) := Val.scalar ⟨.i128, false, sum⟩

def extra : Option Bytes → List Allocation
  | none => []
  | some xs => [⟨3, 0, .shared, storage xs, true⟩]

def caller (page : Bytes) (bs : List AllocByte) (key : Option Bytes) :=
  memory page bs (extra key)

def first (page : Bytes) (bs : List AllocByte) (p : Page) (sum : BitVec 128) :
    Query :=
  ⟨[.ptr builder, pageVal p, check sum], caller page bs none⟩

def nth (page : Bytes) (bs : List AllocByte) (xs : Bytes) (p : Page)
    (sum : BitVec 128) (n : Nat) : Query :=
  ⟨[.ptr builder, arg 3 xs, pageVal p, check sum, word n],
    caller page bs (some xs)⟩

def finish (page : Bytes) (bs : List AllocByte) : Query :=
  ⟨[.ptr builder], caller page bs none⟩

def replace (page : Bytes) (bs : List AllocByte) (i : Nat) (p : Page)
    (sum : BitVec 128) : Query :=
  ⟨[.ptr builder, word i, pageVal p, check sum], caller page bs none⟩

end RawInput
