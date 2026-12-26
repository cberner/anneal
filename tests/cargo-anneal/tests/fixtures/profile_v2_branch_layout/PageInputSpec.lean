-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec

namespace PageInput
open Trusted.MirAst Trusted.MirSemantics Spec

def storage (xs : Bytes) :=
  xs.map fun x => AllocByte.init (UInt8.ofBitVec x) none

def supplied (mode : Mutability) (xs : Bytes) : CallerMemory :=
  ⟨[⟨1, 0, mode, storage xs, true⟩]⟩

abbrev base : PtrVal := ⟨some 1, 0, .isize⟩

def view (xs : Bytes) := Val.slicePtr base (UInt64.ofNat xs.length)

def width (w : Option Nat) := Val.optionVal (w.map word)

def fits (w : Option Nat) : Prop :=
  ∀ n, w = some n → n < 18446744073709551616

-- The buffer may start at a nonzero offset inside the allocation.
noncomputable def buffer (cm : CallerMemory) (p : PtrVal) (n : UInt64) :
    Option Bytes :=
  match p.allocId with
  | none => none
  | some id =>
    match readBytes (entryMemoryWithCaller cm) ⟨id, p.offsetBytes.toNat⟩
        n.toNat 0 with
    | .error _ => none
    | .ok bs => (initBytes? bs).map (List.map UInt8.toBitVec)

end PageInput
