-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageInputSpec

namespace Write
open Trusted.MirAst Trusted.MirSemantics Spec PageInput

-- A byte update leaves the surrounding bytes, including any provenance
-- in the padding, and every other allocation unchanged.
noncomputable def put (cm : CallerMemory) (p : PtrVal) (i : Nat) (xs : Bytes) :
    Option CallerMemory := do
  let id ← p.allocId
  let a ← findAllocation id cm.allocations
  let start := p.offsetBytes.toNat + i
  let bytes := a.bytes.take start ++ storage xs ++
    a.bytes.drop (start + xs.length)
  return ⟨replaceAllocation { a with bytes } cm.allocations⟩

-- The tag survives an abort from a short count field or an out-of-range
-- count. No other bytes may change on either path.
noncomputable def start (cm : CallerMemory) (p : PtrVal) (len : UInt64)
    (tag : BitVec 8) (count : Nat) (builder : Val) : Option TerminalOut := do
  if len.toNat = 0 then return .aborted cm
  let tagged ← put cm p 0 [tag]
  if 4 ≤ len.toNat ∧ count < 65536 then
    let result ← put tagged p 2 (little 2 count)
    return .returned ⟨builder, result⟩
  else return .aborted tagged

end Write
