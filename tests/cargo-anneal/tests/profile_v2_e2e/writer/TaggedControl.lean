-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TaggedWord0

namespace FirstInsert.Tagged
open Trusted.MirAst Trusted.MirSemantics Update Update.Machine

-- Moving the builder clears its tag slot. An empty slot can be
-- cleared again. A missing slot prevents the move. Keep the operand,
-- locals and page bytes unchanged in all three cases.
private noncomputable def builderMove := do
  let s := Word.state0
  let w := (task true).t
  let f :: rest := s.frames | none
  let b ← activeFrameBody w.e.program f.frame
  let bb ← b.basicBlocks[f.frame.blockIdx]?
  let .call _ ops _ _ _ := bb.terminator | none
  let [.move ⟨slot, []⟩] := ops | none
  let blank := { f with localTags := f.localTags.set slot .none }
  let short := { f with localTags := f.localTags.take slot }
  let observe := fun x => (w.view.abi.args x ops).isSome
  return (observe s, observe { s with frames := blank :: rest },
    observe { s with frames := short :: rest })

example : builderMove = some (true, true, false) := by redb_kernel_refl

-- Stop at the call to the allocator. Remove only the root tag on
-- the reserve. The bytes, request and result destination are
-- unchanged, but the allocator can no longer read the spare page.
private noncomputable def accepted (s : StateTb) : Bool :=
  match resume true s with
  | some (59, _) => true
  | _ => false

private noncomputable def allocation := do
  let s ← cut true 84 [] Word.state0
  let lost := { s with allocRootTags := s.allocRootTags.filter (fun a => a.1 != 14) }
  return (accepted s, accepted lost)

example : allocation = some (true, false) := by redb_kernel_refl

end FirstInsert.Tagged
