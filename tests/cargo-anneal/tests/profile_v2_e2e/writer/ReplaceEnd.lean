-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplaceEntry

namespace Replace
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine
open WriterPage (raw rawPage)

-- The root stays on the original page. Its new checksum marks it
-- dirty, but its length remains three. The copied value is the only
-- new live allocation in caller memory.
noncomputable def published : Out :=
  let root := Val.adtVal 1 (.tuple [.tuple [rawPage, raw .i128 999, raw .i64 3]])
  let t := query root
  let buf := result.map (fun b => AllocByte.init (UInt8.ofNat b.toNat) none)
  let copied := (Hit.word 9).map (fun b => AllocByte.init (UInt8.ofNat b) none)
  let cm := t.callerMem.allocations
  ⟨.adtVal 0 (.tuple [.adtVal 1 (.tuple [guard])]),
    ⟨cm ++ [⟨14, 3, .mut, buf, true⟩, ⟨27, 0, .mut, copied, true⟩]⟩⟩

theorem last : EmptyEdit.execute engine resume 3600 writes taken = some published := by
  unfold engine
  rw [← SlotScan.execute]
  redb_kernel_refl

end Replace
