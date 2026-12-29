-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FirstInsertLayout
import EditProof

namespace FirstInsert
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete
open WriterPage (page readPage)
open EmptyEdit (ptr byteValue)
open Direct.Example (Cache backend initialCache)

variable (fixed : Bool)

noncomputable def task : EditCheck.Worker State :=
  ⟨test fixed, workerId fixed, body fixed, schedule fixed, 3600, none⟩

noncomputable def check := (task fixed).check (method fixed) (init fixed)

-- Publish the fresh page to the private transaction only when all
-- bytes match. Check the same image in the returned memory.
noncomputable def store : Bool → Cache
  | false => initialCache
  | true => ⟨PageLog.put initialCache.read page (some (image fixed)),
      PageLog.put initialCache.live page (some ()), true⟩

noncomputable def history : Payment.History Cache :=
  ⟨fun i => store fixed (i != 0), [(page, some (image fixed))]⟩

noncomputable def adapter := (task fixed).adapter (history fixed)

theorem prepared : (task fixed).Prepared (method fixed) backend (history fixed) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i p out seen
    cases i with
    | zero =>
      cases seen
      exact ⟨rfl, rfl⟩
    | succ => cases seen
  · cases fixed <;> rfl

-- One allocation, a writable and a shared loan, the page number,
-- the queue merge and one drop of the mutable handle.
def calls := [59, 64, 57, 56, 15, 17]

noncomputable def observed :=
  (EmptyEdit.record (engine fixed) (resume fixed) (input fixed) calls).isSome

-- Observe the entire result, including the allocation order, root
-- layout and page padding. Only the header field and the reserved
-- page differ from the initial caller memory.
noncomputable def firstReturn : Out :=
  let root := Val.adtVal 1 (.tuple [.tuple [WriterPage.rawPage, WriterPage.raw .i128 999,
    WriterPage.raw .i64 1]])
  let b := if fixed then WriteSeq.body_7 else WriteSeq.body_6
  let table := EmptyEdit.call b fixed root
  let rows := (input fixed).callerMem.allocations
  let payload := (image fixed).map fun x => AllocByte.init (UInt8.ofNat x.toNat) none
  let page := Allocation.mk 14 3 .mut payload true
  ⟨EmptyEdit.success, ⟨table.callerMem.allocations.take 3 ++
    (rows.drop 3).dropLast ++ [page]⟩⟩

end FirstInsert
