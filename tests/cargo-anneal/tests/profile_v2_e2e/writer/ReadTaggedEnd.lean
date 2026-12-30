-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TaggedInsert
import LookupWordEnd
import LookupSliceEnd

namespace ReadAfterEdit.Borrowed
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine

-- Both closure environments borrow the page handle and its accessor.
-- At the fifth checkpoint the lookup is inside Option::map. The
-- suspended caller must still own both transient protectors.
private def protectedAt (id : Nat) (s : StateTb) :=
  s.frames.any fun f =>
    match f.pending with
    | some (.optionMap owner) =>
      f.frame.defId == id && f.frame.blockIdx == 18 &&
        s.tbState.frames.any fun saved =>
          saved.frameId == owner && saved.protectedTags.length == 2
    | _ => false

example : protectedAt 44 Word.state0 = false ∧
    protectedAt 44 Word.state4 = true ∧
    protectedAt 39 Slice.state0 = false ∧
    protectedAt 39 Slice.state4 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> redb_kernel_refl

private theorem observed {id fault q ids ret}
    (result : EmptyEdit.record (borrows id) (replyTb id fault) q ids =
      some ⟨ret, q.callerMem⟩) : Tagged id fault q ids ret :=
  EmptyEdit.recordedCall result

noncomputable def insertedTb (fixed : Bool) :=
  Caller.invoke (FirstInsert.Tagged.machine fixed)
    (FirstInsert.Tagged.resume fixed) (FirstInsert.input fixed) 3600

private theorem returned (fixed : Bool) :
    insertedTb fixed = some (FirstInsert.firstReturn fixed) := by
  cases fixed
  · exact FirstInsert.Tagged.checked.2.2.1.2.2.1
  · exact FirstInsert.Tagged.checked.1.2.1.2.2.1

-- Use each tagged insertion's actual public result for both reads.
theorem reads (fixed : Bool) :
    AfterWith borrows replyTb (insertedTb fixed) fixed
      (if fixed then .word FirstInsert.keyWord
       else .bytes (FirstInsert.key false))
      1 hit (guardAt (FirstInsert.valueStart fixed)
        (FirstInsert.value fixed).length)
      (some (FirstInsert.value fixed)) := by
  cases fixed
  · refine ⟨_, returned false, observed ?_, ?_, observed Slice.recorded, ?_⟩ <;>
      redb_kernel_refl
  · refine ⟨_, returned true, observed ?_, ?_, observed Word.recorded, ?_⟩ <;>
      redb_kernel_refl

-- The tagged reader must release both temporary owners even if
-- the page service reports an error instead of creating a handle.
theorem failure :
    ∃ out, insertedTb true = some out ∧
      Tagged (lenId true) true (table out.callerMem) refused closed ∧
      Tagged (getId true) true (request out.callerMem 10) refused closed := by
  refine ⟨_, returned true, observed ?_, observed ?_⟩ <;> redb_kernel_refl

end ReadAfterEdit.Borrowed
