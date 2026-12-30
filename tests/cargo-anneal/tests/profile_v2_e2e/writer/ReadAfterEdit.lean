-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FirstInsertCheck
import SliceInsertCheck
import LastCheck
import ReplaceClient
import HitCheck
import HitDropCheck
import ReadQueries

namespace ReadAfterEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine
open WriterPage

noncomputable def reply (id : Nat) (fault : Bool) :=
  WriterPage.resume (sequential id) (answer fault)

def Observed (id : Nat) (fault : Bool) :=
  ObservedWith (sequential id) (reply id fault)

private theorem returned {e : Engine State} {f : EmptyEdit.Stub State}
    {q ids out} (ok : EmptyEdit.record e f q ids = some out) :
    Caller.invoke e f q 3600 = some out :=
  (EmptyEdit.recordedCall ok).1.2.2.1

private theorem observed {id fault q ids ret}
    (result : EmptyEdit.record (sequential id) (reply id fault) q ids =
      some ⟨ret, q.callerMem⟩) : Observed id fault q ids ret :=
  EmptyEdit.recordedCall result

abbrev Reads := ReadsWith sequential reply
abbrev After := AfterWith sequential reply

noncomputable def first (fixed : Bool) :=
  Caller.invoke (FirstInsert.engine fixed) (FirstInsert.resume fixed)
    (FirstInsert.input fixed) 3600

theorem inserted (fixed : Bool) :
    After (first fixed) fixed
      (if fixed then .word FirstInsert.keyWord
       else .bytes (FirstInsert.key false))
      1 hit (guardAt (FirstInsert.valueStart fixed)
        (FirstInsert.value fixed).length)
      (some (FirstInsert.value fixed)) := by
  cases fixed
  · refine ⟨_, returned FirstInsert.returnedSlices, observed ?_,
      ?_, observed ?_, ?_⟩ <;> redb_kernel_refl
  · refine ⟨_, returned FirstInsert.returnedWord, observed ?_,
      ?_, observed ?_, ?_⟩ <;> redb_kernel_refl

theorem replaced :
    After (Caller.invoke Replace.engine Replace.resume Replace.input 6040)
      true (.word 1) 3 hit (guardAt 36 8) (some Replace.value) := by
  refine ⟨_, Replace.exercise.1, observed ?_, ?_, observed ?_, ?_⟩ <;>
    redb_kernel_refl

theorem removed :
    After (Caller.invoke Hit.engine Last.resume Last.input 3600)
      true (.word FirstInsert.keyWord) 0 cleared EmptyEdit.success none := by
  refine ⟨_, returned Last.sequence, observed ?_,
    ?_, observed ?_, ?_⟩ <;> redb_kernel_refl

-- Keep the first table and query. A failed page resolution must
-- propagate the error and drop both owners, with no page to release.
theorem failed :
    ∃ out, first true = some out ∧
      Observed (lenId true) true (table out.callerMem) refused closed ∧
      Observed (getId true) true (request out.callerMem 10) refused closed := by
  refine ⟨_, returned FirstInsert.returnedWord, observed ?_, observed ?_⟩ <;>
    redb_kernel_refl

noncomputable def guardQuery (out : Out) : Option Query := do
  let .adtVal 0 (.tuple [.adtVal 1 (.tuple [g])]) := out.ret | none
  Hit.receiver out.callerMem g

noncomputable def drop (result : Option Out) : Option Out :=
  (result.bind guardQuery).bind fun q =>
    Caller.invoke Hit.destructor Hit.onDrop q 3600

theorem dropped :
    drop (Caller.invoke Hit.engine Hit.resume Hit.input 3600) =
      some Hit.Drop.released := by
  rw [returned Hit.sequence]
  have state : (some Hit.publicReturn).bind guardQuery = Hit.Drop.query := by
    redb_kernel_refl
  unfold drop
  rw [state]
  have full := Hit.Drop.recorded
  cases got : Hit.Drop.query with
  | none => rw [got] at full; cases full
  | some q =>
    rw [got] at full
    change EmptyEdit.record Hit.destructor Hit.onDrop q [64] = _ at full
    exact returned full

theorem erased :
    After (drop (Caller.invoke Hit.engine Hit.resume Hit.input 3600))
      true (.word 1) 2 miss EmptyEdit.success none := by
  refine ⟨_, dropped, observed ?_, ?_, observed ?_, ?_⟩ <;> redb_kernel_refl

-- Add only a fresh key allocation to the post-destructor memory.
-- The duplicate value has moved from byte 44 to byte 28.
noncomputable def other :=
  let key := EmptyEdit.encode (.int .i64 false) (raw .i64 2)
  let cm := Hit.Drop.released.callerMem
  request ⟨cm.allocations ++ [⟨16, 3, .shared, key, true⟩]⟩ 16

theorem survives :
    Reads true other hit (.word 2) (guardAt 28 8) (some (Spec.little 8 9)) := by
  refine ⟨?_, observed ?_, ?_⟩ <;> redb_kernel_refl

end ReadAfterEdit
