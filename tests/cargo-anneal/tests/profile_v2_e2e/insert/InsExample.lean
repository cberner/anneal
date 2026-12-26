-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsExact
public import InsWitness

@[expose] public section

namespace Insert.Example

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


private theorem pageDecoded : decodePage fmt raw = some (.leaf rows) := rfl

private theorem answer (long : Bool) : Inspect.decision (input long) 0 raw rows = !long := by
  cases long <;> rfl

/-- The offset tables add eight bytes. A one-byte key and one-byte
value fit exactly. Increasing the value length by one rejects. -/
theorem boundary (long : Bool) :
    BehaviorTbWith prog tbProgramMeta ((input long).query caller)
      (.returned ⟨.bool (!long),caller⟩) := by
  have fit : LeafFits fmt raw rows :=
    ⟨by decide,by decide,fun _ _ => ⟨True.intro,True.intro⟩,by decide⟩
  have exactRun := sufficient_insert_inplace_space (rows := rows) (d := input long)
    (valid long) (image long) pageDecoded fit
    (by cases long <;> decide) (by cases long <;> decide)
  rw [exactRun.2.2,answer]

end Insert.Example
