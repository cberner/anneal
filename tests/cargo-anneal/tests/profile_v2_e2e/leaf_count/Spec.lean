-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Tree Borrows checks non-pointer provenance on just the scalar read.
This imposes no constraint on the page reference or width options. -/
noncomputable def plainCount (q : Query) : Prop :=
  ∀ (p : PtrVal) aid a, q.args = [.ptr p] → p.allocId = some aid →
    findAllocation aid q.callerMem.allocations = some a →
      tbBytesHaveNoProv ((a.bytes.drop (p.offsetBytes.toNat + 48)).take 8) = true

/-- The getter returns exactly the count stored in the fourth field and
preserves the caller memory. -/
noncomputable def count (q : Query) (v : Val) : Prop :=
  ∃ p : PtrVal, ∃ aid a, q.args = [.ptr p] ∧ p.allocId = some aid ∧
    findAllocation aid q.callerMem.allocations = some a ∧
    decodeValV2 .little (.int .isize false)
      ((a.bytes.drop (p.offsetBytes.toNat + 48)).take 8) = .ok (some v)

def exactCount (p : Program) (tm : TbProgramMeta) : Prop :=
  ∃ b, Trusted.MirSemantics.getElem? p.bodies 0 = some b ∧
    b.identity = "rust-path-v1::tree_store::btree_base::LeafAccessor::<'a>::num_pairs" ∧
    BodyStaticAdmittedTb p b = true ∧
    ∀ q, ValidEntryArgsTb b q → plainCount q →
      WellFormedTbWith p tm q ∧ ¬ DivergesTbWith p tm q ∧
      ∃ v, count q v ∧
        ∀ out, BehaviorTbWith p tm q out ↔ out = .returned ⟨v, q.callerMem⟩

end Spec
