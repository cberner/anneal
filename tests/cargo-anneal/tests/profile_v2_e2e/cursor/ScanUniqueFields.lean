-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanRunSpec
import FieldBounds
import ScanLists

namespace Scan
open Spec

-- Primitive field witnesses cannot choose between two values for the
-- same bytes. The count and each endpoint are read from the page.
theorem sameLeaf {c : Config} {page : Bytes} {xs ys : List Entry}
    (one : Fields.LeafFields c page xs) (two : Fields.LeafFields c page ys) :
    xs = ys := by
  have count := one.header.count.read.symm.trans two.header.count.read
  apply sameList count
  intro i hi hj
  have keys := (one.entry hi).1.bytes
  have values := (one.entry hi).2.bytes
  rw [count] at keys values
  exact Prod.ext (keys.symm.trans (two.entry hj).1.bytes)
    (values.symm.trans (two.entry hj).2.bytes)

theorem sameBranch {c : Config} {page used other : Bytes}
    {ps qs : List Page} {ks js : List Bytes}
    (one : Fields.BranchFields c page used ps ks)
    (two : Fields.BranchFields c page other qs js) :
    ps = qs ∧ ks = js := by
  have count := one.header.count.read.symm.trans two.header.count.read
  constructor
  · apply sameList (by rw [one.count, two.count, count])
    intro i hi hj
    have le : i ≤ ks.length := Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq hi one.count)
    let ⟨p, atP, pBytes⟩ := one.child i le
    rw [count] at le pBytes
    let ⟨q, atQ, qBytes⟩ := two.child i le
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi, ← List.getElem?_eq_getElem hj,
      atP, atQ, pBytes.read.symm, qBytes.read]
  · apply sameList count
    intro i hi hj
    have keys := (one.keys.field i hi).bytes
    rw [count] at keys
    exact keys.symm.trans (two.keys.field i hj).bytes

end Scan
