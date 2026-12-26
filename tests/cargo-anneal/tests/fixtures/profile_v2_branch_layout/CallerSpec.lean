-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchCodeSpec
import DispatchPortSpec
import BuilderPlanSpec
import PageCallsSpec

namespace PageLog
open Spec BranchBuild BuilderBudget

def Supplied (c : Config) : Op → Prop
  | .buildLeaf _ xs =>
    Dispatch.Leaf c xs ∧ Dispatch.LeafRequest c xs.length (payload xs)
  | .buildBranch _ ps ks sums =>
    Dispatch.BranchArgs.Single ⟨c.keyWidth, ps, ks, sums⟩ ∧
      Dispatch.BranchRequest c.keyWidth ks.length ks.flatten.length
  | _ => True

-- Strengthen each step at the point its request runs. The ordinary
-- sequence theorem can feed this law directly. AssemblyLink uses it
-- after discharging the separate call obligations.
def SupplyLaw : Prop :=
  ∀ evidence c d s rs, Prepared c d rs → Checked evidence c d s rs →
    Checked (fun c s p op => Supplied c op ∧ evidence c s p op) c d s rs

-- Grant the two requested buffers in order. The right checksum cursor
-- skips exactly the left children. The separator is promoted, so its
-- bytes contribute to neither request.
def Promote : Prop :=
  ∀ c ps (ks : List Bytes) sums, Supported c → Keys ks → childrenValid ps →
    Width c.keyWidth ks → ps.length = ks.length + 1 → ks.length ≤ 131071 →
    splitBranch c ks.length ks.flatten.length →
    let i := Nat.div ks.length 2
    let left := ks.take i
    let right := ks.drop (i + 1)
    let split := fun a b old new =>
      [Request.mk a (.buildBranch old (ps.take (i + 1)) left sums),
       Request.mk b (.buildBranch new (ps.drop (i + 1)) right
         (fun j => sums (i + 1 + j)))]
    Dispatch.BranchArgs.Split ⟨c.keyWidth, ps, ks, sums⟩ ∧
    ∀ d a b old new, Fresh d a →
      Fresh (advance d ⟨a, .buildBranch old (ps.take (i + 1)) left sums⟩) b →
      Buffer c a old (size c.keyWidth left) →
      Buffer c b new (size c.keyWidth right) →
      Narrow.BranchSuccess c left →
      Narrow.BranchSuccess c right →
      Prepared c d (split a b old new)

end PageLog
