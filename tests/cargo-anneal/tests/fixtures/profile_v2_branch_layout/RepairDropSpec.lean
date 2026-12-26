-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RepairSpec

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

-- Skip the child and the key on its right. At the last child
-- shorten the key range by one instead of indexing past the end.
def exceptAt {α β : Type} (f : Nat → α → β) (j i : Nat) : List α → List β
  | [] => []
  | x :: xs =>
    let tail := exceptAt f j (i + 1) xs
    if i = j then tail else f i x :: tail

namespace Parent

def endKey (p : Parent) := if p.i = p.n - 1 then p.n - 2 else p.n - 1
def kept (p : Parent) := p.a.ks.take p.endKey
def skip (p : Parent) (i : Nat) (q : Page) : Child := (q, p.a.sum i)

def without (p : Parent) : Parts :=
  ⟨exceptAt p.skip p.i 0 p.a.ps, exceptAt (fun _ k => k) p.i 0 p.kept⟩

def childCalls (p : Parent) (i : Nat) (q : Page) :=
  [p.a.child i q, p.a.checksum i, pushChild (p.skip i q)]
def keyCalls (p : Parent) (i : Nat) (k : Bytes) :=
  [Lift.readKey p.a i k, pushKey Site.pushSlice k]

noncomputable def children (p : Parent) (i : Nat) (ps : List Page) :=
  (exceptAt p.childCalls p.i i ps).flatten
noncomputable def keys (p : Parent) (i : Nat) (ks : List Bytes) :=
  (exceptAt p.keyCalls p.i i ks).flatten

noncomputable def dropCalls (p : Parent) (out : Data) :=
  p.openParent ++ (p.a.count :: (p.children 0 p.a.ps ++
    p.a.count :: p.a.count :: (p.keys 0 p.kept ++ (p.finalize out ++ [p.close]))))

def drop (p : Parent) (out : Data) :=
  Trace body_0 (p.source gone) (p.dropCalls out) (success out)

end Parent

def Deleted : Prop :=
  ∀ (p : Parent) d s, p.Live d s →
    p.Valid ∧ p.without.nodes.length = p.n - 1 ∧ Finalized p.c p.without ∧
    (∀ out, p.drop out) ∧
    Verified p.c d s [⟨p.parent, .retire⟩]

end TreeFlow.Repair
