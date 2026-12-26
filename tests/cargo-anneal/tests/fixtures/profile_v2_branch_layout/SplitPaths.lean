-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitTail

namespace SplitCall
open Spec PageLog TreeFlow Dispatch BuilderBudget
open TreeFlow.Rebuild (Grant)
open TreeFlow.Repair

variable {d e : Directory} {s db : Store} {g h : Grant} {k : Bytes}

private theorem rows : Rebuild.PackLaw :=
  Rebuild.packed PageLog.law leafPlan BuilderSplit.leaf

private theorem layers : Lift.PackLaw :=
  Lift.pack PageLog.law branchPlan BuilderSplit.branch

-- The original builder sees the rows after the hit or miss, before
-- the split. The controller then retires the source and places the
-- value guard using the count read back from the left page.
theorem insertLeaf {t : Cascade.Tip} (support : Supported t.a.c)
    (free : Disjoint d) (base : Present t.a.c s d) (op : t.Open d s)
    (why : t.rebuild) (split : Rebuild.divide t.a.c t.rows)
    (first : g.Fits t.a.c d t.left)
    (second : h.Fits t.a.c (PageLog.advance d (g.make t.left)) t.rightRows)
    (key : Grow.Key t.a.c k) :
    t.Proved d s (Rebuild.result t.x g.p (some (k, h.p, stale)))
      [g.make t.left, h.make t.rightRows, t.oldRetired] ∧
    Leaf t.a.c d s t.rows g h := by
  have src : LeafCall.Base t.a d s t.old :=
    ⟨support, free, base, op.whereAt, op.saved, op.input⟩
  have fit : Rebuild.Fit t.a.c t.rows := Rebuild.fit src op.pairs op.gap
  exact ⟨Cascade.leafLaw PageLog.law (LeafCall.law PageLog.law)
    (Rebuild.law PageLog.law rows) _ _ _ _ _ support free base op
    (.both why split g h first second k key), leaf support free base fit split first second⟩

-- Check the child pointer, checksums and separator inserted by this
-- exact recursive return, including the key forwarded up one level.
theorem insertBranch {b : Lift.Add} (base : Lift.Base b.l d s)
    (keys : Keys b.a.ks) (roots : Cascade.Rooted b.l.c d b.r)
    (yes : b.r.sibling = some (b.k, b.y)) (split : b.split)
    (first : Lift.storage b.l.c d g (Lift.leftKeys b.parts))
    (second : Lift.storage b.l.c (PageLog.advance d (Lift.left b.parts g))
      h (Lift.rightKeys b.parts)) :
    Cascade.Rejoined b.l b.r d s
      (Lift.forward b.r (g.p, stale) (some (Cascade.middle b, h.p, stale)))
      [Lift.left b.parts g, Lift.right b.parts h, Cascade.retire b.l] ∧
    Branch b.l.c d s b.parts g h := by
  have seen := base.2.2.1
  obtain ⟨key, other⟩ := roots.2 _ _ yes
  have step := Lift.insert PageLog.law layers
  have fit := (step b d s base keys (Cascade.valid seen roots.1)
    (Cascade.valid seen other) key).2.2.2.1
  exact ⟨Cascade.rebuild step base keys roots yes (.split split g h first second),
    branch base.1 base.2.1 seen fit split first second⟩

-- Deletion can split a merged leaf again. Preserve the sibling
-- orientation and the selected survivors used by the parent.
theorem repairLeaves {a : Leaves} {xs ys : List Entry}
    (src : a.Saved d s xs) (peer : a.Available e db ys)
    (small : ¬a.large) (firstRows : Pairs xs) (secondRows : Pairs ys)
    (order : ordered a.c (a.union xs ys))
    (split : Rebuild.divide a.c (RemovePath.together a xs ys))
    (first : g.Fits a.c e (RemovePath.left (RemovePath.together a xs ys)))
    (second : h.Fits a.c (PageLog.advance e
      (g.make (RemovePath.left (RemovePath.together a xs ys))))
      (RemovePath.right (RemovePath.together a xs ys))) :
    a.Combined e db xs ys ∧ Leaf a.c e db (RemovePath.together a xs ys) g h := by
  obtain ⟨_, _, _, _, _, _, _, _, combine⟩ :=
    Repair.near PageLog.law deleteLaw rows a d s xs e db ys src peer
  have joined := combine small firstRows secondRows order
  exact ⟨joined, leaf peer.live.1 peer.live.2.1 peer.live.2.2.1
    joined.2.1 split first second⟩

-- The merged branch uses either the promoted child or the saved
-- branch vector. The intervening parent separator belongs to its input.
theorem repairBranches {a : Pair} {b : Parts} (access : a.Access d s)
    (source : (∃ x : Child, x.1.valid ∧ b = Pair.root x) ∨ Parts.Fits a.p.c b)
    (split : RemovePath.split a.p.c (a.join b))
    (first : Lift.storage a.p.c d g (Lift.leftKeys (a.join b)))
    (second : Lift.storage a.p.c (PageLog.advance d (Lift.left (a.join b) g))
      h (Lift.rightKeys (a.join b))) :
    a.Ready d s b ∧ Branch a.p.c d s (a.join b) g h := by
  obtain ⟨_, _, promote, merge⟩ := Repair.inner PageLog.law layers a d s access
  have ready : a.Ready d s b := by
    cases source with
    | inl one =>
      obtain ⟨x, ok, rfl⟩ := one
      exact (promote x ok).1
    | inr many => exact (merge b many).1
  exact ⟨ready, branch access.1.1 access.1.2.1 access.1.2.2.1
    ready.2.2.1 split first second⟩

end SplitCall
