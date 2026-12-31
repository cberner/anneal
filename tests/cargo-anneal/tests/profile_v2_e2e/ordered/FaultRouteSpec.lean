-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditFaultSpec
import WalkProgressSpec
import ScanSpec

namespace TableProgress.Fault
open Spec Dispatch TreeFlow TreeFlow.Grow

-- Determine the first refusal from the permission function alone.
-- The past is newest first, as for Scan.fetch_page. Every test costs
-- one element of the root-to-leaf path, even when a page is refused.
def failure (w : Scan.World) (past : List Page) : List Page → Option Page
  | [] => none
  | p :: ps => if w.allow past p then failure w (p :: past) ps else some p

def pages (x : Scan.Focus) := x.path.map Scan.Frame.page ++ [x.tip.page]

-- For each admitted ancestor the native calls agree with the lookup
-- probe, the stored child page and the checksum passed down by insert.
-- The new rightmost flag depends on this level as well as the parent.
inductive Chain (b : Bool) (w : Scan.World) (k v : Bytes) (e : Data) :
    List Page → Page → Bytes → BitVec 128 → Bool → Scan.Focus → Page → Prop where
  | stop {past p page sum right x}
      (denied : w.allow past p = false) (stored : w.store p = some page) :
      Chain b w k v e past p page sum right x p
  | step {past p page sum right x q used ps ks i child data}
      (permit : w.allow past p = true) (stored : w.store p = some page)
      (read : Fields.BranchFields w.cfg page used ps ks)
      (probe : Scan.ChildSlot w p page ks child (.before k) i)
      (index : ps[i]? = some child) (bytes : Fields.ChildAt page ks.length i child)
      (called : Frame b ⟨⟨w.cfg, p, page, ps, ks⟩, sum, k, v, right, i, child, data⟩
        (w.allow (p :: past) child) e)
      (lower : Chain b w k v e (p :: past) child data
        (Branch.sum ⟨w.cfg, p, page, ps, ks⟩ i) (right && decide (i = ps.length - 1)) x q) :
      Chain b w k v e past p page sum right ⟨⟨p, i⟩ :: x.path, x.tip⟩ q

-- A granted route uses the resource contracts in Edits. On refusal
-- no writable reserve, result of a recursive call or allocator output
-- is required. Remove needs neither a value nor a successful size check.
def Attempts (f : Bool) (w : Scan.World) (h : Nat) (t : View) (k : Bytes) :=
  ∃ x l r, t.rows = l ++ r ∧ Scan.Cut w.cmp (.before k) l r ∧
    Scan.AtGap w.cfg w.store h t x l r ∧ Scan.Down w (.before k) t.root x ∧
    (pages x).length = h + 1 ∧
    ∀ q, failure w [] (pages x) = some q → ∀ (sum : BitVec 128) e,
      let root := present (header t.root sum.toNat t.rows.length)
      FailedRemove f w.cfg root k e ∧ ∀ v, ∃ page,
        Chain (!f) w k v e [] t.root page sum true x q ∧
        (if w.allow [] t.root then
           Denied (!f) ⟨w.cfg, t.root, page, sum, t.rows.length, k, v⟩ e
         else Refused (!f) w.cfg t.root t.rows.length sum.toNat k v e) ∧
        (Point.typed f v → Fits k v → FailedInsert f w.cfg root k v e)

def Law := Direct.Linked ∧ ∀ f c cmp, Point.Types f c → KeyOrder c cmp →
  (∀ k v e, Point.typed f k → Point.typed f v → Fits k v →
    NoLeaf (!f) c k v e ∧ FailedInsert f c absent k v e) ∧
  ∀ s allow h t, WellFormedTree c s h t → t.rows.length < 2 ^ 64 →
    ∀ k, Scan.Legal c (.included k) →
      Attempts f ⟨c, s, cmp, Scan.probes f c cmp, allow⟩ h t k

end TableProgress.Fault
