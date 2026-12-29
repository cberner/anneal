-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteCodeSpec

namespace Update
open Spec Dispatch TreeFlow TreeFlow.Grow PageLog

-- A result token alone cannot distinguish two old values. Record the
-- exact bytes read by the guard constructor on this particular path.
abbrev Evidence := Page → Bytes → Nat → Bytes → Prop

def Slot (c : Config) (page : Bytes) (xs : List Entry) (key : Bytes)
    (i : Nat) (found : Bool) (prior : Option Bytes) :=
  found = prior.isSome ∧
    ∀ v, prior = some v →
      xs[i]? = some (key, v) ∧ entryAt c page i = (key, v) ∧
      LeafEdit.valueAt c page (i + 1) = LeafEdit.valueAt c page i + v.length

-- Every selected child must be read from the same pre-edit tree.
-- A trace ending in a hit includes the old value event at the leaf.
inductive Path (fixed : Bool) (c : Config) (cmp : Compare) (d : Directory)
    (s : Store) (key : Bytes) (prior : Option Bytes) (saved : Evidence) :
    Page → List Page → Prop where
  | stop {p page xs i found}
      (node : d p = some (.leaf xs)) (read : s p = some page)
      (fields : Fields.LeafFields c page xs)
      (run : Point.Leaf fixed c cmp page xs key i found)
      (atSlot : Slot c page xs key i found prior)
      (backing : ∀ v, prior = some v → saved p page i v) :
      Path fixed c cmp d s key prior saved p [p]
  | step {p page ps ks used i eq child ids}
      (node : d p = some (.branch ps ks)) (read : s p = some page)
      (fields : Fields.BranchFields c page used ps ks)
      (atChild : ps[i]? = some child)
      (run : Point.Branch fixed c cmp p page ks key i eq child)
      (next : Path fixed c cmp d s key prior saved child ids) :
      Path fixed c cmp d s key prior saved p (p :: ids)

-- The old guard can own a copy, share an immutable snapshot or retain
-- the original page. A mutating access to the original page requires
-- the owned copy before the write.
def Retains (a : Source) (i : Nat) (v : Bytes) (es : List Event) :=
  let lo := LeafCall.lo a i
  let hi := LeafCall.hi a i
  (∃ pre post, es = pre ++
    [.call Site.savedValue [.bytes v] (guard 11),
     .call Site.getMutable [PlanDelete.allocator a.c, num a.p]
       (success (writable a.p))] ++ post) ∨
  (LeafCall.borrowed a i ∈ es) ∨
  (.call Site.sharedValue [.bytes a.page, .range lo hi] (guard 11) ∈ es)

def Replacement (c : Config) (k value : Bytes) : Evidence :=
  fun p page i v =>
    ∃ a right r es, a.c = c ∧ a.p = p ∧ a.page = page ∧
      a.k = k ∧ a.v = value ∧ LeafCall.Call a right es r ∧
      r.old = some (guard 11) ∧ r.inserted = guard 0 ∧ Retains a i v es

-- Single::Deletion names the exact constructor and byte span on both
-- paths. An in-place edit leaves the span readable until guard drop.
def Removal (c : Config) (q : Page) (own : Bool) : Evidence :=
  fun p page i _ =>
    let a : Single := ⟨c, p, page, i, q⟩
    a.Deletion true own false a.a.choice ∧
    (Cut.fast true own a.a.choice = true → a.Deferred)

-- A successful deletion plan is parameterized by the search responses.
-- Bind them to the search algorithm, including on a miss. This condition
-- mentions neither lookup, the value returned nor the resulting pages.
def Selected (cmp : Compare) (k : Bytes) (hit : Bool) : Driver.Search → Prop
  | .stop _ _ xs i _ _ => position cmp k (xs.map Prod.fst) = some (i, hit)
  | .frame _ _ _ ks i t _ =>
    (∃ eq, position cmp k ks = some (i, eq)) ∧ Selected cmp k hit t

def releaseAt (c : Config) : Driver.Search → Evidence
  | .stop _ _ _ _ q own => Removal c q own
  | .frame _ _ _ _ _ t _ => releaseAt c t

def visits : Driver.Search → List Page
  | .stop p .. => [p]
  | .frame p _ _ _ _ t _ => p :: visits t

def saved (prior : Option Bytes) :=
  match prior with
  | none => absent
  | some _ => present (guard 11)

end Update
