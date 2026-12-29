-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateRouting
import TreeCount
import LookupHeight

namespace Update
open Spec TreeFlow TreeFlow.RemovePath TreeEdit PageLog

variable {c : Config} {cmp : Compare} {d : Directory} {s : Store}
  {k : Bytes} {h i : Nat} {v : View} {t : Driver.Search} {hit : Bool}
  {pick : Spec.Separator} {j : Job} {hs r rs ids}

theorem small (start : Starts c d s h v) : h < 2 ^ 64 :=
  Nat.lt_trans (Point.height start.2.1 (Nat.lt_trans start.short (by decide)))
    (by decide)

private theorem atHit {xs : List Entry}
    (loc : Located c (xs.map Prod.fst) k i true) :
    ∃ v, xs[i]? = some (k, v) := by
  have atKey := loc.2.1.mp rfl
  rw [List.getElem?_map] at atKey
  cases found : xs[i]? with
  | none => rw [found] at atKey; cases atKey
  | some e =>
    cases e with
    | mk q v =>
      rw [found] at atKey
      change some q = some k at atKey
      cases atKey
      exact ⟨_, rfl⟩

-- Discharge the single-key premise of the structural erase theorem
-- from the actual position response. No caller-supplied old value.
theorem selected (order : KeyOrder c cmp) (present : Present c s d)
    (one : j.single = true) (erase : Erase pick j d s t hs r rs ids)
    (look : Selected cmp k true t) :
    ∃ i value, j.a.ids = [i] ∧ j.xs[i]? = some (k, value) := by
  induction erase with
  | start op =>
    obtain ⟨i, which⟩ := op.one one
    change position cmp k (j.xs.map Prod.fst) = some (j.a.ids.headD 0, true) at look
    rw [which] at look
    have leaf : Spec.leaf c s j.a.p j.xs := present _ _ op.whereAt
    obtain ⟨_, _, found, loc⟩ := MapProof.position_ok order k
      (MapProof.sorted_keys leaf.2.2.1)
    cases look.symm.trans found
    obtain ⟨value, atRow⟩ := atHit loc
    exact ⟨i, value, which, atRow⟩
  | step _ _ _ _ _ ih => exact ih look.2

theorem releasedAt (erase : Erase pick j d s t hs r rs ids) :
    releaseAt c t = Removal c j.a.q j.own := by
  induction erase with
  | start => rfl
  | step _ _ _ _ _ ih => exact ih

-- Verify the same path for a miss and a hit. The final leaf's search
-- determines which case holds. The deletion and drop traces are only
-- needed on the latter path.
theorem deletePath (fixed : Bool) (order : KeyOrder c cmp)
    (present : Present c s d) (image : Image c d h v) (root : t.p = v.root)
    (seen : t.Open d s hit) (calls : t.Calls c k true hit)
    (look : Selected cmp k hit t) :
    (lookup k v.rows).isSome = hit ∧ Path fixed c cmp d s k (lookup k v.rows)
      (releaseAt c t) t.p (visits t) := by
  induction t generalizing h v with
  | stop p page xs i q own =>
    obtain ⟨loc, read, _⟩ := seen
    have rows := (image.ofLeaf ((congrArg d root.symm).trans loc)).2
    rw [rows]
    obtain ⟨ok, sorted⟩ := fields present loc read
    obtain ⟨_, _, run, old⟩ := (Point.routing fixed order).1 page xs ok sorted k
    cases look.symm.trans run.2.1
    cases hit with
    | false =>
      rw [old]
      exact ⟨rfl, .stop loc read ok run ⟨rfl, fun _ bad => by cases bad⟩
        (fun _ bad => by cases bad)⟩
    | true =>
      obtain ⟨value, row⟩ := atHit run.1
      rw [old, row]
      refine ⟨rfl, .stop loc read ok run (bytes ok row) ?_⟩
      intro _ _
      have exec := calls.2.2.2 rfl
      exact ⟨exec.2.2.1 true own false, fun _ => exec.2.1⟩
  | frame p page ps ks i child after ih =>
    obtain ⟨loc, read, atChild, lower, _⟩ := seen
    obtain ⟨⟨_, found⟩, below⟩ := look
    obtain ⟨_, _, _, _, sub, atRoot, ok, run, same⟩ :=
      descend fixed order present image (k := k) root loc read atChild
        (fun _ _ _ actual => congrArg Prod.fst (Option.some.inj (found.symm.trans actual)))
    obtain ⟨matchHit, path⟩ := ih sub atRoot lower calls.2.2.2.2 below
    rw [same]
    exact ⟨matchHit, .step loc read ok atChild run path⟩

end Update
