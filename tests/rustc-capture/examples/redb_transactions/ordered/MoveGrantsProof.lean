-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MoveGrantsClient
import TreeStorageProof
import MemoryOpsProof

namespace MVCC.MoveGrants
open PublicMap TreeStorage TableBytes

variable {f : File} {s : Store} {r : Root} {level : Nat} {t : Spec.View}

def Active (s : Store) (p : Spec.Page) := p.valid ∧ Live s (number p)

theorem separate {size : Nat} (physical : Pages.Physical size s) {p q : Spec.Page}
    (first : Active s p) (second : Active s q) (ne : p ≠ q) : Spec.separate p q := by
  apply (disjoint first.1 second.1).mp
  apply physical.2.2 _ _ first.2 second.2
  intro eq
  exact ne ((address first.1).symm.trans ((congrArg atPage eq).trans (address second.1)))

theorem keys (physical : Pages.Physical f.size s) {pred : Spec.Page → Prop}
    (active : ∀ p, p ∈ t.pages → Active s p) (live : ∀ p, pred p → Active s p) :
    Reloc.SeparateKeys pred t.pages := by
  intro p key
  refine ⟨(live p key).1, ?_⟩
  intro a mem
  cases Nat.decEq (number p) (number a) with
  | isTrue eq =>
    have valid := (mem.elim (active a) (live a)).1
    exact .inl ((address (live _ key).1).symm.trans
      ((congrArg atPage eq).trans (address valid)))
  | isFalse ne =>
    exact .inr (separate physical (live p key) (mem.elim (active a) (live a))
      (fun eq => ne (congrArg number eq)))

theorem recognized (p : Spec.Page) : known p = true ↔ p.valid := by
  unfold known Spec.Page.valid
  exact decide_eq_true_iff

theorem law : Law := by
  intro f now id h x requests r level tree ok link held reserved
  let s := h.disk.arena.store
  have physical : Pages.Physical f.size s := ok.inventory.1.1
  obtain ⟨_, matchesSet⟩ := link.shards
  have active : ∀ p, p ∈ tree.pages → Active s p := by
    intro p mem
    obtain ⟨_, ⟨bs, read⟩, atP⟩ := reached held p mem
    refine ⟨?_, bs, read⟩
    have valid : (atPage (number p)).valid := (physical.2.1 _ _ read).2.1
    rw [atP] at valid
    exact valid
  have member : ∀ p, p.valid → ((plan x requests).uncommitted p = true ↔
      number p ∈ h.ledger.members) := by
    intro p valid
    change (known p && Shards.contains x.privateSet (number p)) = true ↔ _
    rw [(recognized p).mpr valid, Bool.true_and]
    exact matchesSet.exactHit _
  have priv : ∀ p, (plan x requests).setKey p → Active s p := by
    intro p hit
    have valid : p.valid := (recognized p).mp ((Bool.and_eq_true _ _).mp hit).1
    exact ⟨valid, (ok.privatePages _ ((member p valid).mp hit)).1⟩
  refine ⟨⟨keys (f := f) physical active ?_, keys (f := f) physical active priv,
    ?_, ?_⟩, member⟩
  · intro p key
    obtain ⟨q, found⟩ := Option.isSome_iff_exists.mp key
    exact reserved.source _ q found
  · intro p has q request
    obtain ⟨valid, order, existsInSet, fresh⟩ := reserved.target _ has _ request
    have inSet := (member q valid).mpr ((matchesSet.exactHit _).mp existsInSet)
    have target := priv q inSet
    refine ⟨valid, order, inSet, ?_, fun a old =>
      separate physical target (active a old) (fun eq => fresh (eq ▸ old))⟩
    obtain ⟨raw, bytes⟩ := target.2
    refine ⟨encode raw, congrArg (Option.map encode) bytes, ?_⟩
    rw [encode, List.length_map, ← (physical.2.1 _ _ bytes).2.2]
    change f.size * 2 ^ (atPage (number q)).order = f.size * 2 ^ q.order
    rw [address valid]
  · intro p has a old apart q b first second
    have live : ∀ u, u ∈ tree.pages → ∀ v, requests u = some v → Active s v := by
      intro u m v eq
      let grant := reserved.target u m v eq
      exact priv v ((member v grant.1).mpr ((matchesSet.exactHit _).mp grant.2.2.1))
    apply separate physical (live p has q first) (live a old b second)
    intro eq
    subst b
    have same := reserved.distinct _ _ has old q first second
    exact ((disjoint (active p has).1 (active a old).1).mpr apart).ne (congrArg number same)

end MVCC.MoveGrants
