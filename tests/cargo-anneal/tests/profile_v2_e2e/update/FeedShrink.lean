-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FeedRepair

namespace Update.Feed
open Spec TreeFlow PageLog TreeEdit TreeFlow.Repair TreeFlow.RemovePath
open Direct.Primitive

variable {c : Config} {cmp : Compare} {d : Directory} {s : Store}
    {pick : Separator} {f : Supply} {v : View} {h : Nat} {k : Bytes}

-- The miss path needs neither a reservation nor a writable lease.
theorem misses (order : KeyOrder c cmp) (data : Present c s d)
    (image : Image c d h v) (absent : lookup k v.rows = none) :
    Success (Direct.Primitive.miss (f.input c cmp) d s c h v.root k) := by
  induction h generalizing v with
  | zero =>
    obtain ⟨page, i, hit, read, loc, seek, pos, old⟩ := leafSlot order data image f k
    cases hit with
    | true =>
      obtain ⟨val, same⟩ := indexHit pos
      rw [ite_eq_left rfl, same, absent] at old
      cases old
    | false =>
      have bound := pos.1
      rw [List.length_map] at bound
      unfold Success
      rw [Direct.Primitive.miss, read, fetch, loc, fetch, seek, fetch]
      exact ⟨⟨rfl, bound⟩, trivial⟩
  | succ h ih =>
    obtain ⟨page, ps, ks, i, hit, child, read, loc, seek, _, slot,
      sub, _, old⟩ := branchSlot order data image f k
    unfold Success
    rw [Direct.Primitive.miss, read, fetch, loc, fetch, seek, fetch]
    dsimp only
    rw [slot, fetch]
    exact ih sub (old.symm.trans absent)

private theorem pluck (order : KeyOrder c cmp) (base : Inputs c d s)
    (image : Image c d h v) (limits : Reach.Limits d v)
    (present : lookup k v.rows ≠ none)
    (p q : Job × Direct.Cuts.Path × Nat → Prop)
    (keep : ∀ z, Reached d v z → p z → q z)
    (run : shrink (f.input c cmp) pick d s c k h v.root p) :
    pull (f.input c cmp) pick d s c k true h v.root q := by
  have data := base.2.2
  induction h generalizing v p q with
  | zero =>
    obtain ⟨page, i, hit, read, loc, seek, pos, old⟩ := leafSlot order data image f k
    cases hit with
    | false => exact False.elim (present old)
    | true =>
      obtain ⟨val, same⟩ := indexHit pos
      rw [shrink, read, requested, loc, requested, seek, requested] at run
      rw [pull, read, fetch, loc, fetch, seek, fetch]
      dsimp only
      rw [same, fetch]
      refine ⟨⟨rfl, rfl⟩, run.1, keep _ ⟨?_, ?_⟩ run.2⟩
      · intro y mem
        change y ∈ [v.root] at mem
        rw [List.mem_singleton.mp mem]
        exact List.Mem.head _
      · intro j eq
        change Job.reply _ = _ at eq
        unfold Job.reply at eq
        split at eq <;> cases eq
        exact leaf loc
  | succ h ih =>
    obtain ⟨page, ps, ks, i, hit, child, read, loc, seek, _, slot,
      sub, inside, old⟩ := branchSlot order data image f k
    rw [shrink, read, requested, loc, requested, seek, requested] at run
    rw [pull, read, fetch, loc, fetch, seek, fetch]
    dsimp only at run ⊢
    rw [slot, requested] at run
    rw [slot, fetch]
    let w : Parent := ⟨⟨c, v.root, page, ps, ks⟩, i⟩
    have location := branch loc
    have keys := (limits _ (List.Mem.head _)).2 _ _ location
    have sibling : Neighbor c d h v child w :=
      neighbor (w := w) order base image sub rfl location slot
    unfold nextWith at run ⊢
    refine ih sub (below limits inside) (fun miss => present (old.trans miss)) _ _ ?_ run
    intro z used more
    have off : v.root ∉ (z.2.1.up z.1).ids :=
      fun m => image.noBack sub data (used.1 _ m)
    have apart : Other w d (z.2.1.up z.1).ids := by
      intro a b ne atB
      obtain ⟨held, diff, away⟩ := sibling.other a b ne atB
      exact ⟨held, diff, fun mem => away (used.1 _ mem)⟩
    refine ⟨⟨keys, off, apart⟩, ?_⟩
    have actual := repairedRows (w := w) sibling sub used.2 limits inside more
    apply useReply (Direct.Primitive.repaired _ _ _ _ _ _ _ _ _) actual
    intro e
    apply keep
    exact lifted (w := w) rfl sibling.present used inside e.1 e.2

theorem shrinks (order : KeyOrder c cmp) (base : Starts c d s h v)
    (limits : Reach.Limits d v) (present : lookup k v.rows ≠ none)
    (ok : reserveDelete f pick d s c cmp h v.root k) :
    Success (Direct.Primitive.delete (f.input c cmp) pick d s c h v.root k true) :=
  pluck order base.1 base.image limits present _ _ (fun _ _ done => done) ok

end Update.Feed
