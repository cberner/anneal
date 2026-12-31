-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiPopSpec
import UpdateResult
import UpdateRunDelete

namespace TableApi.Pop
open Spec Dispatch Point

open TreeFlow.RemovePath TreeFlow.Rebuild

variable {σ : Type} {a : Direct.Backend σ} {f : Bool} {c : Config} {cmp : Compare}
  {start : σ} {d : PageLog.Directory} {h : Nat} {t : View} {e : Entry}
  {last : Bool} {x : Scan.Focus} {kept : List Entry} {j : Job} {g : Grant}
  {w : Direct.Cuts.Path} {pick : Separator} {sum : BitVec 128}

theorem endpoint (order : KeyOrder c cmp) (orderedRows : ordered c t.rows)
    (split : End last t.rows e kept) :
    (lookup e.1 t.rows = some e.2) ∧ edit cmp e.1 none t.rows = kept ∧
      t.rows.length = kept.length + 1 := by
  obtain ⟨k, v⟩ := e
  cases last with
  | false =>
    change t.rows = (k, v) :: kept at split
    rw [split] at orderedRows ⊢
    have change := Update.atKey (l := []) (r := kept) (k := k) (v := v) order orderedRows none
    exact ⟨change.1, change.2, rfl⟩
  | true =>
    change t.rows = kept ++ [(k, v)] at split
    rw [split] at orderedRows ⊢
    have change := Update.atKey order orderedRows none
    exact ⟨change.1, change.2.trans (List.append_nil kept), List.length_append⟩

private theorem published {db root} (order : KeyOrder c cmp)
    (base : TreeEdit.Starts c d (a.read start) h t) (split : End last t.rows e kept)
    (output : Update.Output f c cmp (a.read start) h (some t) e.1 none
      (lookup e.1 t.rows) db root (t.rows.length - 1)) :
    Published f c cmp (a.read start) h t e kept db root := by
  obtain ⟨prior, splice, count⟩ := endpoint order (Update.orderedBefore order base) split
  rw [prior, count, Nat.add_sub_cancel] at output
  refine ⟨output, count, ?_⟩
  obtain ⟨level, view, same, _, _, _, change⟩ := output
  have rest := change.exactRows
  rw [Update.singleton, splice] at rest
  have gone := change.current
  have others := change.others
  rw [rest] at gone others
  rw [Update.singleton] at others
  refine ⟨level, view, same, change.valid, rest, gone, others, ?_⟩
  intro empty
  cases view with
  | none => rfl
  | some v =>
    rw [Update.singleton, empty] at rest
    exact False.elim ((Tree.tree_laws _ _ _ _ change.valid).1 rest)

-- The root installed by the helper and the state observed by the
-- destructor are not independently quantified. In particular the
-- pending in-place erase must finish on the page that supplied v.
theorem released {b : Direct.Instance} (order : KeyOrder c cmp)
    (base : TreeEdit.Starts c d (a.read start) h t)
    (loc : Located f c cmp (a.read start) last h t x e kept)
    (grants : Grants c pick d (a.read start) t last x j w g)
    (row : j.xs[Index last x.tip.pos]? = some e)
    (result : Update.Finished a f c b (Update.Output f c cmp) start d h t e.1 sum j
      (w.up j) (Direct.Cuts.install g (w.up j).r).1 (Direct.Cuts.install g (w.up j).r).2) :
    let i := Index last x.tip.pos
    let value := Update.Guard.payload c j.a.p j.a.page i e.2 (Update.Guard.source j)
    Released a f c cmp start h t e kept j (w.up j) g i value := by
  refine ⟨result.1, ?_⟩
  intro z before
  obtain ⟨held, release, after⟩ := result.2 z before
  obtain ⟨i, v, slot, atI, _, _, _, _, _, _, reads, available, drops⟩ := held
  cases grants.index.symm.trans slot
  have same : e.2 = v := congrArg Prod.snd (Option.some.inj (row.symm.trans atI))
  subst v
  refine ⟨reads, available, drops, release, ?_⟩
  intro y done
  obtain ⟨run, _, unchanged, pending, out⟩ := after y done
  exact ⟨run, unchanged, pending, published order base loc.split out⟩

end TableApi.Pop
