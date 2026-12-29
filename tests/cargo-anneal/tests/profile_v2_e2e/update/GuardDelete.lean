-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardRemove
import GuardPublish
import OldGuard
import UpdateDeletePath
import UpdateResult
import EntryHit

namespace Update.Guard
open Spec Dispatch TreeFlow TreeFlow.RemovePath TreeEdit PageLog

variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Spec.Separator}
  {d : Directory} {s : Store} {b : Direct.Instance} {h : Nat} {v : View}
  {t : Driver.Search} {k : Bytes} {j : Job} {hs r rs ids}

theorem opened (erase : Erase pick j d s t hs r rs ids) : j.Open d s := by
  induction erase with
  | start op => exact op
  | step _ _ _ _ _ ih => exact ih

private theorem atLeaf {i k v} (g : Data) (b : Bool)
    (ok : Present c s d) (op : j.Open d s)
    (atI : j.xs[i]? = some (k, v)) :
    Direct.CutPath.HitWith g b ⟨c, j.a.p, j.a.page, i, j.a.q⟩ true j.own := by
  have valid : leaf c s j.a.p j.xs := ok _ _ op.whereAt
  have length := (LeafEdit.positions valid op.saved).1
  have index : i < LeafEdit.count j.a.page := by
    rw [length]
    exact (List.getElem?_eq_some_iff.mp atI).1
  obtain ⟨_, _, span, _⟩ := LeafEdit.cuts_le valid op.saved (Nat.le_succ i) index
  exact Direct.CutPath.hitWith g b _ _ _ index span

theorem deleted (types : fixed = true → Point.Types fixed c)
    (ord : KeyOrder c cmp) (base : Starts c d s h v)
    (key : Point.typed fixed k) (cfg : j.a.c = c) (top : t.p = v.root)
    (one : j.single = true) (allow : j.allow = true)
    (look : Selected cmp k true t)
    (erase : Erase pick j d s t hs r rs ids)
    {root ts} (install : Install c (final d rs) r root ts)
    (seen : t.Open d s true)
    (calls : Direct.Path.Searched c k true true t r.arg)
    (sum : Nat) {ys} (changed : TreeEdit.Removed j v.rows ys)
    (count : ys.length + 1 = v.rows.length)
    (code : b.code = Direct.Calls.deleteCode) (proof : TreeCheck.Preserve c pick) :
    Deleted fixed b c t k sum v.rows.length r.arg
      (endRoot (v.rows.length - 1) root) j (lookup k v.rows) := by
  obtain ⟨i, value, index, atI⟩ := selected ord base.1.2.2 one erase look
  have op := opened erase
  have known := (fields base.1.2.2 op.whereAt op.saved).1
  have sourceRead := returnedAt types j.a.p known atI
  have content : lookup k v.rows = some value := by
    apply ((MapProof.find ord (t := v) (orderedBefore ord base) k).1 value).mpr
    obtain ⟨l, tail, old, _⟩ := changed
    rw [old]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? atI))
  have changedRoot :=
    (proof.2.2.2 j d s h v t hs r rs ids sum root ts base cfg top (small base)
      erase install).2.2.2.1
  have countOne : j.n = 1 := by rw [Job.n, index]; rfl
  rw [countOne] at changedRoot
  have positive : ¬v.rows.length < 1 :=
    Nat.not_lt_of_ge (count ▸ Nat.le_add_left 1 ys.length)
  let g := payload c j.a.p j.a.page i value (source j)
  have wrote : Forwarded b c t k sum v.rows.length r.arg
      (endRoot (v.rows.length - 1) root) g :=
    forwarded code t _ _ _ _ positive changedRoot
  refine ⟨i, value, index, atI, content, sourceRead,
    atLeaf g (!fixed) base.1.2.2 op atI, ?_,
    bubble _ t seen calls.1, calls.2.2, wrote, Public.remove key wrote,
    reads sourceRead _, drops index fixed c value, ?_⟩
  · rw [Job.delayed, one, allow, Bool.true_and]
  · intro held live
    apply bytesOf sourceRead
    intro pending
    apply live
    unfold source at pending
    split at pending
    · assumption
    · split at pending <;> cases pending

end Update.Guard
