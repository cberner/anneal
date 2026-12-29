-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardCarry
import GuardExit
import Public
import OldGuard
import UpdateInsertPath
import EntryCommit

namespace Update.Guard
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade TreeEdit PageLog

variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Spec.Separator}
  {d : Directory} {s : Store} {a : Source} {r : Result} {right : Bool}
  {rs : List Request} {ids : List Page} {h : Nat} {t : View} {v : Bytes}
  {b : Direct.Instance} {x : Child}

theorem passive (own : Bool) (rs : List Request) : which own rs ≠ .pending := by
  unfold which
  split
  · intro h; cases h
  · intro h; cases h
  · cases own <;> intro h <;> cases h

-- An insertion may already have retired its original backing page.
-- The returned bytes must then survive every subsequent store update.
theorem durable {g} (taken : Carries fixed d s v g a right r rs ids) :
    ∀ db, value db g = some v := by
  induction taken with
  | tip t op choice called hit previous marker concrete read =>
    subst g
    exact fun db => bytesOf read _ db (fun bad => False.elim (passive _ _ bad))
  | step _ _ _ _ _ _ _ _ ih => exact ih

theorem atLeaf (types : fixed = true → Point.Types fixed c)
    (ord : KeyOrder c cmp) (pages : PageLog.Law)
    (base : RemovePath.Inputs c d s) (image : Image c d h t)
    (tip : Tip) (config : tip.a.c = c) (root : tip.a.p = t.root)
    (op : tip.Open d s) (choice : tip.Choice d r rs) (keys : TipKeys pick tip r rs)
    (hit : r.old = some (guard 11)) (old : lookup tip.a.k t.rows = some v) :
    let g := payload tip.a.c tip.a.p tip.a.page tip.x.i v (which tip.own rs)
    Carries fixed d s v g tip.a tip.right r rs [tip.a.p] ∧
      Reads fixed g v ∧ Quiet fixed g := by
  subst c
  have loc := (congrArg d root.symm).trans op.whereAt
  have rows := (image.ofLeaf loc).2
  have yes : tip.found = true := by
    have same := (tipReturns choice).2.symm.trans hit
    unfold LeafCall.Slot.prev Tip.x at same
    cases mark : tip.found with
    | true => rfl
    | false =>
      rw [mark] at same
      cases same
  have actual : tip.old[tip.l.length]? = some (tip.a.k, tip.kv.2) := by
    rw [Tip.hit yes, ← keys.1 yes]
    exact TreeFlow.atIndex
  obtain ⟨fields, sorted⟩ := fields base.2.2 op.whereAt op.saved
  have prev := ((MapProof.find ord (t := t) (rows.symm ▸ sorted) tip.a.k).1
    tip.kv.2).mpr (by rw [rows]; exact List.mem_of_getElem? actual)
  cases Option.some.inj (prev.symm.trans old)
  have src := returnedAt types tip.a.p fields actual
  have start : tip.Start d s :=
    ⟨base.1, base.2.1, base.2.2, op.whereAt, op.saved, op.input⟩
  have atLeaf := (Direct.AtLeaf.editsWith
    (payload tip.a.c tip.a.p tip.a.page tip.x.i tip.kv.2 (which tip.own rs)) (!fixed)
    (LeafCall.law pages) start op choice).2
  exact ⟨.tip tip op choice atLeaf yes rfl hit rfl src,
    reads src _, quiet _ _ _ _ _ _ _ (passive _ _)⟩

-- Locate the old value using the very same grants as the insert. At
-- each return the payload occupies the recursive result's old slot.
theorem located (types : fixed = true → Point.Types fixed c)
    (ord : KeyOrder c cmp) (pages : PageLog.Law)
    (base : RemovePath.Inputs c d s) (image : Image c d h t)
    (config : a.c = c) (root : a.p = t.root)
    (put : Put pick d s a right r rs ids) (hit : r.old = some (guard 11))
    (old : lookup a.k t.rows = some v) :
    ∃ g, Carries fixed d s v g a right r rs ids ∧ Reads fixed g v ∧
      Quiet fixed g := by
  induction put generalizing h t with
  | tip tip op choice keys =>
    exact ⟨_, atLeaf types ord pages base image tip config root op choice keys hit old⟩
  | step l op slot _ outside act ih =>
    obtain ⟨_, loc⟩ := slot
    change l.c = c at config
    rw [config] at loc
    obtain ⟨_, w, _, _, lower, atRoot, _, _, same⟩ :=
      descend fixed ord base.2.2 image (k := l.key) root op.whereAt
        op.saved op.child (fun _ _ h _ => unique ord loc h)
    have prev := (sent act).1.symm.trans hit
    obtain ⟨g, carried, read, nop⟩ :=
      ih lower config atRoot prev (same.symm.trans old)
    exact ⟨g, carry pages (config.symm ▸ base) op carried outside act, read, nop⟩

theorem publicInsert {n}
    (key : Point.typed fixed a.k) (val : Point.typed fixed a.v)
    (wrote : Direct.promote b { a with n := n } r x) (new : r.inserted = guard 0) :
    Public.Insert fixed a.c b (present (header a.p a.sum.toNat n))
      (present (header x.1 x.2.toNat (r.length n))) a.k a.v r.saved := by
  unfold Direct.promote at wrote
  dsimp only at wrote
  rw [new] at wrote
  split at wrote <;> exact Public.insert key val wrote

theorem deliver (types : fixed = true → Point.Types fixed c)
    (ord : KeyOrder c cmp) (pages : PageLog.Law)
    (base : Starts c d s h t) (config : a.c = c) (root : a.p = t.root)
    (put : Put pick d s a true r rs ids)
    {ts} (grant : Cascade.Root c r (final d rs) x ts)
    (code : b.code = Direct.Calls.insertCode)
    (key : Point.typed fixed a.k) (value : Point.typed fixed a.v)
    (prev : Prior r (lookup a.k t.rows))
    (wrote : Direct.promote b { a with n := t.rows.length } r x) :
    Inserted fixed b d s a r rs ids x t.rows.length (lookup a.k t.rows) := by
  cases old : lookup a.k t.rows with
  | none =>
    rw [old] at prev
    have gone : r.old = none := prev.2
    have clear := publicInsert key value wrote prev.1
    rw [Result.saved, gone] at clear
    exact ⟨gone, clear⟩
  | some v =>
    rw [old] at prev
    have past : r.old = some (guard 11) := prev.2
    obtain ⟨g, got, read, nop⟩ :=
      located types ord pages base.1 base.image config root put past old
    have ready : Cascade.Root c (fill r g) (final d rs) x ts := by
      cases grant with
      | keep no => exact .keep no
      | grow k y yes grant fits =>
        exact Cascade.Root.grow (r := fill r g) k y yes grant fits
    have new := Direct.promoted code { a with n := t.rows.length } ready
      (fun bad => by cases bad)
    have call := publicInsert key value new prev.1
    have length : r.length t.rows.length = t.rows.length := by
      rw [Result.length, past]
      rfl
    refine ⟨g, got, new, ?_, read, nop, durable got⟩
    rw [length]
    exact call

end Update.Guard
