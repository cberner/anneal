-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateRunSpec
import GuardInsert
import EntryReads
import EntryObserved
import EntryWritten
import InsertPath
import FrameStack

namespace Update.Guard
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade TreeEdit PageLog

variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Spec.Separator}
  {d : Directory} {s : Store} {h : Nat} {t : View} {v : Bytes}
  {b : Direct.Instance} {x : Child} {w : Direct.Reads.Path}

-- Recurse on the service answers, not on a separately supplied Put.
-- Thus the base case fixes the returned guard even if a different
-- descent could have the same request log.
theorem ofRead (types : fixed = true → Point.Types fixed c)
    (ord : KeyOrder c cmp) (pages : PageLog.Law)
    (base : RemovePath.Inputs c d s) (image : Image c d h t)
    (config : w.up.a.c = c) (root : w.up.a.p = t.root)
    (answers : w.Allowed pick d s) (hit : w.up.r.old = some (guard 11))
    (old : lookup w.up.a.k t.rows = some v) :
    let g := returned w v
    Carries fixed d s v g w.up.a w.up.right w.up.r w.up.rs w.up.ids ∧
      Reads fixed g v ∧ Quiet fixed g := by
  induction w generalizing h t with
  | leaf tip e =>
    obtain ⟨op, found, reply⟩ := answers
    obtain ⟨choice, keys⟩ := Direct.Reads.Leaf.checked found reply
    exact atLeaf types ord pages base image tip config root op choice keys hit old
  | branch l e lower ih =>
    obtain ⟨op, ⟨_, loc⟩, descent, src, right, apart, reply⟩ := answers
    obtain ⟨act, sameOld, _⟩ := Direct.Reads.BranchRead.checked reply
    change l.c = c at config
    rw [config] at loc
    obtain ⟨_, child, _, _, inside, atRoot, _, _, same⟩ :=
      descend fixed ord base.2.2 image (k := l.key) root op.whereAt
        op.saved op.child (fun _ _ h _ => unique ord loc h)
    have cfg : lower.up.a.c = c := by rw [src]; exact config
    have page : lower.up.a.p = child.root := by rw [src]; exact atRoot
    have prev : lookup lower.up.a.k child.rows = some v := by
      rw [src]
      exact same.symm.trans old
    obtain ⟨taken, read, nop⟩ :=
      ih inside cfg page descent (sameOld.symm.trans hit) prev
    rw [src, right] at taken
    exact ⟨carry pages (config.symm ▸ base) op taken apart act, read, nop⟩

theorem receive (types : fixed = true → Point.Types fixed c)
    (ord : KeyOrder c cmp) (pages : PageLog.Law)
    (base : Starts c d s h t) (config : w.up.a.c = c) (root : w.up.a.p = t.root)
    (right : w.up.right = true) (answers : w.Allowed pick d s)
    {ts} (grant : Cascade.Root c w.up.r (final d w.up.rs) x ts)
    (code : b.code = Direct.Calls.insertCode)
    (key : Point.typed fixed w.up.a.k) (val : Point.typed fixed w.up.a.v)
    (prev : Prior w.up.r (lookup w.up.a.k t.rows))
    (wrote : Direct.promote b { w.up.a with n := t.rows.length } w.up.r x)
    (raised : Direct.Raised (!fixed) b { w.up.a with n := t.rows.length } w.up.r x) :
    Received fixed b d s w x t.rows.length (lookup w.up.a.k t.rows) := by
  have input : RemovePath.Inputs w.up.a.c d s := config.symm ▸ base.1
  cases old : lookup w.up.a.k t.rows with
  | none =>
    rw [old] at prev
    have gone : w.up.r.old = none := prev.2
    have clear := publicInsert key val wrote prev.1
    rw [Result.saved, gone] at clear
    have frames := Frame.issued (fixed := fixed) (guard 11) pages input answers
    have same : Frame.received (guard 11) w.up.r = w.up.r := by
      unfold Frame.received
      rw [gone]
      change { w.up.r with old := none } = _
      rw [← gone]
    rw [right, same] at frames
    exact ⟨gone, frames, raised, clear⟩
  | some v =>
    rw [old] at prev
    have past : w.up.r.old = some (guard 11) := prev.2
    obtain ⟨got, read, nop⟩ :=
      ofRead types ord pages base.1 base.image config root answers past old
    rw [right] at got
    let g := returned w v
    have ready : Cascade.Root c (fill w.up.r g) (final d w.up.rs) x ts := by
      cases grant with
      | keep no => exact .keep no
      | grow k y yes grant fits =>
        exact Cascade.Root.grow (r := fill w.up.r g) k y yes grant fits
    have new := Direct.promoted code { w.up.a with n := t.rows.length } ready
      (fun bad => by cases bad)
    have call := publicInsert key val new prev.1
    have length : w.up.r.length t.rows.length = t.rows.length := by
      rw [Result.length, past]
      rfl
    have frames := Frame.issued (fixed := fixed) g pages input answers
    have same : Frame.received g w.up.r = fill w.up.r g := by
      unfold Frame.received
      rw [past]
      rfl
    rw [right, same] at frames
    refine ⟨got, frames, Direct.observeRaise _ new, ?_, read, nop,
      durable got⟩
    rw [length]
    exact call

end Update.Guard
