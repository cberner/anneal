-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateTip

namespace Update
open Spec TreeFlow TreeFlow.Grow TreeFlow.Cascade TreeEdit PageLog

variable {c : Config} {cmp : Compare} {d : Directory} {s : Store}
  {a : Source} {right : Bool} {r u : Result} {rs : List Request} {ids : List Page}
  {pick : Spec.Separator} {h : Nat} {v : View} {layer : Lift.Layer}

-- No parent may substitute its own guard for the one from below.
-- This includes an in-place child, a copied parent, and a promoted
-- separator that makes the parent itself split.
private theorem forwarded (act : Return layer r d u rs)
    {prior} (old : Prior r prior) : Prior u prior := by
  cases act with
  | rebuild _ _ _ fit => cases fit <;> exact old
  | _ => exact old

theorem insertPath (fixed : Bool) (order : KeyOrder c cmp)
    (leaf : LeafCall.Law) (pack : TreeFlow.Rebuild.Law)
    (input : RemovePath.Inputs c d s) (image : Image c d h v)
    (config : a.c = c) (root : a.p = v.root)
    (put : Put pick d s a right r rs ids) :
    let prior := lookup a.k v.rows
    Prior r prior ∧ Path fixed c cmp d s a.k prior
      (Replacement c a.k a.v) a.p ids := by
  induction put generalizing h v with
  | tip tip op choice keys =>
    have loc := (congrArg d root.symm).trans op.whereAt
    rw [(image.ofLeaf loc).2]
    exact atTip fixed order leaf pack input config op choice keys
  | step l op slot _ _ act ih =>
    obtain ⟨_, loc⟩ := slot
    change l.c = c at config
    rw [config] at loc
    obtain ⟨_, w, _, _, lower, atRoot, fields, next, same⟩ :=
      descend fixed order input.2.2 image (k := l.key) root op.whereAt
        op.saved op.child (fun _ _ h _ => unique order loc h)
    obtain ⟨old, call⟩ := ih lower config atRoot
    change Prior _ (lookup l.key v.rows) ∧
      Path fixed c cmp d s l.key (lookup l.key v.rows)
        (Replacement c l.key l.value) l.p _
    rw [same]
    exact ⟨forwarded act old, .step op.whereAt op.saved fields op.child next call⟩

theorem prior {prior} (old : Prior r prior) : r.saved = saved prior := by
  unfold Grow.Result.saved
  rw [old.2]
  cases prior <;> rfl

end Update
