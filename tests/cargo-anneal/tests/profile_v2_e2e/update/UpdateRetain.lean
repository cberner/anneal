-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdatePathSpec
import CascadeEdit

namespace Update
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog

variable {d : Directory} {s : Store} {t : Tip} {r : Result} {rs : List Request}

private theorem beforeWrite {a : Source} {x : LeafCall.Slot}
    {kv : Entry} {rest : List Event} (hit : x.found = true) :
    Retains a x.i kv.2 (x.before a ++ ([LeafCall.number a] ++ x.save a kv ++
      .call Site.getMutable [PlanDelete.allocator a.c, num a.p]
        (success (writable a.p)) :: rest)) := by
  left
  let v := Data.bytes kv.2
  refine ⟨x.before a ++ [LeafCall.number a, LeafCall.atEntry a x.i kv,
    LeafCall.val kv, .call Site.ownBytes [v] v], rest, ?_⟩
  unfold LeafCall.Slot.save
  rw [hit, List.append_assoc, List.append_assoc, List.append_assoc]
  rfl

private theorem retained {a : Source} {x : LeafCall.Slot}
    (hit : x.found = true) (v : Bytes) {es : List Event}
    (inside : ∀ e, e ∈ Rebuild.retire a x → e ∈ es) :
    Retains a x.i v es := by
  right
  cases own : x.own with
  | false =>
    left
    apply inside
    unfold Rebuild.retire
    rw [hit, own]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  | true =>
    right
    apply inside
    unfold Rebuild.retire
    rw [hit, own]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

-- Recover a trace with the actual old-value constructor. A generic
-- existence result for the call would hide which bytes were saved.
theorem replacement (leaf : LeafCall.Law) (pack : Rebuild.Law)
    (base : t.Start d s) (op : t.Open d s) (choice : t.Choice d r rs)
    (hit : t.found = true) :
    Replacement t.a.c t.a.k t.a.v t.a.p t.a.page t.x.i t.kv.2 := by
  obtain ⟨_, _, _, slow, fast⟩ := Tip.checks leaf base op
  have build := fun h =>
    pack t.a d s t.x t.kv t.l t.r base op.pairs op.gap rfl (slow h)
  have yes : t.x.found = true := hit
  have old : t.x.prev = some (guard 11) := by
    unfold LeafCall.Slot.prev
    rw [yes]
    rfl
  cases choice with
  | fast start fits =>
    obtain ⟨_, _, _, call, _⟩ := fast start fits
    exact ⟨t.a, _, _, _, rfl, rfl, rfl, rfl, rfl, call, old, rfl,
      beforeWrite yes⟩
  | copy _ no same g space =>
    unfold Tip.Start at base
    rw [Tip.hit hit] at base
    unfold Tip.x at no
    rw [hit] at no
    have blocked :=
      (leaf.2 t.a d s t.l t.r t.kv.1 t.kv.2 t.own t.right base).2.2.2.2 no
    have call := (blocked.1 same g.p g.buf space).1
    refine ⟨t.a, _, _, _, rfl, rfl, rfl, rfl, rfl, call, rfl, rfl,
      .inr (.inl (List.mem_append_right _ ?_))⟩
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
  | large miss => cases hit.symm.trans miss
  | append miss => cases hit.symm.trans miss
  | single why small g space =>
    have call := ((build why).2.2.1 small g space).2.1
    refine ⟨t.a, _, _, _, rfl, rfl, rfl, rfl, rfl, call, old, rfl,
      retained yes _ ?_⟩
    intro e mem
    exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ mem)))
  | both why split g h first second k _ =>
    have call := ((build why).2.2.2 split g h first second).2.2.1 k
    refine ⟨t.a, _, _, _, rfl, rfl, rfl, rfl, rfl, call, old, rfl,
      retained yes _ ?_⟩
    intro e mem
    exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ mem)))))

end Update
