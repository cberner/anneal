-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishChargeSpec
import Init.Data.BitVec.Lemmas
import Init.Data.List.Lemmas

namespace Update.Publish.Trail
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath PageLog
open PlanDelete Direct.Repair

theorem kept (a : Leaves) (xs) (ok : positions a.sel = some a.ids) :
    surviving a.page xs (Direct.Repair.rows a) = some (a.cut.survivorsOf xs) := by
  unfold Direct.Repair.rows Cut.rd view unit
  rw [surviving]
  rw [ite_eq_left (show a.cut.page = a.page from rfl), ok]
  rfl

theorem togetherRows (b : Bool) (a : Leaves) (xs ys)
    (ok : positions a.sel = some a.ids) :
    rows a.page a.peer xs ys (mix b a) = some (together a xs ys) := by
  have all : sibling a.peer (.call 73 [leafBuilder, a.rd, absent] unit) = true := by
    unfold Leaves.rd view absent unit
    rw [sibling]
    exact decide_eq_true rfl
  have someRows := kept a xs ok
  unfold mix together Leaves.union
  split
  · change (if sibling a.peer (Direct.Repair.rows a) then _ else _) = _
    rw [show sibling a.peer (Direct.Repair.rows a) = false from rfl, all]
    simp only [Bool.false_eq_true, ite_false, ite_true, someRows]
    rfl
  · change (if sibling a.peer (.call 73 [leafBuilder, a.rd, absent] unit) then _
        else _) = _
    rw [all]
    simp only [ite_true, someRows]
    rfl

theorem assembled (p : Parts) (es fs : List Event) :
    assemble p (es ++ fs) =
      ⟨(assemble p es).nodes ++ (assemble p fs).nodes,
       (assemble p es).keys ++ (assemble p fs).keys⟩ := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.cons_append, assemble, ih, assemble]
    cases pushed p e with
    | none => rfl
    | some q =>
      change Parts.mk (q.nodes ++ (_ ++ _)) (q.keys ++ (_ ++ _)) =
        Parts.mk ((q.nodes ++ _) ++ _) ((q.keys ++ _) ++ _)
      rw [List.append_assoc, List.append_assoc]

private theorem pushNode (a : Parts) (x : Child) (es) :
    assemble a (callNode x :: es) =
      ⟨x :: (assemble a es).nodes, (assemble a es).keys⟩ := by
  rw [assemble]
  have eq : pushed a (callNode x) = some ⟨[x], []⟩ := by
    exact congrArg (fun n => some (Parts.mk [(x.1, n)] []))
      (show BitVec.ofNat 128 x.2.toNat = x.2 by simp)
  rw [eq]
  rfl

private theorem sentNodes (a : Parts) (xs : List Child) :
    assemble a (xs.map callNode) = ⟨xs, []⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, pushNode, ih]

private theorem sentKeys (a : Parts) (ks : List Bytes) :
    assemble a (ks.map (callKey 34)) = ⟨[], ks⟩ := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, assemble, ih]
    rfl

private theorem ordered (b : Bool) (a : Pair) (v : Parts) (n : Nat) {es}
    (ok : assemble a.data es = v) :
    assemble a.data (Direct.Repair.push b a n es) = a.join v := by
  let before := [count a.peer,
    Event.call (Direct.Path.fixed b) [] (width a.p.c.keyWidth),
    .call 38 [allocator a.p.c, tracking, .word (a.count + n),
      width a.p.c.keyWidth] nested, Direct.Repair.key a.p.a a.p.low a.link]
  let all := Event.call 146 [nested, a.peer.rd] unit
  let k := callKey 33 a.link
  change assemble a.data (before ++ (if a.p.i < a.p.neighbor then
    es ++ [k, all] else all :: k :: es)) = _
  have skip : assemble a.data before = ⟨[], []⟩ := by cases b <;> rfl
  rw [assembled, skip]
  unfold Pair.join
  split
  · rw [assembled, ok]
    simp only [List.nil_append]
    change Parts.mk (v.nodes ++ (a.data.nodes ++ [])) (v.keys ++ a.link :: (a.ks ++ [])) = _
    rw [List.append_nil, List.append_nil]
  · change Parts.mk (a.data.nodes ++ (assemble a.data es).nodes)
      (a.ks ++ a.link :: (assemble a.data es).keys) = _
    rw [ok]

theorem innerChild (b : Bool) (a : Pair) (x : Child) :
    assemble a.data (singleton b a x) = a.join (Pair.root x) :=
  ordered b a _ _ (sentNodes a.data [x])

theorem innerGroup (b : Bool) (a : Pair) (v : Parts) :
    assemble a.data (Direct.Repair.group b a v) = a.join v := by
  unfold Direct.Repair.group
  apply ordered
  rw [assembled, sentNodes, sentKeys]
  simp only [List.append_nil, List.nil_append]

private theorem childSlots (p : Parent) (i : Nat) (xs : List Page) :
    assemble ⟨[], []⟩ (Direct.Repair.children p i xs) =
      ⟨exceptAt p.skip p.i i xs, []⟩ := by
  induction xs generalizing i with
  | nil => rfl
  | cons q xs ih =>
    unfold Direct.Repair.children at *
    rw [exceptAt, exceptAt]
    split
    · exact ih _
    · rw [List.flatten_cons, assembled, ih]
      have h : assemble ⟨[], []⟩ (copySlot p i q) = ⟨[p.skip i q], []⟩ := by
        exact (pushNode ⟨[], []⟩ (p.skip i q) [])
      rw [h]
      rfl

private theorem keySlots (p : Parent) (i : Nat) (xs : List Bytes) :
    assemble ⟨[], []⟩ (Direct.Repair.keys p i xs) =
      ⟨[], exceptAt (fun _ k => k) p.i i xs⟩ := by
  induction xs generalizing i with
  | nil => rfl
  | cons q xs ih =>
    unfold Direct.Repair.keys at *
    rw [exceptAt, exceptAt]
    split
    · exact ih _
    · rw [List.flatten_cons, assembled, ih]
      rfl

theorem without (p : Parent) :
    assemble ⟨[], []⟩ (count p.a :: (Direct.Repair.children p 0 p.a.ps ++
      count p.a :: count p.a :: Direct.Repair.keys p 0 p.kept)) = p.without := by
  have eq : ∀ es, assemble ⟨[], []⟩ (count p.a :: es) = assemble ⟨[], []⟩ es :=
    fun _ => rfl
  rw [eq, assembled, childSlots, eq, eq, keySlots]
  simp only [List.append_nil, List.nil_append]
  rfl

end Update.Publish.Trail
