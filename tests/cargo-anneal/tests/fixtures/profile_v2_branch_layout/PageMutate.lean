-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageBase
import HeaderLaws
import BranchReadProofs
import RawChildProofs
import LeafEraseProofs
import LeafEditProofs

namespace PageLog
open Spec BuilderBudget

variable {c : Config} {s : Store} {p : Page} {xs : List Entry} {ps : List Page}
  {ks : List Bytes} {page : Bytes}

theorem reads (support : Supported c) {node : Node} (ok : Valid c s p node) :
    Reads c s p node := by
  cases node with
  | leaf xs =>
    let ⟨page, saved, _, size⟩ := leafBuffer support ok
    let ⟨_, bs, _, _, _, actual⟩ :=
      Header.cached _ _ _ _ _ ok saved size support.2.1 support.2.2
    exact ⟨Decode.law.1 _ _ _ _ ok, page, saved, bs, actual⟩
  | branch ps ks =>
    let ⟨valid, used, h⟩ := ok
    let ⟨page, saved, _, size⟩ := branchBuffer support h
    let ⟨ws, bs, _, _, _, actual⟩ :=
      BranchReader.prove _ _ _ _ _ _ _ h saved valid size support.2.1
    exact ⟨Decode.law.2.1 _ _ _ _ _ _ h valid, page, saved, used, ws, bs, h,
      actual⟩

-- At most one address changes. This local obligation suffices even
-- when later actions read the result or reuse a retired allocation.
def Progress (c : Config) (s : Store) (p : Page) (job : Op) :=
  Enables c s p job ∧
  ∃ out, effect c s p job = some out ∧
    ∀ node, expected job = some node → Valid c (put s p out) p node

end PageLog

namespace PageLog
open Spec BuilderBudget

variable {c : Config} {d : Directory} {s : Store} {p q : Page} {xs : List Entry}
  {ps : List Page} {ks : List Bytes} {page : Bytes}

variable {l r : List Entry} {k old v : Bytes}

theorem insert (support : Supported c) (base : Present c s d)
    (h : Ready c d p (.insert l r k v)) :
    Progress c s p (.insert l r k v) := by
  let ⟨atPage, gap, key, value, room⟩ := h
  have valid : leaf c s p (l ++ r) := base _ _ atPage
  let ⟨before, saved, cap, small⟩ := leafBuffer support valid
  rw [← cap] at room
  have guard := (LeafEdit.space_law.2 c s p before l r k v valid saved).mpr room
  have ready : LeafEdit.CanInsert c s p before l r k v :=
    ⟨valid, saved, gap, key, value, room.1⟩
  let ⟨out, did, edited⟩ := LeafEdit.insert_law _ _ _ _ _ _ _ _ ready
  refine ⟨⟨before, ready, guard, small, support.2⟩, some out, ?_, ?_⟩
  · rw [effect, saved, Option.bind_some, did]
    rfl
  · intro node eq
    cases eq
    exact (edited.2.2.2.2.2.2 _ (here _ _ _)).1

theorem replace (support : Supported c) (base : Present c s d)
    (h : Ready c d p (.replace l r k old v)) :
    Progress c s p (.replace l r k old v) := by
  let ⟨atPage, value, room⟩ := h
  have valid : leaf c s p (l ++ (k, old) :: r) := base _ _ atPage
  let ⟨before, saved, cap, small⟩ := leafBuffer support valid
  rw [← cap] at room
  have guard :=
    (LeafEdit.space_law.1 c s p before l r k old v valid saved).mpr room
  have ready : LeafEdit.CanReplace c s p before l r k old v :=
    ⟨valid, saved, value, room⟩
  let ⟨out, did, edited⟩ := LeafEdit.replace_law _ _ _ _ _ _ _ _ _ ready
  refine ⟨⟨before, ready, guard, small, support.2⟩, some out, ?_, ?_⟩
  · rw [effect, saved, Option.bind_some, did]
    rfl
  · intro node eq
    cases eq
    exact (edited.2.2.2.2.2.2 _ (here _ _ _)).1

-- Use the original value range for a same-size write. For a committed
-- source, the write targets a fresh copy and preserves the old version.
theorem patch (support : Supported c) (base : Present c s d)
    (h : Ready c d p (.patch q l r k old v)) :
    Progress c s p (.patch q l r k old v) := by
  let ⟨_, ok, size, atPage, same⟩ := h
  let rows := l ++ (k, old) :: r
  have valid : leaf c s q rows := base _ _ atPage
  let ⟨before, saved, _, _⟩ := leafBuffer support valid
  let ⟨did, changed⟩ := LeafEdit.patch_law c s q before l r k old v valid saved same
  have le : l.length ≤ rows.length := by
    rw [List.length_append]
    exact Nat.le_add_right _ _
  have start := ((LeafEdit.positions valid saved).2.2.2 _ le).2
  let out := LeafEdit.write before (LeafEdit.valuePos c rows l.length) v
  refine ⟨⟨before, saved, ?_⟩, some out, ?_, ?_⟩
  · rw [start]
    exact did
  · rw [effect, saved, Option.map_some, start]
  · intro node eq
    cases eq
    let tmp : Store := fun _ => some out
    exact moveLeaf (changed.2.2.2.2.2.2 tmp rfl).1 ok size (here _ _ _)

theorem redirect (support : Supported c) (base : Present c s d)
    {i : Nat} {child : Page} {sum : BitVec 128}
    (h : Ready c d p (.redirect ps ks i child sum)) :
    Progress c s p (.redirect ps ks i child sum) := by
  let ⟨saved, index, valid⟩ := h
  have ok : Valid c s p (.branch ps ks) := base _ _ saved
  let ⟨children, used, written⟩ := ok
  let ⟨before, stored, _, small⟩ := branchBuffer support written
  rw [written.2.2.1] at index
  let ⟨call, done⟩ := RawProof.replace _ _ _ _ _ _ written before stored small i
    (Nat.le_of_lt_succ index) child valid sum
  refine ⟨⟨before, stored, call⟩,
    some (BranchBuild.writeChildPage before i child sum), ?_, ?_⟩
  · rw [effect, stored]
    rfl
  · intro node eq
    cases eq
    refine ⟨?_, _, done.1.1⟩
    intro a ha
    cases List.mem_or_eq_of_mem_set ha with
    | inl old => exact children a old
    | inr eq => exact eq.symm ▸ valid

-- Each selected entry is located in the original page. This relates
-- the pointwise accessor proof to the list consumed by the bulk loop.
theorem collected (valid : leaf c s p xs) (saved : s p = some page)
    {ids : List Nat} (bounds : ∀ i, i ∈ ids → i < xs.length) :
    collect c page ids = LeafErase.plan c xs ids := by
  have locate := (LeafEdit.positions valid saved).2.2.2
  unfold collect LeafErase.plan LeafErase.ranges
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have hi := bounds i (.head _)
    let ⟨a, b⟩ := locate i (Nat.le_of_lt hi)
    let ⟨e, f⟩ := locate (i + 1) hi
    rw [List.map_cons, List.map_cons, ih (fun j h => bounds j (.tail i h)),
      a, b, e, f]
    rfl

theorem remove (support : Supported c) (base : Present c s d)
    {ids : List Nat} {one : Bool} (h : Ready c d p (.erase xs ids one)) :
    Progress c s p (.erase xs ids one) := by
  let ⟨stored, _, legal, fewer, single⟩ := h
  have valid : leaf c s p xs := base _ _ stored
  let ⟨before, saved, _, small⟩ := leafBuffer support valid
  have positions := collected valid saved legal.2
  let ⟨count, used, _⟩ := LeafEdit.positions valid saved
  have done := LeafErase.erase one valid saved legal
  let out := LeafErase.removeRanges one c xs.length (leafSize c xs)
    (LeafErase.plan c xs ids) before
  refine ⟨⟨before, saved, positions, valid, legal, single, small, support.2⟩,
    some out, ?_, ?_⟩
  · rw [effect, saved, Option.map_some, count, used, positions]
  · intro node eq
    cases eq
    exact (done.2.live fewer (here _ _ _)).1

end PageLog
