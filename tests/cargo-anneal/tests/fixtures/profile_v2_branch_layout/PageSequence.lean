-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageMutate
import LeafBuildProofs
import RawStep

namespace PageLog
open Spec BuilderBudget

variable {c : Config} {d : Directory} {s : Store} {p : Page} {xs : List Entry}
  {ps : List Page} {ks : List Bytes} {page : Bytes}

private theorem column {w : Option Nat} {base : Nat} {items : List Bytes}
    (width : Width w items)
    (limit : w = none → base + items.flatten.length < 4294967296) :
    fitsColumn w base items := by
  cases w with
  | none => exact limit rfl
  | some n => exact fun x h => width x h n rfl

-- The allocation and the independent sums select the layout. Nothing
-- about the initial contents or the emitted offset tables is required.
theorem sizedLeaf (h : Ready c d p (.buildLeaf page xs)) :
    LeafBuild.Sized (layout c xs) page xs := by
  let ⟨_, buf, ne, count, _, key, val, keyEnd, valEnd⟩ := h
  refine ⟨ne, rfl, Nat.lt_succ_of_le count, rfl, rfl, column key keyEnd,
    column val ?_, buf.room⟩
  intro var
  have fits := valEnd var
  unfold leafSize payload at fits
  rw [← Nat.add_assoc] at fits
  exact fits

theorem buildLeaf (s : Store) (h : Ready c d p (.buildLeaf page xs)) :
    Progress c s p (.buildLeaf page xs) := by
  have size := sizedLeaf h
  let buf := h.2.1
  let l := layout c xs
  let ⟨_, prefixes, _, finish⟩ := LeafBuild.law l page xs size
  refine ⟨⟨size, buf.slice, prefixes, finish⟩, some (l.build page xs).page,
    rfl, ?_⟩
  intro node eq
  cases eq
  have bound := Nat.lt_trans buf.slice
    (by decide : 2 ^ 63 < 18446744073709551616)
  exact (finish.store _ p buf.valid buf.base buf.extent bound
    (here _ _ _)).2 h.2.2.2.2.1 |>.1

theorem sizedBranch {sums : BranchBuild.Checksums}
    (h : Ready c d p (.buildBranch page ps ks sums)) :
    BranchBuild.Ready c p page ps ks := by
  let ⟨_, buf, ne, count, len, _, keys, ends⟩ := h
  exact ⟨buf.valid, buf.base, buf.extent, Nat.lt_trans buf.slice (by decide),
    buf.room, ne, Nat.lt_succ_of_le count, len, column keys ends⟩

theorem buildBranch (s : Store) {sums : BranchBuild.Checksums}
    (h : Ready c d p (.buildBranch page ps ks sums)) :
    Progress c s p (.buildBranch page ps ks sums) := by
  have ready := sizedBranch h
  let ⟨_, buf, _, _, len, children, _⟩ := h
  let ⟨start, step, finished⟩ :=
    BranchNew.buildCalls c p page ps ks ready buf.slice sums
  let ⟨prefixes, install⟩ :=
    (BranchBuild.build_law c p page ps ks ready).2 false sums
  let ⟨out, did, built⟩ := install s
  refine ⟨⟨?_, ?_, finished⟩, some out, ?_, ?_⟩
  · have nonempty : 0 < ps.length := by rw [len]; exact Nat.succ_pos _
    have first := List.getElem?_eq_getElem nonempty
    exact ⟨_, first, (start _ first (children _ (List.getElem_mem nonempty))).1⟩
  · intro i hi
    let ⟨bytes, live, pre⟩ := prefixes i (Nat.le_of_lt hi)
    have index : i + 1 < ps.length := by rw [len]; exact Nat.succ_lt_succ hi
    have key := List.getElem?_eq_getElem hi
    have child := List.getElem?_eq_getElem index
    exact ⟨bytes, _, _, live, key, child,
      (step i bytes _ _ pre key child (children _ (List.getElem_mem index))).1⟩
  · rw [effect, did]
    rfl
  · intro node eq
    cases eq
    exact ⟨children, _, built.1.1⟩

end PageLog

namespace PageLog
open Spec BuilderBudget

variable {c : Config} {d : Directory} {s : Store} {p q : Page} {xs : List Entry}
  {ps : List Page} {ks : List Bytes} {page : Bytes}

private theorem same (p q : Page) : p = q ∨ p ≠ q := by
  by_cases eq : p.region = q.region ∧ p.index = q.index ∧ p.order = q.order
  · cases p
    cases q
    dsimp only at eq
    exact .inl (by rw [eq.1, eq.2.1, eq.2.2])
  · exact .inr (fun h => eq (by rw [h]; exact ⟨rfl, rfl, rfl⟩))

private theorem origin {job : Op} (ready : Ready c d p job)
    {node : Node} (written : expected job = some node) :
    Fresh d p ∨ ∃ old, d p = some old := by
  cases job with
  | buildLeaf => exact .inl ready.1
  | buildBranch | copyBranch => exact .inl ready.1
  | insert => exact .inr ⟨_, ready.1⟩
  | replace => exact .inr ⟨_, ready.1⟩
  | patch =>
    cases ready.1 with
    | inl fresh => exact .inl fresh
    | inr eq => exact .inr ⟨_, eq.symm ▸ ready.2.2.2.1⟩
  | erase => exact .inr ⟨_, ready.1⟩
  | redirect => exact .inr ⟨_, ready.1⟩
  | retire => cases written

-- Existing live allocations are already disjoint. A fresh one must
-- exclude every live page, including a source that still owns a guard.
theorem disjoint {r : Request} (before : Disjoint d)
    (ready : Ready c d r.target r.op) : Disjoint (advance d r) := by
  have clear {a b : Node} {p : Page}
      (hp : advance d r r.target = some a) (hq : advance d r p = some b)
      (ne : r.target ≠ p) : separate r.target p := by
    unfold advance at hp hq
    rw [here] at hp
    rw [away _ _ (Ne.symm ne)] at hq
    cases origin ready hp with
    | inl fresh => exact fresh _ _ hq
    | inr was =>
      let ⟨_, saved⟩ := was
      exact before _ _ _ _ saved hq ne
  intro p q a b hp hq ne
  cases same p r.target with
  | inl e =>
    subst p
    exact clear hp hq ne
  | inr awayP =>
    cases same q r.target with
    | inl e =>
      subst q
      exact other (clear hq hp (Ne.symm ne))
    | inr awayQ =>
      unfold advance at hp hq
      rw [away _ _ awayP] at hp
      rw [away _ _ awayQ] at hq
      exact before _ _ _ _ hp hq ne

theorem step (support : Supported c) (base : Present c s d)
    {job : Op} (ready : Ready c d p job) : Progress c s p job := by
  cases job with
  | buildLeaf => exact buildLeaf s ready
  | buildBranch => exact buildBranch s ready
  | insert => exact insert support base ready
  | replace => exact replace support base ready
  | patch => exact patch support base ready
  | erase => exact remove support base ready
  | copyBranch src ps ks =>
    let ⟨_, ok, extent, found⟩ := ready
    have current : Valid c s src (.branch ps ks) := base _ _ found
    let ⟨children, used, ne, limit, links, fit, store, bytes⟩ := current
    let ⟨_, pageSize, tail, saved, size, small⟩ := store
    have cap := size.trans extent.symm
    refine ⟨⟨_, saved, cap, Nat.lt_of_le_of_lt (Nat.le_of_eq cap)
      (short support ok)⟩, some (used ++ tail), ?_, ?_⟩
    · rw [effect, saved]; rfl
    · intro node eq
      cases eq
      exact ⟨children, used, ne, limit, links, fit,
        ⟨ok, pageSize, tail, here _ _ _, cap, small⟩, bytes⟩
  | redirect => exact redirect support base ready
  | retire => exact ⟨trivial, none, rfl, fun _ h => nomatch h⟩

theorem law : Law := by
  intro c d s rs support free base ready
  induction rs generalizing d s with
  | nil =>
    exact ⟨trivial, s, rfl, base, free, fun p node h => reads support
      (base p node h), fun _ _ => ⟨rfl, rfl⟩⟩
  | cons r rs ih =>
    let ⟨call, out, effectOk, valid⟩ := step support base ready.1
    let next := put s r.target out
    have storage : Present c next (advance d r) := by
      intro p node h
      unfold advance at h
      cases same p r.target with
      | inl eq =>
        subst p
        rw [here] at h
        exact valid _ h
      | inr ne =>
        rw [away _ _ ne] at h
        exact unchanged (base _ _ h) (away _ _ ne)
    have separate := disjoint (r := r) free ready.1
    let ⟨checked, db, execution, placed, safe, read, held⟩ :=
      ih _ _ separate storage ready.2
    refine ⟨⟨call, out, effectOk, storage, separate, checked⟩,
      db, ?_, placed, safe, read, ?_⟩
    · rw [execute, effectOk]
      exact execution
    · intro p keep
      have ne := keep r (.head _)
      let ⟨bytes, entry⟩ := held p (fun q h => keep q (.tail r h))
      exact ⟨bytes.trans (away _ _ ne), entry.trans (away _ _ ne)⟩

theorem linkRemoval (single : EraseTrace.SingleLaw) (bulk : EraseTrace.BulkLaw)
    {xs : List Entry} {ids : List Nat} {one : Bool}
    (e : Enables c s p (.erase xs ids one)) : Calls c s p (.erase xs ids one) := by
  let ⟨page, saved, positions, valid, legal, index, small, hk, hv⟩ := e
  refine ⟨page, saved, positions, ?_⟩
  cases one with
  | true =>
    let ⟨i, eq⟩ := index rfl
    subst ids
    let ⟨res, calls⟩ := single c s p xs page i valid saved small hk hv
      (legal.2 i (.head _))
    exact ⟨res, fun _ => ⟨i, rfl, calls⟩⟩
  | false =>
    exact ⟨bulk c s p xs page ids valid saved small hk hv legal,
      fun h => nomatch h⟩

private theorem linkStep (leafCalls : LeafExec.Law)
    (add : EditExec.InsertLaw) (sub : EditExec.ReplaceLaw)
    (single : EraseTrace.SingleLaw) (bulk : EraseTrace.BulkLaw)
    {op : Op} (e : Enables c s p op) : Calls c s p op := by
  cases op with
  | buildLeaf old xs =>
    let ⟨size, small, prefixes, _⟩ := e
    let ⟨steps, done, _⟩ := leafCalls _ old xs size rfl small
    refine ⟨?_, done⟩
    intro written x rest split
    exact (steps written x rest _ split (prefixes _ _ split)).1
  | insert l r k v =>
    let ⟨page, ready, room, small, key, val⟩ := e
    let ⟨valid, saved, gap, kw, vw, _⟩ := ready
    let ⟨_, out, _, _, did, steps, _⟩ := add c s p page l r k v valid saved
      small key val gap kw vw room
    exact ⟨page, out, saved, room, did, steps⟩
  | replace l r k old v =>
    let ⟨page, ready, room, small, key, val⟩ := e
    let ⟨valid, saved, width, _⟩ := ready
    let ⟨_, out, _, _, did, steps, _⟩ := sub c s p page l r k old v valid saved
      small key val width room
    exact ⟨page, out, saved, room, did, steps⟩
  | erase => exact linkRemoval single bulk e
  | _ => exact e

theorem linked : Linked := by
  intro leafCalls add sub single bulk c d s rs
  induction rs generalizing d s with
  | nil => exact fun _ => trivial
  | cons r rs ih =>
    intro e
    let ⟨call, out, did, valid, disjoint, rest⟩ := e
    exact ⟨linkStep leafCalls add sub single bulk call,
      out, did, valid, disjoint, ih _ _ rest⟩

end PageLog
