-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EndpointBranch
import LookupHeight
import LookupEntry
import UpdateBuild

namespace TableRead.Edge
open Spec Dispatch

private theorem sameEnd {vs : List View} {v : View} (right : Bool)
    (leading : endpoint right vs = some v) (nonempty : v.rows ≠ []) :
    endpoint right (contents vs) = endpoint right v.rows := by
  cases right with
  | false =>
    cases vs with
    | nil => cases leading
    | cons x xs =>
      have eq : x = v := Option.some.inj leading
      subst x
      exact List.getElem?_append_left (List.length_pos_iff.mpr nonempty)
  | true =>
    have last : vs.getLast? = some v := List.getLast?_eq_getElem?.trans leading
    -- Split the list directly. The general getLast? equivalence
    -- would add quotient soundness to the ordered theorem.
    obtain rfl | ⟨xs, y, rfl⟩ := List.eq_nil_or_concat vs
    · cases last
    rw [List.concat_eq_append, List.getLast?_concat] at last
    have eq := Option.some.inj last
    subst y
    rw [List.concat_eq_append]
    change (contents (xs ++ [v]))[(contents (xs ++ [v])).length - 1]? =
      v.rows[v.rows.length - 1]?
    rw [← List.getLast?_eq_getElem?, ← List.getLast?_eq_getElem?]
    have nodes : contents (xs ++ [v]) = contents xs ++ v.rows := by
      rw [contents, List.flatMap_append]
      exact congrArg _ (List.append_nil _)
    rw [nodes, List.getLast?_append, List.getLast?_eq_some_getLast nonempty]
    rfl

private theorem below {a : Reply} {right : Bool} {vs : List View} {v t : View}
    {fixed s fault} (member : v ∈ vs)
    (pages : t.below = vs.flatMap View.pages)
    (same : endpoint right t.rows = endpoint right v.rows)
    (correct : Correct fixed right s fault v a) :
    Correct fixed right s fault t a := by
  cases a with
  | pair k b =>
    have held : k.source.page ∈ t.below := by
      rw [pages]
      exact Tree.member.mpr ⟨v, member, correct.2.1⟩
    rw [Correct, same]
    exact ⟨correct.1, .tail _ held, correct.2.2⟩
  | failed p e =>
    rw [Correct, pages]
    exact ⟨Tree.member.mpr ⟨v, member, .tail _ correct.1⟩, correct.2⟩

private theorem checkedPair {fixed c s p xs i}
    (types : Point.Types fixed c) (leaf : Spec.leaf c s p xs)
    (bound : i < xs.length) :
    Point.typed fixed (xs[i]'bound).1 ∧ Point.typed fixed (xs[i]'bound).2 := by
  constructor
  · intro word
    have fits := leaf.2.2.2.1
    rw [types.1, word] at fits
    have inside : i < (xs.map Prod.fst).length := by rw [List.length_map]; exact bound
    have mem := List.getElem_mem inside
    rw [List.getElem_map] at mem
    exact fits _ mem
  · intro word
    have fits := leaf.2.2.2.2.1
    rw [types.2, word] at fits
    have inside : i < (xs.map Prod.snd).length := by rw [List.length_map]; exact bound
    have mem := List.getElem_mem inside
    rw [List.getElem_map] at mem
    exact fits _ mem

theorem leaf {fixed c s image} (right : Bool) (fault : Point.Fault)
    (types : Point.Types fixed c) (t : View) (atRoot : s t.root = some image)
    (page : Spec.leaf c s t.root t.rows) (fields : Fields.LeafFields c image t.rows) :
    Correct fixed right s fault t
      (pair c ⟨t.root, image⟩ t.rows.length (index right t.rows.length)) := by
  let r : Point.Snapshot := ⟨t.root, image⟩
  let xs := t.rows
  have pos := fields.header.positive
  have lt : index right xs.length < xs.length := by
    cases right
    · exact pos
    · exact Nat.sub_lt pos (Nat.succ_pos _)
  have both := fields.entry lt
  have type := checkedPair types page lt
  have a := Point.delivers r both.1 fields.header.length type.1
  have b := Point.delivers r both.2 fields.header.length type.2
  exact ⟨rfl, .head _, atRoot, _, _, List.getElem?_eq_getElem lt, a, b,
    fun n => ⟨.cloned (.clone n), a.2 _ (.cloned (.clone n)),
      b.2 _ (.cloned (.clone n))⟩⟩

-- The physical path descends one level per recursive call. Derive
-- both the subtraction and the next depth check from the tree, even
-- on the last child of a sparsely filled branch.
private theorem visit (tb right : Bool) (req : Point.ReadArgs)
    (slot header : Data) (fault : Point.Fault)
    {fixed c s h t image d m} (types : Point.Types fixed c)
    (root : WellFormedTree c s h t) (loaded : s t.root = some image)
    (space : d + h < 128) (layers : h ≤ m) :
    ∃ reply, Descent right c s fault ⟨t.root, image⟩ reply ∧
      Correct fixed right s fault t reply ∧
      Visit tb fixed right c s fault m (Point.receiver req.hint slot header)
        ⟨t.root, image⟩ d reply.result := by
  induction h generalizing t image d m with
  | zero =>
    obtain ⟨_, read, fields⟩ := Fields.leaf_fields root.2
    rw [loaded] at read
    cases read
    have width := types.1.trans types.2.symm
    have depth := Nat.not_lt.mpr (Nat.le_of_lt space)
    refine ⟨_, .leaf fields, ?_, atLeaf m _ d depth width fields.header⟩
    exact leaf right fault types t loaded root.2 fields
  | succ h ih =>
    obtain ⟨vs, ks, used, page, _, rows, rest, _, kids⟩ := root
    obtain ⟨_, read, fields⟩ := Fields.branch_fields page (Decode.roots kids)
    rw [loaded] at read
    cases read
    have count := fields.count
    rw [List.length_map] at count
    let i := index right (ks.length + 1)
    have bound : i ≤ ks.length := by
      cases right
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    have inside : i < vs.length := by
      rw [count]
      exact Nat.lt_succ_of_le bound
    let v := vs[i]
    have atI : vs[i]? = some v := List.getElem?_eq_getElem inside
    have pick : endpoint right vs = some v := by
      rw [endpoint, count]
      exact atI
    have member := List.getElem_mem inside
    have child := kids v member
    have next : Fields.ChildAt image ks.length i v.root := by
      obtain ⟨_, which, link⟩ := fields.child i bound
      rw [List.getElem?_map, atI] at which
      cases which
      exact link
    have front : endpoint right t.rows = endpoint right v.rows := by
      rw [rows]
      exact sameEnd right pick (Tree.tree_laws _ _ _ _ child).1
    have room := Nat.lt_of_le_of_lt (Nat.le_add_right d (h + 1)) space
    cases service : fault v.root with
    | some e =>
      have pageIn : v.root ∈ t.below := by
        rw [rest]
        exact Tree.member.mpr ⟨v, member, .head _⟩
      exact ⟨.failed v.root e, .failed fields.header next service, ⟨pageIn, service⟩,
        failAt req slot header d m (Nat.not_lt.mpr (Nat.le_of_lt room))
          fields.header next service⟩
    | none =>
      obtain ⟨bytes, atPage⟩ := Point.presentRoot child
      cases m with
      | zero => exact False.elim (Nat.not_succ_le_zero _ layers)
      | succ m =>
        have smaller : d + 1 + h < 128 := by
          rw [Nat.add_assoc, Nat.add_comm 1]
          exact space
        obtain ⟨reply, path, correct, run⟩ :=
          ih child atPage smaller (Nat.le_of_succ_le_succ layers)
        exact ⟨reply, .child fields.header next service atPage path,
          below member rest front correct,
          recurse (q := ⟨v.root, bytes⟩) req slot header room fields.header
            next service atPage run⟩

private theorem side (right : Bool) : Side right := by
  intro tb fixed c types s h root valid small name req
  cases root with
  | none => exact vacant tb fixed right c s name req
  | some t =>
    rw [Update.singleton] at small
    have room := Point.height valid small
    obtain ⟨bytes, atRoot⟩ := Point.presentRoot valid
    let r : Point.Snapshot := ⟨t.root, bytes⟩
    refine ⟨bytes, atRoot, Point.created req fixed _ _, ?_⟩
    intro fault
    obtain ⟨reply, path, correct, run⟩ :=
      visit tb right req (Point.present r.handle)
        (Point.present (Point.header req t.root t.rows.length)) fault types
        valid atRoot (d := 0) (by rw [Nat.zero_add]; exact room)
        (m := 127) (Nat.le_of_lt_succ room)
    exact ⟨reply, path, correct, result (cached req r _ name run)⟩

theorem law : Law := ⟨side false, side true⟩

end TableRead.Edge
