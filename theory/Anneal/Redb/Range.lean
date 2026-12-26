-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Contents
public import Anneal.Redb.Decode

@[expose] public section

namespace Anneal.Redb

/-!
A bounded traversal of the decoded store. A separator is an upper bound
on the left child and a strict lower bound on all later children. Equality
is important for an excluded lower endpoint. A shortened separator need
not appear in any leaf. The model reads a single snapshot and does not
address cursor invalidation across mutations.
-/

def skipLeft (ord : KeyOrder) (lo : Bound) (sep : Bytes) : Bool :=
  match lo with
  | .unbounded => false
  | .included k => ord.lt sep k
  | .excluded k => !ord.lt k sep

def skipRest (ord : KeyOrder) (hi : Bound) (sep : Bytes) : Bool :=
  match hi with
  | .unbounded => false
  | .included k | .excluded k => !ord.lt sep k

private theorem empty_scan {ord lo hi xs}
    (outside : ∀ x, x ∈ xs → inRange ord lo hi x.1 = false) :
    scan ord lo hi xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if inRange ord lo hi x.1 then x :: scan ord lo hi xs else scan ord lo hi xs) = []
    rw [outside x (.head _)]
    exact ih (fun y h => outside y (.tail x h))

theorem left_empty {ord xs k ys} (sep : Separates ord xs k ys)
    (lo hi : Bound) (skip : skipLeft ord lo k = true) : scan ord lo hi xs = [] := by
  apply empty_scan
  intro x h
  have bound := sep.1 x h
  unfold inRange
  cases lo with
  | unbounded => cases skip
  | included b =>
    dsimp only
    rw [ord.le_lt x.1 k b bound skip]
    rfl
  | excluded b =>
    have le : ord.lt b k = false := by
      change (!ord.lt b k) = true at skip
      cases h : ord.lt b k <;> rw [h] at skip <;> cases skip
    dsimp only
    cases lt : ord.lt b x.1 with
    | false => rfl
    | true =>
      have impossible := Eq.trans le.symm (ord.lt_le _ _ _ lt bound)
      cases impossible

theorem rest_empty {ord xs k ys} (sep : Separates ord xs k ys)
    (lo hi : Bound) (skip : skipRest ord hi k = true) : scan ord lo hi ys = [] := by
  apply empty_scan
  intro y h
  have bound := sep.2 y h
  have above : ∀ b, (!ord.lt k b) = true → ord.lt b y.1 = true := by
    intro b le
    cases a : ord.lt k b <;> rw [a] at le
    · exact ord.le_lt _ _ _ a bound
    · cases le
  unfold inRange
  cases hi with
  | unbounded => cases skip
  | included b =>
    dsimp only
    rw [above b skip]
    exact Bool.and_false _
  | excluded b =>
    dsimp only
    rw [ord.asymm _ _ (above b skip)]
    exact Bool.and_false _

def orient (backward : Bool) (xs : List Entry) : List Entry :=
  if backward then xs.reverse else xs

def combine (backward : Bool) (left right : List Entry) : List Entry :=
  if backward then right ++ left else left ++ right

private theorem orient_append (backward : Bool) (xs ys : List Entry) :
    orient backward (xs ++ ys) = combine backward (orient backward xs) (orient backward ys) := by
  cases backward with
  | false => rfl
  | true =>
    change (xs ++ ys).reverse = ys.reverse ++ xs.reverse
    induction xs with
    | nil => exact (List.append_nil _).symm
    | cons x xs ih =>
      change (x :: (xs ++ ys)).reverse = ys.reverse ++ (x :: xs).reverse
      rw [List.reverse_cons, List.reverse_cons, ih, List.append_assoc]

def visitRow (ord : KeyOrder) (lo hi : Bound) (backward : Bool)
    (read : PageNo → Option (List Entry)) : List PageNo → List Bytes → Option (List Entry)
  | [p], [] => read p
  | p :: ps, k :: ks =>
    match (if skipLeft ord lo k then some [] else read p),
          (if skipRest ord hi k then some [] else visitRow ord lo hi backward read ps ks) with
    | some left, some right => some (combine backward left right)
    | _, _ => none
  | _, _ => none

def visitPage (decode : Decoder) (ord : KeyOrder) (s : Store)
    (lo hi : Bound) (backward : Bool) : Nat → PageNo → Option (List Entry)
  | 0, _ => none
  | fuel + 1, p =>
    match (s p).bind decode with
    | none => none
    | some (.leaf xs) => some (orient backward (scan ord lo hi xs))
    | some (.branch ps ks) =>
      visitRow ord lo hi backward (visitPage decode ord s lo hi backward fuel) ps ks

theorem Row.range_correct {fmt decode ord s h ps ks pages xs}
    (row : Row fmt decode ord s h ps ks pages xs) (lo hi : Bound) (backward : Bool) :
    ∀ fuel, h < fuel →
      visitRow ord lo hi backward (visitPage decode ord s lo hi backward fuel) ps ks =
        some (orient backward (scan ord lo hi xs)) := by
  induction row with
  | leaf live read _ _ =>
    intro fuel enough
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ enough)
    | succ fuel => simp only [visitRow, visitPage, live, Option.bind, read]
  | @join h p ps ks a b xs ys k _ _ sep first rest =>
    intro fuel enough
    let visit := visitPage decode ord s lo hi backward fuel
    have left : (if skipLeft ord lo k then some [] else visit p) =
        some (orient backward (scan ord lo hi xs)) := by
      cases skip : skipLeft ord lo k with
      | false => exact first fuel enough
      | true => rw [left_empty sep lo hi skip]; cases backward <;> rfl
    have right : (if skipRest ord hi k then some [] else visitRow ord lo hi backward visit ps ks) =
        some (orient backward (scan ord lo hi ys)) := by
      cases skip : skipRest ord hi k with
      | false => exact rest fuel enough
      | true => rw [rest_empty sep lo hi skip]; cases backward <;> rfl
    rw [visitRow, left, right, scan_append, orient_append]
  | branch live read _ _ children =>
    intro fuel enough
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ enough)
    | succ fuel =>
      simp only [visitRow, visitPage, live, Option.bind, read]
      exact children fuel (Nat.lt_of_succ_lt_succ enough)

def rangeScan (fmt : Layout) (ord : KeyOrder) (s : Store) (root : Option PageNo)
    (lo hi : Bound) (backward : Bool) (fuel : Nat) : Option (List Entry) :=
  match root with
  | none => some []
  | some p => visitPage (decodePage fmt) ord s lo hi backward fuel p

theorem rangeScan_correct {fmt ord s root xs} (tree : ValidTree fmt ord s root xs) :
    ∃ height, ∀ lo hi backward fuel, height < fuel →
      rangeScan fmt ord s root lo hi backward fuel = some (range (contents tree) lo hi backward) := by
  cases root with
  | none =>
    change xs = [] at tree
    subst xs
    refine ⟨0, ?_⟩
    intro lo hi backward fuel enough
    cases backward <;> rfl
  | some p =>
    cases tree with
    | intro h witness =>
      cases witness with
      | intro pages pair => exact ⟨h, pair.2.range_correct⟩

end Anneal.Redb
