-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiReadSpec
import MultiEdits
import MultiGroupLaws
import GuardExit

namespace Ordered.Multimap
open Spec TableProgress.Multi

private theorem convert : Conversion := by
  intro c s p xs h
  have decoded := Decode.leaf h
  obtain ⟨_, n, _, keys, vals, pad, _, _, tail, data, _⟩ := h
  have cut : (image c pad xs ++ tail).take (leafSize c xs) = image c pad xs := by
    rw [← Tree.packing_law.1 c pad xs, List.take_left]
  refine ⟨pad, _, data, cut, decoded, ?_, ?_⟩
  · rw [cut]
    exact Decode.leafCopy n keys vals (pad := pad) (tail := []) (by rw [List.append_nil])
  · intro more
    exact Decode.leafCopy n keys vals (pad := pad) (tail := more) rfl

private theorem copy (x : Bytes) : Held (copied x) x := by
  intro s
  change Update.Guard.extract 0 x.length x = some x
  rw [Update.Guard.extract, Nat.zero_add, ite_eq_left (Nat.le_refl _), List.drop_zero,
    List.take_of_length_le (Nat.le_refl _)]

private theorem shared {bs g v} (grant : Shared bs g v) : Held g v := by
  obtain ⟨lo,hi,slice,eq⟩ := grant
  subst g
  exact fun _ => Update.Guard.fromSlice slice

-- Keep the unconsumed rows aligned with the projected half-open window.
-- In the back case take the last guard before shortening the window.
private theorem stream {l key a b ds} (steps : Inline pool l key a b ds)
    (xs : Rows) (size : a + xs.length = b)
    (grant : ∀ i e, xs[i]? = some e → Held (key (a+i)) e.1) :
    Stream l key a b ds (Scan.normal xs ds) := by
  induction steps generalizing xs with
  | stop finish => exact .stop finish
  | @done i ds dir call _ ih =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (Nat.add_left_cancel
      (size.trans (Nat.add_zero i).symm))
    subst xs
    cases dir <;> exact .done _ call (ih [] size grant)
  | @front a b ds live call _ ih =>
    cases xs with
    | nil => exact False.elim (Nat.ne_of_lt live size)
    | cons e xs =>
      refine .front live call (grant 0 e rfl) (ih xs ?_ ?_)
      · rw [Nat.add_right_comm]; exact size
      · intro i x h
        rw [Nat.add_right_comm]
        exact grant (i+1) x h
  | @back a b ds live call _ ih =>
    cases h : xs.reverse with
    | nil =>
      have empty : xs = [] := by rw [← List.reverse_reverse xs, h]; rfl
      subst xs; exact False.elim (Nat.ne_of_lt live size)
    | cons e r =>
      have cut : xs = r.reverse ++ [e] := by
        rw [← List.reverse_reverse xs, h, List.reverse_cons]
      rw [Scan.normal, h]
      rw [cut, List.length_append] at size
      have last : a + r.reverse.length = b-1 := by
        rw [← size]; rfl
      rw [cut] at grant
      refine .back live call ?_ (ih r.reverse last ?_)
      · rw [← last]
        exact grant _ _ (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
      · intro i y hy
        exact grant _ _ (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hy).1]; exact hy)

variable {f : Bool}

private theorem children (i : Image f (some 0)) (p ds) :
    Walk i .unbounded .unbounded (itemActions i p) ds := by
  refine walk i (a := itemActions i p) (lo := .unbounded) (hi := .unbounded) ?_ trivial trivial ds
  have ok := validMembers p
  refine ⟨ok.stop, ok.done, ?_, ok.fail⟩
  intro n dir e g bs
  refine ⟨ok.item _ _ _ _ _, ?_⟩
  intro backed stored
  obtain ⟨page, _, _, load, _, _, _, key, _⟩ := backed
  cases Option.some.inj (stored.symm.trans load)
  unfold keyGuard
  cases p.retired.isEmpty
  · exact copy _
  · exact fun _ => Update.Guard.fromSlice key

private theorem valuesAt {bs xs} {child : Group f} (grant : Grants bs xs child)
    (g ds p) : ValuesAt g bs xs ds p child := by
  cases child with
  | leaf key n fits =>
    obtain ⟨eq, read⟩ := grant
    refine stream (inlineLaw _ _ _ _ _ (Nat.zero_le _) fits _) xs ?_ ?_
    · rw [Nat.zero_add]; exact eq.symm
    · intro i e atSlot; rw [Nat.zero_add]; exact shared (read _ _ atSlot)
  | branch i t sum root fits =>
    have run := children i p ds
    refine ⟨run, ?_⟩
    intro reliable
    obtain ⟨v,rs,_,calls,_,_,normal⟩ := run
    rw [normal reliable, show i.rows .unbounded .unbounded = xs from grant] at calls
    exact ⟨v,calls⟩

private theorem full (cmp) (xs : Rows) : forward cmp .start .past xs = xs := by
  have skip : xs.dropWhile (fun e => earlier cmp e .start) = xs := by cases xs <;> rfl
  rw [forward, skip]
  clear skip
  induction xs with
  | nil => rfl
  | cons e r ih => exact congrArg (List.cons e) ih

private theorem point (i : Image f none) (d k) : PointRead i d k := by
  constructor
  · have ok := i.valid
    unfold contentsOf Image.rows
    cases h : i.source with
    | none => rfl
    | some t =>
      rw [h] at ok
      rw [Scan.selectedRows, lower, upper, full]
      exact (MapProof.access_law _ _ i.order _ _ _ ok.2).1 k
  · cases lookup k (contentsOf i) with
    | none => exact fun empty _ ds => children empty pool ds
    | some raw =>
      intro o
      exact ⟨opening.builds .., fun ds => valuesAt o.grants _ ds pool⟩

private theorem range (i : Image f none) (d a b) (lo : Scan.Legal i.cfg a)
    (hi : Scan.Legal i.cfg b) : Ranges i d a b := by
  refine ⟨?_, ?_, ?_⟩
  · have ok := i.valid
    unfold Image.rows
    cases h : i.source with
    | none => exact .nil
    | some t =>
      rw [h] at ok
      exact ((MapProof.map_laws _ _ i.order).2 _ _ _ ok.2).2.1 a b |>.1
  · intro k raw
    have ok := i.valid
    unfold contentsOf Image.rows
    cases h : i.source with
    | none => simp [Scan.selectedRows, lookup]
    | some t =>
      rw [h] at ok
      rw [Scan.selectedRows, Scan.selectedRows, show lower (.unbounded : Endpoint Bytes) = .start from rfl,
        show upper (.unbounded : Endpoint Bytes) = .past from rfl, full]
      exact (((MapProof.map_laws _ _ i.order).2 _ _ _ ok.2).2.1 a b).2.2 k raw
  · intro decode plan ds
    have ok := totalGroups decode plan
    refine walk i (a := visits d decode plan) ⟨ok.stop, ok.done, ?_, ok.fail⟩ lo hi ds
    intro n dir e g bs
    exact ⟨ok.item _ _ _ _ _, copy _, fun grant => valuesAt grant _ _ _⟩

private theorem forwardOnly (xs : Rows) : Scan.normal xs (ascending xs) = xs.map Scan.Reply.item := by
  induction xs with
  | nil => rfl
  | cons e xs ih => exact congrArg (List.cons (.item e)) ih

private theorem detached {bs xs} {child : Group f} (grant : Grants bs xs child) (g) :
    Detached g bs xs child := by
  cases child with
  | leaf key n fits => exact fun ds => valuesAt grant g ds pool
  | branch i t sum root fits =>
    intro pages enumeration handles owner
    refine ⟨finished _ _ _, ?_, fun ds => valuesAt grant g ds owner⟩
    intro e guard page
    have n := enumeration.1
    cases pages with
    | nil => cases n
    | cons => rfl

theorem law : Law := by
  refine ⟨edits, convert, Code.counts, Code.gets, Code.ranges,
    fun _ => point, fun _ => range, ?_⟩
  intro f i v d after k valid frame
  refine ⟨edits.take _ _ _ _ _ _ _ i.order valid frame, groupOrder i.order valid k,
    forwardOnly _, ?_⟩
  cases lookup k (contentsOf i) with
  | none => exact fun empty _ ds => children empty pool ds
  | some => exact fun o => detached o.grants _

end Ordered.Multimap
