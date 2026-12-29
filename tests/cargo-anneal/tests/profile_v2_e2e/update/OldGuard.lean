-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OldGuardSpec
import GuardRead
import ProfileTransfer

namespace Update
open Spec Dispatch TreeFlow Fields

theorem guardCode : GuardCode := ⟨rfl, rfl, Dispatch.agree rfl⟩

variable {fixed : Bool} {c : Config} {cmp : Compare}
  {page v : Bytes} {lo hi : Nat}

private theorem readSlice (fixed : Bool) {tag : Nat} {items : List Data} (action : Data) (es : List Event)
    (image : Trace GetMir.body_19 [.tagged tag items] es (.page page))
    (slice : Slice page lo hi v) (bound : page.length < 2 ^ 64) :
    oldRead fixed (.tagged tag items) es page lo (hi - lo) action v := by
  refine ⟨image, ?_⟩
  have le : lo ≤ hi := slice.size ▸ Nat.le_add_right _ _
  have stop := Nat.add_sub_of_le le
  have endPos : lo + (hi - lo) ≤ page.length := by
    rw [stop]
    exact slice.bound
  have small := Nat.not_le.mpr (Nat.lt_of_le_of_lt endPos bound)
  have ok := And.intro (Nat.le_add_right lo (hi - lo)) endPos
  have call : ∀ id result,
      Event.call id [.bytes v] result =
      Event.call id [.bytes ((page.drop lo).take (lo + (hi - lo) - lo))] result := by
    intro id result
    rw [stop, slice.bytes]
  rw [call]
  cases fixed <;>
    exact .call rfl (.check rfl small
      (.check rfl ok (.call rfl (.done rfl rfl))))

private theorem returned (p : Page) (i : Nat)
    (slice : Slice page (LeafEdit.valueAt c page i)
      (LeafEdit.valueAt c page (i + 1)) v)
    (bound : page.length < 2 ^ 64) (typed : Point.typed fixed v) :
    Returned fixed c p page i v := by
  have le : v.length ≤ LeafEdit.valueAt c page (i + 1) := by
    rw [slice.size]
    exact Nat.le_add_left _ _
  have fits := Nat.lt_of_le_of_lt (Nat.le_trans le slice.bound) bound
  have full : Slice v 0 v.length v :=
    ⟨(Nat.zero_add _).symm, Nat.le_refl _,
      by rw [List.drop_zero, Nat.sub_zero, List.take_length]⟩
  refine ⟨slice, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Point.decode fixed v typed⟩
  · cases fixed <;> exact .jump rfl (.done rfl rfl)
  · exact readSlice fixed _ _
      (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl)))) full fits
  · cases fixed <;> exact .jump rfl (.done rfl rfl)
  · exact readSlice fixed _ _
      (.jump rfl (.call rfl (.jump rfl (.done rfl rfl)))) slice bound
  · cases fixed <;> exact .jump rfl (.done rfl rfl)
  · exact readSlice fixed _ _
      (.jump rfl (.call rfl (.jump rfl (.done rfl rfl)))) slice bound
  · cases fixed <;> exact .done rfl rfl
  · exact readSlice fixed _ _
      (.jump rfl (.call rfl (.jump rfl (.done rfl rfl)))) slice bound

private theorem valueSlice {xs : List Entry} {i : Nat} {k : Bytes}
    (fields : LeafFields c page xs) (found : xs[i]? = some (k, v)) :
    Slice page (LeafEdit.valueAt c page i) (LeafEdit.valueAt c page (i + 1)) v := by
  let ⟨hi, lookup⟩ := List.getElem?_eq_some_iff.mp found
  have vals : i < (xs.map Prod.snd).length := by rw [List.length_map]; exact hi
  have slice := fields.values.field i vals
  rw [List.getElem_map, lookup] at slice
  have cnt : LeafEdit.count page = xs.length := fields.header.count.read
  unfold LeafEdit.valueAt LeafEdit.keyAt
  rw [cnt]
  exact slice

private theorem encodedSize {i : Nat} (types : fixed = true → Point.Types fixed c)
    (slice : Slice page (LeafEdit.valueAt c page i)
      (LeafEdit.valueAt c page (i + 1)) v) : Point.typed fixed v := by
  intro yes
  subst fixed
  have len := slice.size
  have eight : c.valueWidth = some 8 := (types rfl).2
  unfold LeafEdit.valueAt at len
  rw [eight] at len
  cases i with
  | zero =>
    rw [LeafEdit.boundary, LeafEdit.boundary] at len
    exact (Nat.add_left_cancel len).symm
  | succ =>
    rw [LeafEdit.boundary, LeafEdit.boundary] at len
    rw [Nat.mul_succ, ← Nat.add_assoc] at len
    exact (Nat.add_left_cancel len).symm

theorem returnedAt {xs : List Entry} {i : Nat} {k : Bytes}
    (types : fixed = true → Point.Types fixed c)
    (p : Page) (fields : LeafFields c page xs) (found : xs[i]? = some (k, v)) :
    Returned fixed c p page i v := by
  have slice := valueSlice fields found
  exact returned p i slice fields.header.length (encodedSize types slice)

theorem oldReads (types : fixed = true → Point.Types fixed c) : OldReads fixed c cmp := by
  intro d s k v save root ids path
  induction path with
  | stop _ read fields _ slot backing =>
    let ⟨found, _, _⟩ := slot.2 v rfl
    exact ⟨_, _, _, .head _, read, backing v rfl, returnedAt types _ fields found⟩
  | step _ _ _ _ _ _ ih =>
    obtain ⟨p, image, i, visited, atPage, witness, value⟩ := ih
    exact ⟨p, image, i, .tail _ visited, atPage, witness, value⟩

end Update
