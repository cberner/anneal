-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafActionSpec
import LeafSafety
import Init.Data.List.Lemmas

namespace TreeFlow.LeafCall
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

theorem slow (a : Source) (x : Slot) (kv : Entry) (falls : x.Falls a kv) :
    x.Slow a kv := by
  intro r es tail
  unfold Slot.test
  rw [List.append_assoc]
  apply denied a x falls.1 falls.2.1
  cases x with
  | mk i found right own =>
    cases found with
    | false =>
      exact .jump rfl (.trim [1, 2, 3, 4, 5, 6, 13, 19, 20] (tail))
    | true =>
      have different := falls.2.2 rfl
      exact .jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
        (.no rfl different (.jump rfl
        (.trim [1, 2, 3, 4, 5, 6, 13, 19, 20] (tail)))))))))

theorem copied (a : Source) (x : Slot) (kv : Entry) (q : Page) (buf : Bytes)
    (early : x.Early a) (denied' : ¬x.CanEdit a)
    (hit : x.found = true) (same : kv.2.length = a.v.length)
    (size : buf.length = a.page.length)
    (span : lo a x.i ≤ hi a x.i ∧ hi a x.i ≤ a.page.length ∧
      a.v.length = hi a x.i - lo a x.i) : x.copy a kv q buf := by
  unfold Slot.copy Slot.test
  dsimp only
  rw [List.append_assoc]
  apply denied a x early denied'
  cases x with
  | mk i found right own =>
    change found = true at hit
    cases hit
    have all : 0 ≤ buf.length ∧ buf.length ≤ buf.length ∧
        a.page.length = buf.length - 0 := ⟨Nat.zero_le _, Nat.le_refl _, size.symm⟩
    refine .jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
      (.yes rfl same (.call rfl (.jump rfl (.jump rfl (.call rfl
      (.jump rfl (.call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
      (.call rfl
      (.trim [1, 2, 5, 202, 211, 212, 217, 233] ?_))))))))))))))))))
    change Run _ _ 119 (Dispatch.pack [(1, helper a.c), (2, old a),
      (5, .bytes a.v), (202, num a.p), (211, .word (lo a i)),
      (212, .word (hi a i)), (217, writable q), (233, .page buf)]) _
    exact .call rfl (.copy rfl all (.call rfl (.check rfl ⟨span.1, span.2.1⟩
      (.copy rfl span (.call rfl (.jump rfl (.call rfl (.call rfl
      (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.done rfl rfl))))))))))))))

end TreeFlow.LeafCall

namespace TreeFlow.LeafCall
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

private theorem atEnd (a : Source) (found : Bool) (i : Nat) (r : Result)
    (es : List Event) (endPos : i = n a) (safe : Checked a)
    (yes : split a → On a i found true r 147 es)
    (no : ¬split a → On a i found true r 172 es) :
    On a i found true r 131 ([count a] ++ full a ++ es) := by
  have countOK := Nat.not_le_of_lt safe.1
  have total := Nat.lt_trans safe.2 (show 2 ^ 63 < 2 ^ 64 by decide)
  have bytesOK := Nat.not_le_of_lt total
  have keyOK := Nat.not_le_of_lt
    (Nat.lt_of_le_of_lt (Nat.le_add_right (payload a + a.k.length) a.v.length) total)
  refine .jump rfl (.call rfl (.yes rfl endPos (.call rfl (.check rfl countOK
    (.call rfl (.call rfl (.jump rfl (.check rfl keyOK (.jump rfl
    (.check rfl bytesOK (.call rfl (.call rfl (.call rfl
    (.call rfl ?_))))))))))))))
  by_cases required : 1 < n a + 1 ∧
    (a.c.pageSize < keyStart a.c (n a + 1) + bytes a ∨ 65535 < n a + 1)
  · exact .yes rfl required (.trim [1, 2, 3, 4, 5, 6, 13, 19, 20] (yes required))
  exact .no rfl required (.jump rfl
    (.trim [1, 2, 3, 4, 5, 6, 13, 19, 20] (no required)))

theorem build (a : Source) (x : Slot) (kv : Entry) (falls : x.Falls a kv)
    (safe : Checked a) (again : ¬x.Append a) : x.Build a kv := by
  intro r es tail
  unfold Slot.checkedAll
  rw [List.append_assoc]
  apply slow a x kv falls
  cases x with
  | mk i found right own =>
    cases right with
    | false =>
      exact .jump rfl (.trim [1, 2, 3, 4, 5, 6, 13, 19, 20] (tail))
    | true =>
      change On a i found true r 131
        (([count a] ++ if i = n a then full a else []) ++ es)
      by_cases pos : i = n a
      · rw [ite_eq_left pos]
        exact atEnd a found i r es pos safe
          (fun h => False.elim (again ⟨rfl, pos, h⟩)) (fun _ => tail)
      rw [ite_eq_right pos]
      exact .jump rfl (.call rfl (.no rfl pos (.jump rfl
        (.trim [1, 2, 3, 4, 5, 6, 13, 19, 20] (tail)))))

theorem append (a : Source) (x : Slot) (kv : Entry) (q : Page) (page sep : Bytes)
    (falls : x.Falls a kv) (safe : Checked a) (yes : x.Append a) :
    x.append a kv q page sep := by
  unfold Slot.append Slot.checkedAll
  rw [List.append_assoc]
  apply slow a x kv falls
  cases x with
  | mk i found right own =>
    let ⟨rightmost, pos, required⟩ := yes
    change right = true at rightmost
    cases rightmost
    unfold Slot.checked
    dsimp only
    rw [ite_eq_left pos]
    refine atEnd a found i _ _ pos safe (fun _ => ?_) (fun h => False.elim (h required))
    refine .call rfl (.call rfl (.call rfl (.jump rfl (.call rfl (.call rfl
      (.call rfl (.call rfl (.call rfl (.jump rfl (.jump rfl (.call rfl
      (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl
      (.call rfl (.call rfl
      (.trim [2, 3, 297, 323, 333, 339, 894] ?_))))))))))))))))))))
    change Run _ _ 169 (Dispatch.pack [(2, old a), (3, .word a.sum.toNat),
      (297, .bytes sep), (323, num q), (333, guard 0),
      (339, num a.p), (894, .word 1)]) _
    exact .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.done rfl rfl)))))

end TreeFlow.LeafCall

namespace TreeFlow.LeafCall
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

theorem hitLaw (pages : PageLog.Law) : HitLaw := by
  intro a d s l r k v own right h x
  have facts := safe pages h
  have index : l.length < n a := by
    rw [facts.2.2.1, List.length_append, List.length_cons]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have early : x.Early a :=
    ⟨facts.2.1.header.kind, fun eq => nomatch eq⟩
  let ⟨atPos, len⟩ := entry facts.2.1 atIndex
  refine ⟨facts, index, atPos, ?_, ?_⟩
  · intro ok
    have space := (LeafEdit.space_law.1 a.c _ _ _ l r k v a.v
      h.valid h.saved).mp ok.2
    rw [h.extent.1] at space
    exact fastEntry pages h _ early ok rfl _
      ⟨h.node, h.input.2.1, space⟩ (k := k) (r := r) rfl
  intro denied
  constructor
  · intro eq q buf grant
    let ⟨alloc, size⟩ := grant
    have equal := alloc.2.extent.symm.trans (size.trans h.extent.1)
    refine ⟨copied a x _ q buf early denied rfl eq size ?_,
      verified pages h.support h.free h.present
        ⟨⟨.inl alloc.1, alloc.2.valid, equal, h.node, eq.symm⟩, trivial⟩⟩
    have pos := facts.2.1.values.field l.length
      (by rw [List.length_map, ← facts.2.2.1]; exact index)
    have bound := pos.bound
    rw [lo, hi, lo]
    change LeafEdit.valueAt a.c a.page l.length ≤ _ ∧ _
    have top : LeafEdit.valueAt a.c a.page (l.length + 1) ≤ a.page.length := by
      unfold LeafEdit.valueAt LeafEdit.keyAt
      rw [show LeafEdit.count a.page = _ from facts.2.2.1]
      exact bound
    rw [len, Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right _ _, len ▸ top, eq.symm⟩
  · intro different
    exact build a x (k, v) ⟨early, denied, fun _ => different⟩ facts.1
      (fun h => Nat.ne_of_lt index h.2.1)

end TreeFlow.LeafCall

namespace TreeFlow.LeafCall
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

theorem oversized (a : Source) (q : Page) (page : Bytes) (kv : Entry)
    (k : Bytes) (i : Nat) (right : Bool)
    (tag : a.page.head? = some 1) (big : large a) :
    fork a q page kv k i right := by
  unfold fork
  dsimp only
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  refine beginLeaf tag ?_
  refine .call rfl (.call rfl (.yes rfl big (.call rfl (.call rfl (.call rfl
    (.call rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (.call rfl
    (.call rfl (.call rfl (.call rfl (.call rfl (.jump rfl (.call rfl
    (.trim [2, 3, 4, 13, 19, 50, 60] ?_))))))))))))))))))
  change Run _ _ 32 (Dispatch.pack [(2, old a), (3, .word a.sum.toNat),
    (4, .bytes a.k), (13, rd a), (19, .word i), (50, num q), (60, guard 0)]) _
  by_cases zero : i = 0
  · rw [ite_eq_left zero, decide_eq_true zero]
    exact .yes rfl zero (.call rfl (.jump rfl (.call rfl (.call rfl (.jump rfl
      (.call rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.done rfl rfl))))))))))))
  · rw [ite_eq_right zero, decide_eq_false zero]
    exact .no rfl zero (.call rfl (.call rfl (.call rfl (.jump rfl (.call rfl
      (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl
      (.done rfl rfl)))))))))))

end TreeFlow.LeafCall

namespace TreeFlow.LeafCall
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

private theorem lastExists (xs : List Entry) (ne : xs ≠ []) :
    ∃ kv, xs.getLast? = some kv := by
  induction xs with
  | nil => exact False.elim (ne rfl)
  | cons kv xs ih =>
    cases xs with
    | nil => exact ⟨kv, rfl⟩
    | cons x xs => exact ih (fun h => nomatch h)

theorem missLaw (pages : PageLog.Law) : MissLaw := by
  intro a d s l r own right h gap x
  have facts := safe pages h
  have size := facts.2.2.1
  have tag := facts.2.1.header.kind
  have pos : l.length ≤ n a := by
    rw [size, List.length_append]
    exact Nat.le_add_right _ _
  refine ⟨facts, pos, ?_, ?_⟩
  · intro large
    let ⟨kv, eq⟩ := List.length_eq_one_iff.mp (size.symm.trans large.1)
    exact ⟨kv, eq, fun _ _ _ alloc =>
      ⟨fresh pages h alloc, oversized _ _ _ _ _ _ _ tag large⟩⟩
  intro usual
  have early : x.Early a := ⟨tag, fun _ => usual⟩
  constructor
  · intro ok
    let ⟨space, tail⟩ := (LeafEdit.space_law.2 a.c _ _ _ l r a.k a.v
      h.valid h.saved).mp ok.2
    rw [h.extent.1] at space
    exact fastEntry pages h _ early ok rfl _
      ⟨h.node, gap, h.input.1, h.input.2.1, space, tail⟩ (k := a.k) (r := r) rfl
  intro blocked
  have falls (kv : Entry) : x.Falls a kv :=
    ⟨early, blocked, fun h => nomatch h⟩
  refine ⟨?_, build a x miss (falls _) facts.1⟩
  intro atEnd
  have eq : l.length = (l ++ r).length := atEnd.2.1.trans size
  rw [List.length_append] at eq
  have empty : r = [] := List.eq_nil_of_length_eq_zero
    (Nat.add_left_cancel (eq.symm.trans (Nat.add_zero _).symm))
  let ⟨kv, last⟩ := lastExists _ h.valid.1
  exact ⟨empty, kv, last, fun _ _ _ alloc =>
    ⟨fresh pages h alloc, append a x kv _ _ _ (falls _) facts.1 atEnd⟩⟩

theorem law (pages : PageLog.Law) : Law := ⟨missLaw pages, hitLaw pages⟩

end TreeFlow.LeafCall
