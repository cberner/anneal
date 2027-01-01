-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiBuildSpec
import MultiGrow
import Init.Data.List.Lemmas

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

-- Only these locals survive the back edge. All other registers retain
-- their old values until overwritten by the next iteration.
private def alive (s : Regs) : List (Nat × Data) → Prop
  | [] => True
  | (i,x) :: xs => s i = some x ∧ alive s xs

private def overlay (s : Regs) : List (Nat × Data) → Regs
  | [] => s
  | (i,x) :: xs => put (overlay s xs) i (some x)

private theorem expose {s xs} (h : alive s xs) :
    ∀ i, s i = overlay s xs i := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons pair xs ih =>
    cases pair with
    | mk j x =>
      intro i
      rw [overlay]
      unfold put
      split
      · subst i; exact h.1
      exact ih h.2 _

private def live (add : Bool) (n m pos : Nat) (k : Data) (v : Bytes) :=
  let it := Data.fields [.word 0, .word m]
  if add then
    [(1, write n), (2, k), (8, .bytes v), (44, prior), (55, view), (59, .word pos),
     (60, .word 0), (104, buffer), (106, builder), (120, it)]
  else
    [(1, write (n+1)), (2, k), (20, prior), (30, view), (44, .word pos),
     (85, buffer), (93, builder), (108, it)]

private theorem loop (add : Bool) (n m pos : Nat) (k : Data) (v : Bytes)
    (fits : add = true → n + 1 < 2 ^ 64) (xs : List Bytes) (i : Nat)
    (s : Regs) (past : List TableApi.Event) (h : alive s (live add n m pos k v)) :
    let es := rebuild add m pos v i xs ++ closes k
    Written (if add then .groupInsertInner else .groupRemoveInner)
      (Point.ok (.word (if add then 0 else 1))) (write (if add then n+1 else n))
      ⟨[], List.reverseAux es past⟩ (if add then 63 else 55) s
      ⟨es.map TableApi.Event.result, past⟩ := by
  induction xs generalizing i s past with
  | nil =>
    cases add with
    | false =>
      exact .same (expose h) (.more 12 rfl (.no 30 rfl
        (Nat.not_lt_of_ge (Nat.succ_pos n)) (.done 10 rfl rfl)))
    | true =>
      by_cases eq : pos = m
      · simp only [rebuild, ite_true, ite_eq_left eq]
        exact .same (expose h) (.yes 5 rfl eq (.more 13 rfl (
          .no 28 rfl (Nat.not_le_of_gt (fits rfl)) (.done 9 rfl rfl))))
      · simp only [rebuild, ite_true, ite_eq_right eq]
        exact .same (expose h) (.no 5 rfl eq (.more 10 rfl (
          .no 28 rfl (Nat.not_le_of_gt (fits rfl)) (.done 9 rfl rfl))))
  | cons x xs ih =>
    let before := tick m (present (.word i)) :: past
    by_cases eq : i = pos
    · simp only [rebuild, ite_eq_left eq]
      cases add with
      | false =>
        refine .same (expose h) (.no 3 rfl (fun ne => ne eq) (.more 2 rfl ?_))
        exact ih (i+1) _ before ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
      | true =>
        refine .same (expose h) (.yes 3 rfl eq (.more 10 rfl ?_))
        exact ih (i+1) _ (List.reverseAux (copyEntry i x) (append v :: before))
          ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · simp only [rebuild, ite_eq_right eq]
      cases add with
      | false =>
        refine .same (expose h) (.yes 3 rfl eq (.more 7 rfl ?_))
        exact ih (i+1) _ (List.reverseAux (copyEntry i x) before)
          ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
      | true =>
        refine .same (expose h) (.no 3 rfl eq (.more 7 rfl ?_))
        exact ih (i+1) _ (List.reverseAux (copyEntry i x) before)
          ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem grows (n f) (k v : Key f) (raw pos len req cap) (xs : List Bytes)
    (fits : n + 1 < 2 ^ 64) (countOk : xs.length + 1 < 2 ^ 64)
    (bytesOk : len + (bytes f v).length < 2 ^ 64) (small : req < cap / 2) :
    Grow n k v raw pos len req cap xs := by
  unfold Grow
  dsimp only
  rw [List.append_assoc]
  cases f <;> refine ⟨⟨rfl, .more 6 rfl (.more 6 rfl (.more 8 rfl (.more 8 rfl (
      .same (arguments (n := n) rfl rfl rfl) (.same (focus (k := 8) rfl) (
      .no 15 rfl (Nat.not_le_of_gt countOk) (.no 5 rfl (Nat.not_le_of_gt bytesOk)
      (.no 5 rfl (Nat.not_le_of_gt bytesOk) (.no 6 rfl (of_decide_eq_false rfl)
      (.yes 2 rfl small (.more 6 rfl (.more 5 rfl ?_))))))))))))⟩, insertWrap ..⟩
  · exact loop true n xs.length pos (value false k) (bytes false v) (fun _ => fits) xs 0 _
      (makeBigger k v raw pos xs.length len req cap).reverse
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact loop true n xs.length pos (value true k) (bytes true v) (fun _ => fits) xs 0 _
      (makeBigger k v raw pos xs.length len req cap).reverse
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem shrinks (n f) (k v : Key f) (raw pos len req) (xs : List Bytes)
    (many : 1 < xs.length) (fits : (bytes f v).length ≤ len) :
    Shrink n k v raw pos len req xs := by
  have room := Nat.not_lt_of_ge (Nat.le_of_lt many)
  have size := Nat.not_lt_of_ge fits
  unfold Shrink
  dsimp only
  rw [List.append_assoc]
  cases f <;> refine ⟨⟨rfl, .more 7 rfl (.more 8 rfl ?_)⟩, removeWrap ..⟩
  all_goals refine .no 20 rfl (Nat.ne_of_gt many) ?_
  all_goals refine .same (arguments (n := n+1) rfl rfl rfl) ?_
  all_goals refine .no 6 rfl room ?_
  all_goals refine .no 2 rfl size ?_
  all_goals refine .no 7 rfl size ?_
  all_goals refine .more 1 rfl ?_
  all_goals refine .no 1 rfl room ?_
  all_goals refine .more 5 rfl ?_
  · exact loop false n xs.length pos (value false k) (bytes false v) (fun h => nomatch h)
      xs 0 _ (makeSmaller k v raw pos xs.length len req).reverse
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact loop false n xs.length pos (value true k) (bytes true v) (fun h => nomatch h)
      xs 0 _ (makeSmaller k v raw pos xs.length len req).reverse
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end TableProgress.Multi.Map
