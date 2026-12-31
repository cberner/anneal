-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutResume
import MutNormalize

namespace MutCursor
open Spec
open Scan (Data ok absent present flag)

-- Arrange the ranges in the order consumed by flush_insert_run.
-- The empty tree supplies no accessor or freed page. Otherwise both
-- directions finish with prefix, pending run and suffix, in order.
inductive CopyPlan : Bool → Data → List Entry → Data →
    List Entry → List Event → Prop where
  | empty (desc : Bool) (xs : List Entry) : CopyPlan desc absent xs absent xs []
  | up (c : Config) (x : Scan.Focus) (page : Bytes) (left right xs : List Entry) :
    CopyPlan false (position x) (left ++ xs) (replaced (some x)) (left ++ xs ++ right)
      (accessor c x.tip.page page (left ++ right) ++
        [extend x.tip.page page (left ++ right) x.tip.pos x.tip.len true
          (left ++ xs) (left ++ xs ++ right)])
  | down (c : Config) (x : Scan.Focus) (page : Bytes) (left right xs : List Entry) :
    CopyPlan true (position x) xs (replaced (some x)) (left ++ xs ++ right)
      (accessor c x.tip.page page (left ++ right) ++
        [extend x.tip.page page (left ++ right) 0 x.tip.pos false xs (left ++ xs),
         extend x.tip.page page (left ++ right) x.tip.pos x.tip.len true
           (left ++ xs) (left ++ xs ++ right)])

inductive Bound : Bool → Data → Data → Gap Bytes → Prop where
  | up (k : Bytes) : Bound false absent (present (.vector k)) (.afterKey k)
  | down (e : Entry) (prev : Data) :
    Bound true (present (loanPair e)) prev (.before e.1)

theorem Anchored.plan {a i h} (anchor : Anchored a i h) (desc : Bool)
    (xs : List Entry) :
    CopyPlan desc h.pos (h.live desc xs).buffer (replaced h.focus)
      (h.gap xs).buffer (copies a.cfg h desc xs) := by
  have leaf := anchor.leaf
  unfold Local at leaf
  unfold Home.pos copies
  cases eq : h.focus with
  | none =>
    rw [eq] at leaf
    rw [leaf.2]
    change CopyPlan desc absent _ absent (([] ++ xs) ++ []) []
    rw [List.append_nil]
    cases desc <;> exact .empty _ xs
  | some x =>
    cases desc
    · exact .up a.cfg x h.page h.left h.right xs
    · exact .down a.cfg x h.page h.left h.right xs

theorem ResumeKey.bound {s q} (key : ResumeKey s q) :
    Bound s.descending (loaned (buffered s .right)) (keyCopy s.before.getLast?) q := by
  cases key with
  | front desc first =>
    rw [desc, first]
    exact .down _ _
  | back asc last =>
    rw [buffered, asc, last]
    exact .up _

theorem copy_first (e : Entry) :
    Run .copyFirst [.tag 118 [], loanPair e] (.vector e.1) [] [] :=
  fun _ => .done rfl

theorem poison (root : Data) : Body .poison (clean root absent) [] Scan.unit (lost root) [] :=
  fun _ => .done rfl

theorem prior_failure (root : Data) (reseek : Bool) :
    Body .flush (lost root) [flag reseek] prior.result (lost root) [] := by
  have failed : Run .check [.shared (lost root).cursor] prior.result [] [] :=
    fun _ => .done rfl
  exact fun rest => .call (failed rest) rfl (.done rfl)

end MutCursor
