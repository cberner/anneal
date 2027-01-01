-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiRetireSpec
import MultiGroupLaws
import Init.Data.List.Lemmas

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

theorem unloadedLaw (n k) : unloaded n k := ⟨rfl, .done 32 rfl rfl⟩

private def frame (s : Regs) (n : Nat) (h : Data) (done : List Data) :=
  put (put (put (put (put (put s 1 (some (write n))) 4 (some (present h)))
    5 (some (Point.ok (present h)))) 17 (some h)) 18 (some (.vector done))) 39 (some pages)

private theorem expose {s : Regs} {n h done}
    (a : s 1 = some (write n)) (b : s 4 = some (present h))
    (c : s 5 = some (Point.ok (present h))) (d : s 17 = some h)
    (e : s 18 = some (.vector done)) (f : s 39 = some pages) :
    ∀ i, s i = frame s n h done i := by
  intro i
  unfold frame put
  split
  · subst i; exact f
  split
  · subst i; exact e
  split
  · subst i; exact d
  split
  · subst i; exact c
  split
  · subst i; exact b
  split
  · subst i; exact a
  rfl

-- Each back edge consumes one page and appends it to the vector.
-- At exhaustion the same vector moves to the returned value iterator.
private theorem loop (n m : Nat) (fits : m ≤ n) (h raw r sum p ps)
    (xs done : List Data) (all : done ++ xs = p :: ps)
    (s : Regs) (past : List TableApi.Event)
    (a : s 1 = some (write n)) (b : s 4 = some (present h))
    (c : s 5 = some (Point.ok (present h))) (d : s 17 = some h)
    (e : s 18 = some (.vector done)) (f : s 39 = some pages) :
    let es := collect done xs (finish h raw m (retiredCalls h raw r sum m))
    Written .groupRemoveAll (Point.ok (values (removed (p :: ps)) subtree m)) (write (n-m))
      ⟨[], List.reverseAux es past⟩ 23 s ⟨es.map TableApi.Event.result, past⟩ := by
  induction xs generalizing done s past with
  | nil =>
    rw [List.append_nil] at all
    subst done
    exact .same (expose a b c d e f) (.no 12 rfl (Nat.not_lt_of_ge fits)
      (.more 4 rfl (.more 2 rfl (.done 25 rfl rfl))))
  | cons x xs ih =>
    refine .same (expose a b c d e f) (.more 8 rfl ?_)
    have whole : (done ++ [x]) ++ xs = p :: ps := by
      rw [List.append_assoc]
      exact all
    exact ih _ whole _
      (event .deferPage [.vector done, x] unit :: readPage (present (Point.ok x)) :: past)
      rfl rfl rfl rfl rfl rfl

private theorem treeLaw {f} (n k h raw) (i : Image f (some 0)) (t sum p ps)
    (small : (i.rows .unbounded .unbounded).length < 2 ^ 64)
    (fits : (i.rows .unbounded .unbounded).length ≤ n) :
    RetireTree n k h raw i t sum p ps := by
  refine ⟨⟨rfl, .more 18 rfl ?_⟩, rfl, fun ds => valuesLaw _ i _ ds small⟩
  exact loop n _ fits h raw (TreeFlow.num t.root) sum p ps (p :: ps) [] rfl _
    (allPages f k h raw (TreeFlow.num t.root) sum
      (i.rows .unbounded .unbounded).length).reverse rfl rfl rfl rfl rfl rfl

theorem removeAll {f} (n k g bs raw xs) (group : Group f)
    (repr : Represents g bs xs group) (fits : xs.length ≤ n) :
    Removed n k g bs raw group := by
  cases group with
  | leaf key m small =>
    have room : m ≤ n := Nat.le_trans (Nat.le_of_eq repr.1) fits
    exact ⟨⟨rfl, .no 22 rfl (Nat.not_lt_of_ge room)
      (.more 4 rfl (.more 2 rfl (.done 25 rfl rfl)))⟩,
      rfl, fun ds => inlineLaw _ _ _ _ _ (Nat.zero_le _) small ds⟩
  | branch i t sum src small =>
    have len := congrArg List.length repr
    rw [List.length_map] at len
    rw [← len] at fits
    exact fun p ps => treeLaw _ _ _ _ _ _ _ p ps small fits

end TableProgress.Multi.Map
