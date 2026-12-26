-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterLive

namespace TbTrace
open Trusted.MirAst Trusted.MirSemantics

-- The insertion frame has 483 slots. Comparing the lists directly can
-- exhaust Lean's recursion limit. Grouping four slots at a time bounds
-- the depth and avoids reducing the same prefix for each comparison.
private def quartets {α : Type} : List α → List (List α)
  | a :: b :: c :: d :: xs => [a, b, c, d] :: quartets xs
  | xs => [xs]

private theorem flattenQuartets {α : Type} (xs : List α) :
    (quartets xs).flatten = xs := by
  induction xs using quartets.induct with
  | case1 a b c d xs ih =>
    rw [quartets, List.flatten_cons, ih]
    rfl
  | case2 xs h =>
    rw [quartets.eq_2 xs h, List.flatten_cons, List.flatten_nil, List.append_nil]

-- The empty append gives the two sides different heads so rfl compares
-- the groups before trying the original lists as arguments to quartets.
theorem grid {α : Type} {xs ys : List α}
    (h : quartets xs = quartets ys ++ []) : xs = ys := by
  rw [List.append_nil] at h
  rw [← flattenQuartets xs, h, flattenQuartets]

-- Pure scalar steps repeatedly clear an already empty tag. Keep the
-- other tags shared when chaining the individual instructions.
theorem skipNone {ts us : TbTrace.Tags} {i : Nat}
    (noneAt : Trusted.MirSemantics.getElem? ts i = some .none)
    (eq : ts = us) : ts.set i .none = us :=
  (TbTrace.unchanged noneAt).trans eq

private theorem retireAppend {ls : Slots} {s z : StateTb}
    (done : tbRetireSlots s ls = .ok z) (rs : Slots) :
    tbRetireSlots s (ls ++ rs) = tbRetireSlots z rs := by
  induction ls generalizing s with
  | nil =>
    rw [tbRetireSlots] at done
    cases done
    rfl
  | cons l ls ih =>
    simp only [List.cons_append, tbRetireSlots] at done ⊢
    cases eq : deallocateLocalTb s l with
    | error e => rw [eq] at done; cases done
    | ok s' =>
      rw [eq] at done
      exact ih done

theorem partClean {z : StateTb} {ls : Slots} (n : Nat)
    (head : tbRetireSlots z (ls.take n) = .ok z)
    (rest : tbRetireSlots z (ls.drop n) = .ok z) :
    tbRetireSlots z ls = .ok z := by
  have eq := retireAppend head (ls.drop n)
  rw [List.take_append_drop, rest] at eq
  exact eq

end TbTrace
