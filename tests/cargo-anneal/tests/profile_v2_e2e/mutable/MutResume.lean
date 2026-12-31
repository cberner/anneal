-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutFlushSpec
import MutBatch

namespace MutCursor
open Spec TreeFlow SpliceRun

variable {s : InsertRun.State} {a : Profile} {i j : Image} {h : Home}
variable {desc : Bool} {xs : List Entry} {q : Gap Bytes}

theorem ends (s : InsertRun.State) : Ends s := by
  intro tb
  have seen := InsertRun.peeks tb s
  refine ⟨seen, ?_, ?_⟩
  · rw [seen.2.1, buffered]
    cases s.descending <;> rfl
  · rw [seen.1, buffered]
    cases s.descending <;> rfl

theorem Pending.key (p : Pending a i h desc xs) :
    ∃ q, ResumeKey (h.live desc xs) q := by
  cases desc
  · have last := List.getLast?_eq_some_getLast p.nonempty
    refine ⟨.afterKey (xs.getLast p.nonempty).1, .back (e := xs.getLast p.nonempty) rfl ?_⟩
    change (h.earlier ++ (h.left ++ xs)).getLast? = _
    rw [List.getLast?_append, List.getLast?_append, last]
    rfl
  · cases xs with
    | nil => exact False.elim (p.nonempty rfl)
    | cons e rest => exact ⟨.before e.1, .front (e := e) rfl rfl⟩

theorem ResumeKey.target (key : ResumeKey s q) (tb : Bool) :
    InsertRun.Resume.target (InsertRun.program tb) s.repr = some q := by
  unfold InsertRun.Resume.target
  rw [((ends s) tb).2.1]
  cases key with
  | front _ first => rw [first]; rfl
  | back asc last =>
    have noneHere : buffered s .right = none := by rw [buffered, asc]; rfl
    rw [noneHere]
    unfold InsertRun.State.repr
    rw [last]
    rfl

theorem Pending.target {b d} (p : Pending a i h desc xs)
    (s : Supply a i h xs b d) (result : Spliced a i j h desc xs b d)
    (key : ResumeKey (h.live desc xs) q) : ResumeAt a j (h.live desc xs) q := by
  have sorted : ordered a.cfg (h.gap xs).result := by
    rw [InsertRun.Resume.rows desc]
    exact p.sorted
  have legal : ∀ e, e ∈ (h.gap xs).run → Grow.Key a.cfg e.1 := by
    intro e mem
    rw [← s.config]
    apply s.input.legal
    rw [s.entries]
    exact List.mem_append_left _ (List.mem_append_right _ mem)
  obtain ⟨r, same, _, cut⟩ := InsertRun.Resume.choose true desc a.order
    sorted p.nonempty legal
  have eq := Option.some.inj (same.symm.trans (key.target true))
  cases eq
  exact ⟨key, key.target, cut, result.2.2.2.2.2.2.2.2.1⟩

end MutCursor
