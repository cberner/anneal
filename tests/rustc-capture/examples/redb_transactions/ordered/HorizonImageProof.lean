-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HorizonImageClient

namespace MVCC.HorizonImage
open Reclaim HorizonFrames

theorem successor {M p id} {i : Option (Input M)} {t}
    (input : Advance p id i) (path : Next p id t) : AdvancedBy p id i t := by
  cases id with
  | none =>
    cases i <;> cases t <;> try contradiction
    trivial
  | some n =>
    cases i <;> cases t <;> try contradiction
    cases p <;> exact (HorizonDevice.law.advance _ n).bound _ _ input _ path

theorem law : Law := by
  intro w p
  obtain ⟨i, begin⟩ := source w p
  obtain ⟨a, add⟩ := incremented p (picked w p)
  exact ⟨⟨⟨i, a⟩, begin, add⟩, fun _ _ h t path =>
    ⟨returned h.1 path.1, successor h.2 path.2, path, (HorizonFrames.law w p).2 t path⟩⟩

namespace Client
open HorizonFrames.Client (held)

theorem bound (M) (q : Query M) (h : Entered held (.deferred 11) q) :
    ∃ i, q.add = some i ∧ (i.view.read i.input.after).locals 0 = .number 6 ∧
      ∃ p a b, q.calls = .deferred p a b ∧
        (p.view.read p.input.after).locals 0 = .option (some 5) ∧
        (a.view.read a.input.after).locals 0 = .option (some 4) ∧
        (b.view.read b.input.after).locals 0 = .option (some 4) := by
  obtain ⟨t, run⟩ := (HorizonFrames.law held (.deferred 11)).1
  have done := law _ _ |>.2 _ q h t run
  have add := done.add
  have read := done.read
  cases eq : q.add <;> rw [eq] at add
  · cases add
  case some i =>
    cases step : t.add <;> rw [step] at add
    · cases add
    refine ⟨i, rfl, add.result, ?_⟩
    cases calls : q.calls <;> cases src : t.source <;> rw [calls, src] at read <;>
      try contradiction
    exact ⟨_, _, _, rfl, read.1.result.1, read.2.1.result.1, read.2.2.result.1⟩

end Client
end MVCC.HorizonImage
