-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsLastIndex

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {s : StateTb} {f : Inspect} {id n : Nat} {raw : Bytes}

abbrev testGap (f : Inspect) (s : StateTb) (id : Nat) (b : Bool) :=
  outer.atPc s 2 9 2 (f.gapSlots id (flag b) unset unset dead) f.clean

abbrev tested (f : Inspect) (s : StateTb) (id : Nat) (b : Bool) :=
  outer.atPc s 2 (if b then 10 else 11) 0 (f.gapSlots id unset unset unset dead) f.clean

theorem compareGap (f : Inspect) (s : StateTb) (id : Nat) (a : Fits f.d.pos) (b : Fits n) :
    Steps prog (f.counted s id n) (f.tested s id (decide (f.d.pos < n))) := by
  let mid := outer.atPc s 2 9 1 (f.gapSlots id unset (word f.d.pos) (word n) dead) f.clean
  have choose : ∀ yes, Steps prog (f.testGap s id yes) (f.tested s id yes) := by
    intro yes
    cases yes <;> exact Steps.one rfl
  refine Steps.move (t := mid) rfl (Steps.move ?_ (choose _))
  exact assignAt rfl rfl rfl rfl rfl rfl
    (Insert.compare (.inl rfl) rfl rfl (less a b)) rfl rfl rfl rfl rfl

theorem middle (f : Inspect) (s : StateTb) (id : Nat) :
    Steps prog (f.tested s id true) (f.refused s id) := by
  let mid := outer.atPc s 2 10 3 (f.post id (flag false) ++
    [Search.unit,unset,dead,dead,dead,unset,dead,dead,dead,unset] ++ tail29) f.clean
  refine Steps.thenDo (t := mid) ?_ ?_
  · exact Steps.move rfl (Steps.move rfl (Steps.one rfl))
  · exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

theorem append (f : Inspect) (s : StateTb) (id : Nat) :
    Steps prog (f.tested s id false) (f.more s id unset) :=
  Steps.move rfl (Steps.move rfl (Steps.one rfl))

/-- The multi-page guard rejects precisely positions below the count.
Only this path calls num_pairs a second time. -/
theorem lastOnly (access : Owner s id f.d.fmt raw n) (below : Below s.nextFrameId s.tbState.frames)
    (pos : Fits f.d.pos) (pg : Nat) (order : pageOrder pg ≤ 20) :
    ∃ u, Steps prog (f.received s id pg)
      (if 0 < pageOrder pg ∧ f.d.pos < n then f.refused u id
       else f.more u id (if 0 < pageOrder pg then unset else dead)) ∧ Stable s u := by
  have test := f.orderTest s id pg order
  cases Decidable.em (0 < pageOrder pg) with
  | inr no =>
    rw [decide_eq_false no] at test
    refine ⟨s,?_,.refl _⟩
    rw [ite_eq_right (show ¬ (0 < pageOrder pg ∧ f.d.pos < n) from fun h => no h.1),ite_eq_right no]
    exact test.thenDo (f.onePage s id pg)
  | inl big =>
    rw [decide_eq_true big] at test
    let ⟨u,ran,keep⟩ := countGap access below
    have small : Fits n := Nat.lt_of_le_of_lt access.page.header.fit (by decide)
    refine ⟨u,?_,keep⟩
    rw [ite_eq_left big]
    let path := test.thenDo ((f.prepareGap s id pg pos).thenDo
      (ran.thenDo (f.compareGap u id pos small)))
    cases Decidable.em (f.d.pos < n) with
    | inl before =>
      rw [decide_eq_true before] at path
      rw [ite_eq_left (show 0 < pageOrder pg ∧ f.d.pos < n from ⟨big,before⟩)]
      exact path.thenDo (f.middle u id)
    | inr after =>
      rw [decide_eq_false after] at path
      rw [ite_eq_right (show ¬ (0 < pageOrder pg ∧ f.d.pos < n) from fun h => after h.2)]
      exact path.thenDo (f.append u id)

end Insert.Inspect
