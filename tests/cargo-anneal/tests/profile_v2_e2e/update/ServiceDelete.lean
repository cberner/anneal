-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ServiceDeleteSpec
import UpdateProbe
import LeafEraseProofs

namespace Update.Service
open Spec Dispatch TreeFlow PageLog TreeEdit TreeFlow.Grow TreeFlow.Repair
open TreeFlow.RemovePath BuilderBudget Direct.Cuts
open TreeFlow.Rebuild (Grant)

variable {cmp : Compare} {pick : Separator} {c : Config} {d e : Directory}
  {s : Store} {b : Parts} {w : Parent} {p : Page} {k : Bytes}

private theorem sized {next} (run : finish c e b next) :
    ∃ f, Size.Allowed c e b f ∧ next f := by
  cases run with
  | inl only =>
    obtain ⟨_, x, one, more⟩ := only
    exact ⟨.child x, one, more⟩
  | inr group =>
    obtain ⟨keys, run⟩ := group
    cases run with
    | inl short => exact ⟨.short, ⟨keys, short.1⟩, short.2⟩
    | inr full =>
      obtain ⟨enough, g, room, more⟩ := full
      exact ⟨.full g, ⟨keys, Nat.le_of_not_lt enough, room⟩, more⟩

private theorem packedBranch {next} (run : packBranch c e b next) :
    ∃ gs, Buffers.Branch c e b gs ∧ next gs := by
  cases run with
  | inl split =>
    obtain ⟨big, g, first, h, second, more⟩ := split
    exact ⟨.two g h, ⟨big, first, second⟩, more⟩
  | inr one =>
    obtain ⟨small, g, room, more⟩ := one
    exact ⟨.one g, ⟨small, room⟩, more⟩

private theorem packedLeaf {next xs} (run : packLeaf pick c e xs next) :
    ∃ gs key, Buffers.Leaf pick c e xs key gs ∧ next gs key := by
  cases run with
  | inl split =>
    obtain ⟨big, g, first, h, second, key, ok, sep, more⟩ := split
    exact ⟨.two g h, key, ⟨big, first, second, ok, sep⟩, more⟩
  | inr one =>
    obtain ⟨small, g, room, more⟩ := one
    exact ⟨.one g, [], ⟨small, room⟩, more⟩

private theorem packed {next group} (run : inner w d s e group next) :
    ∃ a, Read.Allowed pick w p d s e group.reply a ∧ next a := by
  obtain ⟨page, ps, ks, loc, image, keys, call⟩ := run
  obtain ⟨gs, ok, last⟩ := packedBranch call
  obtain ⟨f, size, more⟩ := sized last
  exact ⟨.inner page ps ks group gs f, ⟨rfl, loc, image, keys, ok, size⟩, more⟩

theorem parentCase {next r} (run : unwind pick w p d s e next r) :
    ∃ a, Read.Allowed pick w p d s e r a ∧ next a := by
  cases r with
  | tree q =>
    obtain ⟨own, g, room, more⟩ := run
    exact ⟨.redirect q own g, ⟨rfl, room⟩, more⟩
  | empty =>
    obtain ⟨f, size, more⟩ := sized (c := w.c) (e := e) (b := w.without)
      (next := fun f => next (.drop f)) run
    exact ⟨.drop f, ⟨rfl, size⟩, more⟩
  | branch b => exact packed (group := .branch b) run
  | child x => exact packed (group := .child x) run
  | leaf j =>
    obtain ⟨page, ys, loc, image, call⟩ := run
    cases call with
    | inl spare =>
      obtain ⟨big, buf, room, last⟩ := spare
      obtain ⟨f, size, more⟩ := sized last
      exact ⟨.spare j page ys buf f, ⟨rfl, loc, image, big, room, size⟩, more⟩
    | inr merge =>
      obtain ⟨small, pairs, other, ordered, join⟩ := merge
      obtain ⟨gs, key, ok, last⟩ := packedLeaf join
      obtain ⟨f, size, more⟩ := sized last
      exact ⟨.merge j page ys gs key f,
        ⟨rfl, loc, image, small, pairs, other, ordered, ok, size⟩, more⟩

theorem Deletion.decode {j u} (order : KeyOrder c cmp) (live : Present c s d)
    (run : Deletion cmp pick d s c k j u) :
    j.a.c = c ∧ j.single = true ∧ j.allow = true ∧ Sampled c cmp k true u.t ∧
    ∃ w : Direct.Cuts.Path, w.Allowed pick j d s ∧ w.up j = u := by
  induction run with
  | hit p page xs i q own buf atPage read slot room =>
    obtain ⟨layout, sorted⟩ := fields live atPage read
    obtain ⟨idx, found, path, _⟩ :=
      (Point.routing false order).1 page xs layout sorted k
    obtain ⟨_, visits, _⟩ := path.2.2.1
    have test := slot
    unfold probe at test
    rw [layout.header.count.read] at test
    obtain ⟨rfl, rfl⟩ :=
      Prod.mk.inj (Option.some.inj ((Point.checkedSample visits).symm.trans test))
    have lt := (List.getElem?_eq_some_iff.mp (path.1.2.1.mp rfl)).1
    rw [List.length_map] at lt
    exact ⟨rfl, rfl, rfl, slot, .leaf,
      ⟨atPage, read, (by intro bad; cases bad), LeafErase.legal_single lt,
        fun _ => ⟨_, rfl⟩, room⟩, rfl⟩
  | rise w cfg read slot _ step call ih =>
    obtain ⟨eq, single, allow, sampled, path, ok, up⟩ := ih
    obtain ⟨a, available, out⟩ := parentCase call
    refine ⟨eq, single, allow, ⟨slot, sampled⟩, .branch w a path, ?_, ?_⟩
    · unfold Direct.Cuts.Path.Allowed
      rw [up]
      exact ⟨cfg.trans eq.symm, read, ok, available⟩
    · unfold Direct.Cuts.Path.up
      rw [up]
      dsimp only
      rw [out]

theorem collapse.grant {r next} (fallback : Grant) (run : collapse c e r next) :
    ∃ g, Space c e g r ∧ next (install g r).1 (install g r).2 := by
  cases r with
  | empty | child | tree => exact ⟨fallback, trivial, run⟩
  | leaf j =>
    obtain ⟨buf, room, more⟩ := run
    exact ⟨⟨j.a.q, buf⟩, ⟨rfl, room⟩, more⟩
  | branch b =>
    obtain ⟨g, room, more⟩ := run
    exact ⟨g, room, more⟩

end Update.Service
