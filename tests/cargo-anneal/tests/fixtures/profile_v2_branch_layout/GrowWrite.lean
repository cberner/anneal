-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrowSpec
import RootWrites
import FlowFields

namespace TreeFlow.Grow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

def restart (before : Data) (c : Config) (r : Result) (n : Nat) :=
  pack [(1, helper c), (12, r.arg), (35, .word n), (1000, before)]

theorem keep (c : Config) (x : Child) (g : Data) (before : Data) (old : Option Data) (n : Nat) :
    let r : Result := ⟨x, none, g, old⟩
    PathTo (present (header x.1 x.2.toNat n)) r.saved g 17 (restart before c r n)
      [setRoot x.1 x.2.toNat n] := by
  exact .jump rfl (.call rfl (.jump rfl (.jump rfl
    (.jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))))

theorem split (c : Config) (x y : Child) (k : Bytes) (g : Data)
    (before : Data) (old : Option Data) (n : Nat) (q : Page) :
    let r : Result := ⟨x, some (k, y), g, old⟩
    PathTo (present (header q 999 n)) r.saved g 17 (restart before c r n)
      ([Event.call Site.keyWidth [] (width c.keyWidth), Branch.create c 2,
        pushChild x, pushKey Site.pushBorrowed k, pushChild y] ++ Branch.build q ++
        [setRoot q 999 n]) := by
  exact .jump rfl (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.call rfl (.jump rfl (.jump rfl (.call rfl (.call rfl (.jump rfl
    (.jump rfl (.jump rfl (.jump rfl
    (.jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))))))))))))))))

theorem length (a : Source) (r : Result)
    (h : r.old = none → a.n + 1 < 2 ^ 64) {out : Data} {es : List Event}
    (done : PathTo out r.saved r.inserted 17
      (restart (present (header a.p a.sum.toNat a.n)) a.c r (r.length a.n)) es) :
    Write a.c a.k a.v (present (header a.p a.sum.toNat a.n))
      out r.saved r.inserted (start a r ++ es) := by
  refine .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl
    (.jump rfl (.jump rfl (.trim [1, 11, 12, 1000] ?_))))))))
  change PathTo _ _ _ 60 (pack [(1, helper a.c), (11, .word a.n),
    (12, r.arg), (1000, present (header a.p a.sum.toNat a.n))]) es
  cases r with
  | mk x sibling g old =>
    cases old with
    | none =>
      have add := Nat.not_le_of_lt (h rfl)
      exact .jump rfl (.jump rfl (.check rfl add (.jump rfl
        (.trim [1, 12, 35, 1000] (done)))))
    | some prev =>
      exact .jump rfl (.jump rfl (.jump rfl (.trim [1, 12, 35, 1000] (done))))

theorem nextRoot (a : Source) (r : Result) (q : Page)
    (h : r.old = none → a.n + 1 < 2 ^ 64) : next a r q := by
  cases r with
  | mk x sibling g old =>
    cases sibling with
    | none => exact length a _ h (keep _ _ _ _ _ _)
    | some y =>
      cases y with
      | mk k y => exact length a _ h (split _ _ _ _ _ _ _ _ _)

end TreeFlow.Grow

namespace TreeFlow.Grow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

theorem empty (c : Config) (q : Page) (k v page : Bytes) :
    first c q k v page := by
  exact .jump rfl (.call rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.jump rfl (.jump rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.call rfl (.call rfl (.jump rfl (.call rfl (.call rfl
    (.jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩))))))))))))))))))

end TreeFlow.Grow

namespace TreeFlow.Grow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget

variable {c : Config} {d : Directory} {s : Store} {q : Page}
  {k v old page : Bytes}

theorem width {w : Option Nat} (valid : LeafEdit.accepts w k) : Width w [k] := by
  intro x h
  rw [List.mem_singleton.mp h]
  exact valid

theorem ready (support : Supported c) (ok : Input c k v)
    (allocation : Storage c d q old (leafSize c [(k, v)])) :
    Ready c d q (.buildLeaf old [(k, v)]) := by
  have bound : Pairs [(k, v)] := by
    intro x h
    rw [List.mem_singleton.mp h]
    exact Nat.le_trans ok.2.2.2 (by decide)
  exact ⟨allocation.1, allocation.2, (fun h => nomatch h),
    (show 1 ≤ 65535 by decide),
    List.Pairwise.cons (fun _ h => nomatch h) .nil, width ok.1, width ok.2.1,
    BuilderLimit.limits.1 c _ support.1 bound (.inl rfl)⟩

theorem located (fields : Fields.LeafFields c page [(k, v)]) :
    Located c page k v := by
  have start := fields.keys.locate 1 (Nat.le_refl 1)
  change Fields.valueStart c page 1 = keyStart c 1 + (k ++ []).length at start
  rw [List.append_nil] at start
  have stop := fields.values.dataBound
  change Fields.valueStart c page 1 + (v ++ []).length ≤ _ at stop
  rw [List.append_nil, start] at stop
  exact ⟨fields, start, stop⟩

theorem firstLaw (pages : PageLog.Law) : FirstLaw := by
  intro c d s q old k v support free base ok alloc
  have new := verified pages support free base
    (rs := [singleton q old k v]) ⟨ready support ok alloc, trivial⟩
  refine ⟨new, ?_, empty c q k v _⟩
  let ⟨_, _, db, done, present, disjoint, _⟩ := new
  change some (PageLog.put s q (some (written c old k v))) = some db at done
  cases done
  exact located (leafFields pages support disjoint present (p := q)
    (here _ _ _) (here _ _ _))

theorem forkLaw (pages : PageLog.Law) : ForkLaw := by
  intro c d s x k y q old support free base left key right b alloc
  have fit : Parts.Fits c b := by
    refine ⟨rfl, (show 1 ≤ 65535 by decide), ?_, width key.1, ?_⟩
    · intro z h
      cases List.mem_cons.mp h with
      | inl eq => exact eq.symm ▸ left
      | inr tail => exact (List.mem_singleton.mp tail).symm ▸ right
    · intro u h
      rw [List.mem_singleton.mp h]
      exact key.2
  exact ⟨fit, verified pages support free base
    ⟨Finish.ready support fit (fun h => nomatch h) alloc
      (fun more => False.elim (Nat.lt_irrefl 1 more)), trivial⟩⟩

theorem law (pages : PageLog.Law) : Law :=
  ⟨firstLaw pages, forkLaw pages, nextRoot⟩

end TreeFlow.Grow
