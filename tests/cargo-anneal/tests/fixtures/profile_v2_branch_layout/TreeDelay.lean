-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeleteLeaves

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.Repair TreeFlow.RemovePath
open TreeFlow.Cascade (Protect)

variable {pick : Separator} {c : Config} {d e : Directory} {s : Store}
  {h : Nat} {pins ids ps : List Page} {t : Driver.Search} {hs : List Driver.Hop}
  {rs ts : List Request} {j : Job} {r u : Reply} {w : Parent}
  {p q : Page} {xs : List Entry}

theorem togetherAtLeaf (j : Job) : j.immediate ++ j.pending = j.requests := by
  unfold Job.immediate Job.pending
  cases delay : j.delayed with
  | false => exact List.append_nil _
  | true =>
    unfold Job.requests Cut.requests
    rw [ite_eq_left (delayedReply delay).2, (Bool.and_eq_true_iff.mp delay).1]
    rfl

theorem protectAtDrop (ok : Checked j d s t hs r rs ids) :
    Protect d (rs ++ j.pending) ids := by
  intro q node loc off
  apply SpliceRun.untouched (ok.1.2.1 q node loc off)
  unfold Job.pending
  cases delay : j.delayed with
  | false => exact fun _ m => nomatch m
  | true =>
    have inside := (retained ok.2.2.1 delay ok.2.1).2.1
    intro req mem
    rw [List.eq_of_mem_singleton mem]
    exact fun eq => off (eq.symm ▸ inside)

private theorem pageCases (p q : Page) : p = q ∨ p ≠ q := by
  by_cases same : p.region = q.region ∧ p.index = q.index ∧ p.order = q.order
  · cases p
    cases q
    dsimp only at same
    exact .inl (by rw [same.1, same.2.1, same.2.2])
  · exact .inr (fun eq => same (by rw [eq]; exact ⟨rfl, rfl, rfl⟩))

-- The only parent operation allowed while the value is borrowed is
-- a redirect. A page reserved for a copy is disjoint from the old leaf,
-- so the same grant works after the leaf's in-place erase.
theorem Apply.atDrop (action : Apply pick w p d s (final d rs) r u ts ps)
    (ok : Checked j d s t hs r rs ids) :
    Apply pick w p d s (final d (rs ++ j.pending)) r u ts ps := by
  unfold Job.pending
  cases delay : j.delayed with
  | false =>
    rw [ite_eq_right (by decide : ¬false = true), List.append_nil]
    exact action
  | true =>
    obtain ⟨⟨q, rfl⟩, _, same⟩ := retained ok.2.2.1 delay ok.2.1
    have loc := (SpliceRun.preserved same).trans ok.2.2.1.whereAt
    rw [SpliceRun.finalApp]
    cases action with
    | inner _ _ _ _ _ _ act => cases act
    | simple act =>
      cases act with
      | redirect q g own space =>
        refine .simple (.redirect q g own ?_)
        intro copy
        have storage := space copy
        refine ⟨?_, storage.2⟩
        intro x node atX
        cases pageCases x j.a.p with
        | inl eq => exact eq.symm ▸ storage.1 _ _ loc
        | inr ne => exact storage.1 _ _ ((away _ _ ne).symm.trans atX)

private theorem sameAt (same : d p = e p) : final d ts p = final e ts p := by
  induction ts generalizing d e with
  | nil => exact same
  | cons a ts ih =>
    apply ih
    unfold PageLog.advance put
    rw [same]

-- Each parent write leaves the guarded page alone. Reorder the erase
-- pointwise so the structural induction can use the updated child,
-- while the execution still waits for the guard to drop.
private theorem commute (off : Untouched ts p) (req : Request)
    (target : req.target = p) (q : Page) :
    final d ((rs ++ ts) ++ [req]) q = final d ((rs ++ [req]) ++ ts) q := by
  rw [SpliceRun.finalApp, SpliceRun.finalApp, SpliceRun.finalApp,
    SpliceRun.finalApp]
  cases pageCases q p with
  | inl eq =>
    subst q
    rw [SpliceRun.preserved off]
    change PageLog.advance _ req p = PageLog.advance _ req p
    rw [PageLog.advance, PageLog.advance, target, here, here]
  | inr ne =>
    have diff : q ≠ req.target := target.symm ▸ ne
    exact (away _ _ diff).trans (sameAt (away _ _ diff).symm)

theorem Returned.defer (a : Returned c (final d ((rs ++ j.pending) ++ ts))
    pins h xs r) (ok : Checked j d s t hs r (rs ++ ts) ids) :
    Returned c (final d ((rs ++ ts) ++ j.pending)) pins h xs r := by
  unfold Job.pending at a ⊢
  cases delay : j.delayed with
  | false =>
    rw [ite_eq_right (by decide : ¬false = true), List.append_nil]
    rw [ite_eq_right (by rw [delay]; decide), List.append_nil] at a
    exact a
  | true =>
    obtain ⟨⟨q, rfl⟩, _, same⟩ := retained ok.2.2.1 delay ok.2.1
    have off : Untouched ts j.a.p :=
      fun req m => same req (List.mem_append.mpr (.inr m))
    rw [ite_eq_left delay] at a
    let ⟨v, root, rows, safe⟩ := a
    refine ⟨v, root, rows, safe.move ?_ safe.free⟩
    exact fun p _ => commute off _ rfl p

end TreeEdit
