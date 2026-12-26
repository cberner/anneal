-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProposalSpec
import NarrowLimits
import TreeEffect

namespace TreeFlow.Proposal
open Spec PageLog BuilderBudget

private theorem check {ts : List Narrow.Check} {p : Prop}
    (law : Narrow.Result ts p) :
    (Narrow.Clean ts ∧ p) ∨ (¬p ∧ Fails ts) := by
  cases law.2.1 with
  | inl clean =>
    have pass : Narrow.Pass ts := fun x h => ⟨.empty, _, _, _, _, clean x h .empty⟩
    exact .inl ⟨clean, law.2.2.1.mp pass⟩
  | inr stop =>
    let ⟨before, x, after, eq, exactEarlier, panic⟩ := stop
    have present : x ∈ ts := by rw [eq]; exact List.mem_append.mpr (.inr (.head _))
    have fails := Narrow.denied panic
    exact .inr ⟨fun ok => fails ((law.2.2.1.mpr ok) x present),
      before, x, after, eq, exactEarlier, panic, fails⟩

theorem classifyWrite {c : Config} {d : Directory} {p : Page} {op : Op}
    (grant : Input c d p op) :
    (Narrow.Clean (conversions c op) ∧ Ready c d p op) ∨
      (¬Ready c d p op ∧ Fails (conversions c op)) := by
  cases op with
  | buildLeaf old xs =>
    let ⟨free, space, ne, word, order, keys, values⟩ := grant
    cases check (Narrow.law.2.1 c xs ne word (Narrow.capacity space)) with
    | inl ok =>
      exact .inl ⟨ok.1, free, space, ne, ok.2.1, order, keys, values, ok.2.2⟩
    | inr reject =>
      exact .inr ⟨fun ready => reject.1
        ⟨ready.2.2.2.1, ready.2.2.2.2.2.2.2⟩, reject.2⟩
  | buildBranch old ps ks sums =>
    let ⟨free, space, ne, word, arity, valid, width⟩ := grant
    cases check (Narrow.law.2.2 c ks ne word (Narrow.capacity space)) with
    | inl ok =>
      exact .inl ⟨ok.1, free, space, ne, ok.2.1, arity, valid, width, ok.2.2⟩
    | inr reject =>
      exact .inr ⟨fun ready => reject.1
        ⟨ready.2.2.2.1, ready.2.2.2.2.2.2.2⟩, reject.2⟩
  | _ => exact .inl ⟨(fun _ m => nomatch m), grant⟩

private theorem cons {c : Config} {r : Request} {rs : List Request}
    (head : Narrow.Clean (conversions c r.op)) (tail : Exact c rs) :
    Exact c (r :: rs) := by
  intro a atA
  cases atA with
  | head => exact head
  | tail _ h => exact tail a h

private theorem classify {c : Config} {d : Directory} {rs : List Request}
    (input : Offered c d rs) :
    (Exact c rs ∧ Prepared c d rs) ∨
      ∃ before r after, rs = before ++ r :: after ∧
        Exact c before ∧ Prepared c d before ∧
        ¬Ready c (final d before) r.target r.op ∧ Fails (conversions c r.op) := by
  induction rs generalizing d with
  | nil => exact .inl ⟨(fun _ h => nomatch h), trivial⟩
  | cons r rs ih =>
    cases classifyWrite input.1 with
    | inr failed =>
      exact .inr ⟨[], r, rs, rfl, (fun _ h => nomatch h), trivial, failed⟩
    | inl first =>
      cases ih input.2 with
      | inl rest => exact .inl ⟨cons first.1 rest.1, first.2, rest.2⟩
      | inr stop =>
        let ⟨before, a, after, eq, ok, prepared, err⟩ := stop
        exact .inr ⟨r :: before, a, after, congrArg (List.cons r) eq,
          cons first.1 ok, ⟨first.2, prepared⟩, err⟩

theorem law (pages : PageLog.Law) : Law := by
  intro c d s rs support free base input
  cases classify input with
  | inl ok => exact .inl ⟨ok.1, verified pages support free base ok.2⟩
  | inr stop =>
    let ⟨before, r, after, eq, ok, prepared, err⟩ := stop
    exact .inr ⟨before, r, after, eq, ok, verified pages support free base prepared, err⟩

end TreeFlow.Proposal
