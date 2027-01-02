-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PredicateMapSpec
import RetainLoop
import FilterClient
import Init.Data.List.Lemmas
import Init.Data.List.Perm
import Init.RCases

namespace TableProgress.Predicates
open Spec Point TableApi
open Filter (Policy Context Finish Trip)

private theorem callback_inspect (c u d v) :
    callbacks [Filter.inspect c u d v] = [] := by
  cases d <;> rfl

private theorem callback_action (c u d hit v) :
    callbacks [Filter.act c u d hit v] = [] := by
  cases d <;> cases hit <;> rfl

private theorem callback_row (c u : Context) (w : Policy) (d n x) :
    callbacks (Filter.inspectRow c u w d (w.accepts n x) x) =
      [test w u.predicate n x] := by
  cases d <;> rfl

private theorem trip (c : Context) (w : Policy) (d : Scan.Side) (f : Finish)
    (n : Nat) (xs : List Entry) : Turn c w d f n xs := by
  induction xs generalizing c n with
  | nil =>
    unfold Turn
    rw [Trip]
    cases w.readFault n with
    | none => cases d <;> exact ⟨rfl, rfl, rfl, trivial⟩
    | some _ => exact ⟨callback_inspect .., trivial⟩
  | cons x xs ih =>
    unfold Turn
    rw [Trip]
    cases read : w.readFault n with
    | some e => exact ⟨callback_inspect .., trivial⟩
    | none =>
      let u := c.peek w n d
      cases moved : w.actionFault n with
      | some e =>
        exact ⟨by
          simp only [callbacks, List.filter_append]
          change callbacks (Filter.inspectRow c u w d (w.accepts n x) x) ++
            callbacks [Filter.act u _ d (w.accepts n x) (err e)] = _
          rw [callback_row, callback_action]
          rfl, trivial⟩
      | none =>
        cases hit : w.accepts n x with
        | true =>
          refine ⟨?_, ⟨[], rfl, rfl, trivial, hit⟩⟩
          change callbacks (Filter.inspectRow c u w d true x ++ [Filter.act u _ d true _]) = _
          simp only [callbacks, List.filter_append]
          change callbacks (Filter.inspectRow c u w d true x) ++
            callbacks [Filter.act u _ d true _] = _
          rw [callback_action, ← hit, callback_row]
          rfl
        | false =>
          let v := u.move w n d false
          let t := Trip v w d (n + 1) xs
          have ⟨trace, outcome⟩ := ih v (n + 1)
          constructor
          · change callbacks
                ((Filter.inspectRow c u w d false x ++ [Filter.act u v d false _]) ++ t.events f)
                = visits w c.predicate n ((x :: xs).take (t.tested + 1))
            simp only [callbacks, List.filter_append]
            change (callbacks (Filter.inspectRow c u w d false x) ++
              callbacks [Filter.act u v d false _]) ++ callbacks (t.events f) = _
            rw [callback_action, ← hit, callback_row, trace]
            rfl
          · unfold TurnOutcome at outcome ⊢
            change (match t.result with
              | .found y => ∃ passed, x :: xs = passed ++ y :: t.remaining ∧
                  t.tested + 1 = passed.length + 1 ∧ skipped w n passed ∧
                  w.accepts (n + passed.length) y = true
              | .exhausted => t.remaining = [] ∧ t.tested + 1 = (x :: xs).length ∧
                  skipped w n (x :: xs)
              | .fault _ => True)
            change (match t.result with | .found _ => _ | .exhausted => _ | .fault _ => _) at outcome
            cases result : t.result with
            | found y =>
              rw [result] at outcome
              obtain ⟨passed, rows, count, no, yes⟩ := outcome
              refine ⟨x :: passed, congrArg (List.cons x) rows, ?_, ⟨hit, no⟩, ?_⟩
              · exact congrArg (· + 1) count
              · rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm n passed.length 1]
                exact yes
            | exhausted =>
              rw [result] at outcome
              exact ⟨outcome.1, congrArg (· + 1) outcome.2.1, hit, outcome.2.2⟩
            | fault _ => trivial

private theorem replay {rs xs} (h : Deletes rs xs) (q : Bytes) (v : Option Bytes) :
    MutCursor.tally MutCursor.Edit.removes rs = xs.length ∧
    MutCursor.tally MutCursor.Edit.adds rs = 0 ∧
    MutCursor.replay q v rs = (if removes xs q then none else v) := by
  induction h generalizing v with
  | done => exact ⟨rfl, rfl, rfl⟩
  | skip eq _ ih =>
    obtain ⟨count, adds, result⟩ := ih v
    rw [MutCursor.tally, MutCursor.tally, MutCursor.replay, eq]
    exact ⟨(Nat.zero_add _).trans count, (Nat.zero_add _).trans adds, result⟩
  | @erase r rs x xs eq _ ih =>
    have ⟨count, adds, result⟩ := ih (if q = x.1 then none else v)
    refine ⟨?_, ?_, ?_⟩
    · rw [MutCursor.tally, eq, MutCursor.Edit.removes, count, List.length_cons,
        Nat.add_comm 1]
    · rw [MutCursor.tally, eq]
      exact (Nat.zero_add _).trans adds
    · rw [MutCursor.replay, eq, MutCursor.Edit.apply, result]
      change (if removes xs q = true then none else if q = x.1 then none else v) =
        if (decide (q = x.1) || removes xs q) = true then none else v
      by_cases same : q = x.1
      · rw [ite_eq_left same, decide_eq_true same, Bool.true_or]
        split <;> rfl
      · rw [ite_eq_right same, decide_eq_false same, Bool.false_or]

private theorem orientPerm (d : Scan.Side) (xs : List Entry) :
    (Filter.orient d xs).Perm xs := by
  cases d
  · exact List.Perm.refl xs
  · exact List.reverse_perm xs

private theorem sessionRows (w : Policy) (f : Finish) (ds : List Scan.Side)
    (c : Context) (n : Nat) (xs : List Entry) : Partition w f ds c n xs := by
  induction ds generalizing c n xs with
  | nil => exact ⟨xs, List.Perm.refl xs⟩
  | cons d ds ih =>
    unfold Partition
    rw [observe]
    let t := Trip c w d n (Filter.orient d xs)
    change ∃ other, (yielded (match t.result with
      | .found x => .yielded x :: observe w f ds t.finishAt (n + t.tested)
          (Filter.orient d t.remaining)
      | .exhausted => [if f.error.isSome then .failed else .exhausted]
      | .fault _ => [.failed]) ++ other).Perm xs
    cases result : t.result with
    | exhausted =>
      cases f.error.isSome <;> exact ⟨xs, List.Perm.refl xs⟩
    | fault _ => exact ⟨xs, List.Perm.refl xs⟩
    | found x =>
      have outcome := (trip c w d f n (Filter.orient d xs)).2
      change TurnOutcome w n (Filter.orient d xs) t at outcome
      unfold TurnOutcome at outcome
      rw [result] at outcome
      obtain ⟨passed, splitRows, _, _, _⟩ := outcome
      obtain ⟨other, tail⟩ := ih t.finishAt (n + t.tested) (Filter.orient d t.remaining)
      refine ⟨other ++ passed, ?_⟩
      have body := (List.Perm.cons x (tail.trans (orientPerm d t.remaining))).append_right passed
      have reorder := body.trans (List.perm_append_comm (l₁ := x :: t.remaining) (l₂ := passed))
      rw [← splitRows] at reorder
      simpa only [yielded, List.cons_append, List.append_assoc] using
        reorder.trans (orientPerm d xs)

private theorem changeMap {before after rs xs} (edits : Deletes rs xs)
    (h : MutCursor.Exact before after rs) : MapChange before after xs := by
  obtain ⟨count, adds, _⟩ := replay edits [] none
  refine ⟨by simpa only [count, adds, Nat.add_zero] using h.1, ?_⟩
  intro q
  exact (h.2 q).trans (replay edits q (lookup q before)).2.2

private theorem callback_change (p : Keep.Plan) (s u t n x) :
    callbacks (p.change s u t x (p.policy.accepts n x) (ok (.word 1))) =
      [test p.policy p.predicate n x] := by
  unfold test
  cases p.policy.accepts n x <;> rfl

private theorem retainLoop (p : Keep.Plan) (read : ∀ n, p.policy.readFault n = none)
    (act : ∀ n, p.policy.actionFault n = none) (n : Nat) (s : Keep.Pending) (xs : List Entry) :
    let checked := xs.takeWhile p.inside
    let r := Keep.Pass p n s xs
    callbacks r.steps = visits p.policy p.predicate n checked ∧ r.tested = checked.length := by
  induction xs generalizing n s with
  | nil => simp only [Keep.Pass, read]; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    by_cases inside : p.inside x = true
    · simp only [Keep.Pass, read, List.takeWhile, inside, ite_true, act]
      let u := p.motion.peek n s
      let t := p.motion.move n (p.policy.accepts n x) u
      have ⟨trace, count⟩ := ih (n + 1) t
      constructor
      · change callbacks
            (p.change s u t x (p.policy.accepts n x) (ok (.word 1)) ++
              (Keep.Pass p (n + 1) t xs).steps) = _
        simp only [callbacks, List.filter_append]
        change callbacks (p.change s u t x (p.policy.accepts n x) (ok (.word 1))) ++
          callbacks (Keep.Pass p (n + 1) t xs).steps = _
        rw [callback_change, trace]
        rfl
      · exact congrArg (· + 1) count
    · simp only [Keep.Pass, read, List.takeWhile, inside]
      exact ⟨rfl, rfl⟩

private theorem materializes (cursor : MutCursor.ExactlyOnce) (initial removed) :
    Materializes initial removed := by
  intro a i s left right plan j t before after replies first h edits
  have ⟨_, live, released⟩ := cursor a i s left right plan j t before after replies h
  rw [← first]
  exact ⟨changeMap edits live, fun z failed k done => changeMap edits (released z failed k done)⟩

theorem law (cursor : MutCursor.ExactlyOnce) : Law := by
  refine ⟨trip, sessionRows, ?_, ?_⟩
  · intro w f ds c cmp lo hi before
    exact ⟨Filter.session .., materializes cursor _ _⟩
  · intro p lo rows pos read act
    have ⟨trace, count⟩ := retainLoop p read act 0 (p.clean pos) (Keep.afterSeek p lo rows)
    refine ⟨Keep.scan p lo rows pos none, ?_, count, materializes cursor _ _⟩
    exact trace

private theorem exampleRows {a b c d : Entry}
    (ba : b.1 ≠ a.1) (bc : b.1 ≠ c.1) (da : d.1 ≠ a.1) (dc : d.1 ≠ c.1) :
    MapChange [a, b, c, d] [a, c] [b, d] := by
  refine ⟨rfl, ?_⟩
  intro q
  rcases a with ⟨ka, va⟩
  rcases b with ⟨kb, vb⟩
  rcases c with ⟨kc, vc⟩
  rcases d with ⟨kd, vd⟩
  by_cases hb : q = kb
  · subst q
    simp [lookup, removes, ba, bc]
  by_cases hd : q = kd
  · subst q
    simp [lookup, removes, da, dc]
  simp [lookup, removes, hb, hd]

private theorem sampleReplay {a b c d : Entry} (h : MapChange [a, b, c, d] [a, c] [b, d]) :
    MutCursor.Exact [a, b, c, d] [a, c] (sampleDeletes b d) := by
  refine ⟨rfl, ?_⟩
  intro q
  have log : Deletes (sampleDeletes b d) [b, d] := .erase rfl (.erase rfl .done)
  exact (h.2 q).trans (replay log q (lookup q [a, b, c, d])).2.2.symm

theorem examples : Examples := by
  intro fixed
  cases fixed <;>
    exact ⟨rfl, rfl, .erase rfl (.erase rfl .done),
      sampleReplay (exampleRows (by decide) (by decide) (by decide) (by decide)),
      rfl, rfl, rfl, rfl, rfl⟩

end TableProgress.Predicates
