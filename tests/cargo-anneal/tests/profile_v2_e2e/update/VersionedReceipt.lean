-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import VersionedSpec
import HeaderPlans
import DescentWorker
import ChargesPaid

namespace Update.Descent.Versioned
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Public Machine.Caller
open Machine.Payment (History ordered charges)
open Machine.Publications (Arrived Complete writes)
open Physical (Matches)

variable {σ τ : Type}

variable {fixed : Bool} {k : Bytes} {d : Subcall}
    {e : Engine σ} {a : Adapter σ τ} {db : Direct.Backend τ}
    {c : Config} {id : Nat} {b : Direct.Instance} {init : Regs}
    {q : Schedule} {input : σ → Prop} {pc : Nat} {s : Regs}
    {es : List Event} {ds : List Data} {x : σ}
    {h : History τ} {pos : σ → Nat}

-- Use only the return slots, service history and the local checks
-- when descending. In particular no condition on a remaining write
-- list passes from caller to child.
theorem charge
    {t u : Regs} {z y : σ} {path : List (σ × σ)}
    {op : Direct.Transfer} {j : Nat} {tail : List Event} {rest : List Data}
    (bodies : Header.Ready e a.service fixed q)
    (law : Physical.Law fixed c k q d)
    (pub : a.published = charges q pos) (valid : h.Valid db)
    (arrived : Arrived e a c id b init q input pc s es ds x)
    (take : Take c q.effect t op es ds j u tail rest)
    (span : Segment e a.service (e.depth z) z y path)
    (ok : Observed fixed c k d e a db h pos q z y path t u op) :
    (path.flatMap a.published = q.due op →
      Checked fixed c k d e a q z y path t u op) ∧
      path.all (ordered pos) = true ∧
      Matches db c h (pos z) (pos y) (q.due op) := by
  cases take with
  | jump | check | drop | finish =>
    -- For a passive transfer or a root publication, use the
    -- ordinary reply now. Recover its charges from the bytes below.
    exact ⟨fun paid => ⟨ok.1, paid⟩, ok.2⟩
  | @call f xs dst j v es ds =>
    cases test : recursive f with
    | false =>
      simp only [Observed, Checked, test, Bool.false_eq_true, ite_false] at ok ⊢
      cases site : Nat.beq f Site.newRoot with
      | false =>
        rw [site] at ok
        exact ⟨fun paid => ⟨ok.1, paid⟩, ok.2⟩
      | true =>
        rw [site] at ok
        cases Nat.beq_eq.mp site
        obtain ⟨args, copied, moves, writes⟩ := ok
        refine ⟨fun paid => ⟨⟨args, ?_⟩, paid⟩, moves, writes⟩
        rcases copied with inputs | result
        · simp only [Direct.set, Nat.beq_refl]
          exact bodies.received (remains arrived (.head _)) args span inputs
        · exact result
    | true =>
      rw [Observed, test] at ok
      obtain ⟨incoming, seen⟩ := ok
      obtain ⟨_, matchBytes, _, grouped⟩ :=
        law _ _ _ a _ _ _ _ _ _ _ f xs v (remains arrived (.head _)) test span valid seen
      obtain ⟨ys, recorded, returned, steps⟩ := Charges.checked.2 _ _ _ _ _ _ _ grouped
      rw [Checked, test]
      refine ⟨fun _ => ⟨incoming, ys, recorded, returned, ?_⟩, seen.2.2.2.1, ?_⟩
      · rw [pub]
        exact steps
      · unfold recursive at test
        rw [Schedule.due, test, seen.2.2.1]
        exact matchBytes

end Update.Descent.Versioned
