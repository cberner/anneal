-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FinisherStamp
import EditAdvance
import EditFrame

namespace Update.Descent.Finisher
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open PlanDelete
open Direct.Replay (Ended tick)
open Direct (newHeader)

variable {σ τ : Type}

-- A service trace has just one final cell. In particular a branch
-- cannot switch arms when compared with the actual block sequence.
theorem agrees {b exit cell pcs pc step es v}
    (run : Ended b step es v) (seen : Local b exit cell pcs pc step es) :
    cell = some v := by
  induction run generalizing pcs pc with
  | jump _ ih => cases seen with | jump next => exact ih next
  | check _ _ ih => cases seen with | check _ next => exact ih next
  | yes pos _ ih =>
    cases seen with
    | yes _ next => exact ih next
    | no neg _ => exact False.elim (neg pos)
  | no neg _ ih =>
    cases seen with
    | no _ next => exact ih next
    | yes pos _ => exact False.elim (neg pos)
  | call _ ih => cases seen with | call next => exact ih next
  | done read => cases seen with | done _ found => exact found.trans read

variable {c : Config} {q : Schedule} {fixed : Bool} {src : Supply}

theorem received {e : Engine σ} {a : Adapter σ τ} {db : Direct.Backend τ}
    {h : Payment.History τ} {pos : σ → Nat} {z y : σ} {path : List (σ × σ)}
    {arg : Data} {n dst j : Nat} {t u : Regs}
    (ready : src.Ready fixed c q)
    (atCall : Driver.finish c arg n ∈ q.events)
    (seen : Seen src fixed c db h pos e a.abi z y path
      [helper c, arg, .word n] dst) :
    Received e a c q z y path t u (.finish [helper c, arg, .word n] dst j) ∧
      path.all (Payment.ordered pos) = true ∧
      Physical.Matches db c h (pos z) (pos y) q.root := by
  obtain ⟨r, read, st, decoded, inputs, writes, events,
    ⟨ops, charges, paid⟩, before, trace⟩ := seen
  have accepted : ∃ edit : Reply, EditCheck.stamp c (edit.edit src) = some st := by
    unfold derive at decoded
    cases raw : decode [helper c, arg, .word n] with
    | none => rw [raw] at decoded; cases decoded
    | some edit => rw [raw] at decoded; exact ⟨edit, decoded⟩
  obtain ⟨edit, stamp⟩ := accepted
  cases inputs
  rw [before] at trace
  obtain ⟨calls, pages, cell, ran, result⟩ := ready st.reply st.count atCall
  obtain ⟨es, supplied, execution⟩ := stamped (b := !fixed) stamp
  cases Option.some.inj (supplied.symm.trans events)
  have actual := agrees execution trace
  have same := Option.some.inj (events.symm.trans calls)
  rw [same] at trace charges
  have stored := agrees ran trace
  have effect := result.trans (stored.symm.trans actual)
  cases Option.some.inj (charges.symm.trans pages)
  unfold inspect at read
  split at read
  · cases read
  · split at read
    · dsimp only at read
      split at read
      · rename_i ok
        cases read
        simp only [Bool.and_eq_true] at ok
        obtain ⟨⟨⟨⟨⟨incoming, ret⟩, _⟩, pop⟩, order⟩, valid⟩ := ok
        refine ⟨⟨EditCheck.incoming incoming, EditCheck.matched ret,
          (EditCheck.matched pop).trans (stored.trans result.symm), valid, same,
          st.reply, st.count, st.root, rfl, effect, ?_⟩, order, paid⟩
        have write := EditCheck.Worker.written stamp
        rw [← writes] at write
        exact write
      · cases read
    · cases read

end Update.Descent.Finisher
