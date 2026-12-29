-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditController
import EditLocal

namespace EditCheck.Worker
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine

variable {σ τ : Type} {w : Worker σ} {m : Call.Method} {init : Regs}
    {db : Direct.Backend τ} {h : Payment.History τ} {x : σ} {out : Out}

theorem marked {t : Case σ} {id l enter} :
    Witness.Marked t.e id (LayerPath t id m l enter) := by
  intro _ _ _ _ path
  cases path with
  | jump step | other step | child step | done step => exact Witness.head step

theorem located : Witness.WorkerMarked w.t.e w.id w.live := by
  intro _ _ _ _ _ _ live
  cases live.2 with
  | more step | stop step => exact Witness.head step

private theorem visited (ok : w.Prepared m db h) {r}
    (checked : w.visit m init x = some r) :
    r.exits w.t w.t.id x ∧
    Started m init w.b w.q w.t.e (w.journal h) w.t.id db x ∧
    Caller.Local w.t.e (w.journal h) db w.t.id m w.b init w.q x := by
  let inner := LayerPath w.t m.outer.target m m.inner
    (w.live 0 init w.q.events w.q.drops w.q.requests)
  let outer := LayerPath w.t w.t.id m m.outer (beginAt m m.inner inner)
  have call : r.exits w.t w.t.id x ∧ beginAt m m.outer outer x := by
    apply wrapped _ checked
    intro y a child
    apply wrapped _ child
    intro z reply worker
    split at worker
    · rename_i before
      obtain ⟨exit, run⟩ := walked worker
      rw [ok.target]
      refine ⟨exit, ?_, run⟩
      rw [Payment.pending, Nat.beq_eq.mp before, List.drop_zero]
    · cases worker
  refine ⟨call.1, Witness.both (outer := outer) (inner := inner) (live := w.live)
    one call.2 (wrapperWith (t := w.t) h.state _)
      (wrapperWith (t := w.t) h.state _) ?_ marked marked ?_⟩
  · rw [ok.config, ok.target]
    exact controller ok
  · rw [ok.target]
    exact located

-- The last step supplies a real return with its own version number.
-- It is not a register observation provided by the client.
theorem accepted (ok : w.Prepared m db h) (checked : w.check m init) :
    w.Ready m init db h ∧
      ∃ x out, w.t.e.boot w.t.q = .ok x ∧
        Run w.t.e (serve w.t.e w.t.f) (.done (.returned out)) x ∧
        w.t.saved out.callerMem = w.q.requests.length ∧ w.report m init = some out := by
  unfold check at checked
  split at checked
  · rename_i x vs first args
    simp only [Bool.and_eq_true, Nat.beq_eq] at checked
    obtain ⟨⟨⟨⟨⟨depth, initial⟩, arg⟩, old⟩, before⟩, seen⟩ := checked
    unfold returned at seen
    split at seen
    · rename_i r called
      split at seen
      · rename_i out done
        have state := congrArg h.state before
        have key := args.trans (congrArg some (same arg))
        obtain ⟨exit, issued, localABI⟩ := visited ok called
        refine ⟨⟨x, ⟨first, depth, state, started initial, ok.owner, key, matched old,
          one, ?_⟩, ?_⟩, x, out, first, exit.1.finish done, Nat.beq_eq.mp seen, ?_⟩
        · rw [ok.config, ok.fixed]
          exact issued
        · unfold Caller.Aligned
          rw [first]
          refine ⟨state, ok.owner, key, matched old, ?_⟩
          rw [ok.config, ok.fixed]
          exact localABI
        · rw [report, first]
          simp only [called, done]
      · cases seen
    · cases seen
  · cases checked

theorem verified : Law := by
  refine ⟨Payment.verified, ?_⟩
  intro σ τ w m init db h ok checked
  obtain ⟨ready, x, out, first, run, count, _⟩ := accepted ok checked
  refine ⟨ready, ?_⟩
  intro post cert
  have pre : Caller.Prepared w.t.e w.t.id m w.b init db (h.state 0) w.q
      (w.adapter h) w.t.pages w.t.f w.t.q := by
    obtain ⟨z, ⟨boot, _, start, _, owner, args, root, _, blocks⟩, _⟩ := ready
    unfold Caller.Prepared
    rw [boot]
    exact ⟨start, owner, args, root, blocks⟩
  obtain ⟨v, n, works, only, evidence⟩ := cert.2 _ _ _ _ pre
  obtain ⟨k, returns⟩ := (cert.1 w.t.f x out).2 run
  have answer : Caller.invoke w.t.e w.t.f w.t.q (k + 0) = some out := by
    unfold Caller.invoke
    rw [first]
    exact returns 0
  cases only _ _ answer
  refine ⟨_, n, works, only, count, ?_⟩
  have held : (w.adapter h).held out.callerMem = h.state w.q.requests.length :=
    congrArg h.state count
  rw [← held]
  exact evidence

end EditCheck.Worker
