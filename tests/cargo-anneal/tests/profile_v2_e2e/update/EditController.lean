-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditCheckSpec
import StoreCheck
import EditAdvance
import PaymentSegment

namespace EditCheck.Worker
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine

variable {σ τ : Type} {w : Worker σ}

private theorem posted {t : Case σ} {x y}
    (step : Next t.e t.view.service x y) : t.posted x = t.visible x := by
  have active : Memory.last t.e x = none := by
    unfold Memory.last
    cases step with
    | tick eq => rw [eq]
    | external _ call =>
      have eq : t.e.tick x = .fault .unsupported := call.2
      rw [eq]
  unfold Case.visible
  cases version : t.publication with
  | none => unfold Case.posted; rw [version]; rfl
  | some =>
    change _ = (if Memory.first t.e t.id x then t.posted x
      else match Memory.last t.e x with
        | some out => t.saved out.callerMem
        | none => t.posted x)
    rw [active]
    split <;> rfl

private theorem chain {t : Case σ} {d x y path}
    (s : Segment t.e t.view.service d x y path) (i : Nat) :
    ascending t.posted (t.visible y) i path =
      (decide (i ≤ t.visible x) && path.all (Payment.ordered t.visible)) := by
  induction s generalizing i with
  | stop step _ =>
    simp only [ascending, posted step, List.all_cons, List.all_nil,
      Payment.ordered, Bool.and_true]
  | more step _ _ ih =>
    rw [ascending, posted step, ih, List.all_cons]
    rfl

-- The faster traversal is equivalent to the original per-transition
-- check on every actual segment, including all the rejected histories.
theorem accountsEq {d x z y path op}
    (s : Segment w.t.e w.t.view.service d z y path) :
    w.accounts op x z y path = Payment.covers w.q w.t.visible op x z y path := by
  unfold accounts Payment.covers
  rw [chain s 0, decide_eq_true (Nat.zero_le _), Bool.true_and]

inductive Blocks (w : Worker σ) : AtBlock σ → Prop where
  | more {a b z t op path} :
    Lead w.t.e w.id a.pc 0 a.state z →
    Direct.step w.b.code a.pc a.regs = some (t, op) →
    w.transfer z t a.events a.drops op = some (b, path) →
    Payment.covers w.q w.t.visible op a.state z b.state path = true →
    Blocks w b →
    (a.pc = 0 → StoreFlow.Initial w.t.view.abi a.state a.regs) →
    StoreFlow.Cross w.t.e w.t.view.abi w.b a.pc a.state a.regs b.state b.regs op →
    Blocks w a
  | stop {a z t v root} :
    Lead w.t.e w.id a.pc 0 a.state z →
    Direct.step w.b.code a.pc a.regs = some (t, .done v root) →
    ReturnsAt w.t.e w.id z → w.t.view.validExit z →
    w.t.view.abi.reg z 0 = some v → w.t.view.abi.cell z = some root →
    a.events = [] → a.drops = [] → w.t.visible a.state = w.q.requests.length →
    a.pc ≠ 0 → w.b.code[a.pc]? = some ⟨[], .return_⟩ → a.state = z →
    Blocks w a

private theorem terminal {a z t v root r}
    (entry : a.pc = 0 ∨ StoreFlow.Visible w.t.view.abi a.state a.regs)
    (pre : Lead w.t.e w.id a.pc 0 a.state z)
    (step : Direct.step w.b.code a.pc a.regs = some (t, .done v root))
    (paid : (complete a.events a.drops (w.t.visible a.state) w.q.requests.length &&
      w.emptyExit a) = true)
    (done : w.leave z v root = some r) :
    r.exits w.t w.id a.state ∧ w.Blocks a := by
  rw [Bool.and_eq_true] at paid
  obtain ⟨paid, empty⟩ := paid
  obtain ⟨last, code, same⟩ := exitOk empty pre
  have live := entry.resolve_left last
  obtain ⟨val, header⟩ := live.returned code step
  unfold leave at done
  split at done
  · rename_i out
    rw [Bool.and_eq_true] at out
    cases done
    rw [same] at val header
    have ret := EditCheck.returned out.1
    have ok := Case.valid out.2
    have reached := pre.reach w.t.view.service
    simp only [complete, Bool.and_eq_true, Nat.beq_eq] at paid
    exact ⟨⟨reached.1, reached.2, ret, ok, val, header⟩,
      .stop pre step ret ok val header
        (List.isEmpty_iff.mp paid.1.1) (List.isEmpty_iff.mp paid.1.2)
        paid.2 last code same⟩
  · cases done

private theorem traced {a r n} (h : w.walk n a = some r)
    (entry : a.pc = 0 ∨ StoreFlow.Visible w.t.view.abi a.state a.regs) :
    r.exits w.t w.id a.state ∧ w.Blocks a := by
  induction n generalizing a with
  | zero => cases h
  | succ n ih =>
    rw [walk] at h
    split at h
    · rename_i run step
      split at h
      · rename_i move
        split at h
        · rename_i covered
          rw [Bool.and_eq_true] at covered
          obtain ⟨start, links⟩ := linksOk covered.2
          obtain ⟨segment, _⟩ := transferOk move
          have live := entry.elim (fun eq => (start eq).visible) (fun ready => ready)
          have onward := live.next links (by
            intro xs dst j eq
            rw [eq] at move
            exact (finishes move).2)
          obtain ⟨exit, rest⟩ := ih h (.inr onward)
          have reached := (leading run).cross segment
          exact ⟨Reply.before exit reached.1 reached.2,
            .more (leading run) step move ((accountsEq segment).symm.trans covered.1)
              rest start links⟩
        · cases h
      · split at h
        · split at h
          · rename_i paid
            exact terminal entry (leading run) step paid h
          · cases h
        · cases h
    · cases h

theorem walked {s es ds x r n} (h : w.walk n ⟨0, s, es, ds, x⟩ = some r) :
    r.exits w.t w.id x ∧ w.Blocks ⟨0, s, es, ds, x⟩ :=
  traced h (.inl rfl)

def live (w : Worker σ) : WorkerInv σ :=
  fun pc s es ds rs x =>
    rs = Payment.pending w.q (w.t.visible x) ∧ w.Blocks ⟨pc, s, es, ds, x⟩

noncomputable def journal (w : Worker σ) (h : Payment.History τ) :=
  w.t.viewWith h.state (Payment.charges w.q w.t.visible)

theorem controller {m db} {h : Payment.History τ} (ok : w.Prepared m db h) :
    Controller w.t.e (w.journal h) db w.t.c w.id w.b w.q w.live := by
  have tracks : Payment.Tracks (w.journal h) w.q h w.t.visible :=
    ⟨w.t.account _ _, rfl⟩
  constructor
  · intro pc s es ds rs start t op j u tail rest path step take
    obtain ⟨rfl, blocks⟩ := path
    cases blocks with
    | more run acted move covers go =>
      rw [acted] at step
      cases step
      obtain ⟨crossed, all⟩ := transferOk move
      obtain ⟨rfl, rfl, rfl, rfl, receipt⟩ := all _ _ _ _ take
      refine ⟨_, _, _, _, run, crossed, ?_,
        Payment.verified σ τ _ _ _ _ _ _ _ ok.physical ok.checked tracks
          _ _ _ _ _ crossed covers, rfl, go⟩
      cases op <;> exact receipt
    | stop _ acted =>
      rw [acted] at step
      cases step
      cases take
  · intro pc s rs start t v root path step
    obtain ⟨rfl, blocks⟩ := path
    cases blocks with
    | more _ acted move =>
      rw [acted] at step
      cases step
      cases move
    | stop run acted ret valid val cell _ _ paid _ _ same =>
      rw [acted] at step
      cases step
      refine ⟨_, run, ret, valid, val, cell, ?_, ?_⟩
      · change Payment.pending w.q (w.t.visible start) = []
        unfold Payment.pending
        simp only at paid
        rw [paid, List.drop_length]
      · rw [← same]

end EditCheck.Worker
