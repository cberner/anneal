-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WorkerTraceProof
import TypedStepsProof

namespace MVCC.WorkerLoop
open Flow MirView TypedCalls

-- Cons the selected events while checking a block. Reading a loop
-- iteration needs only the relevant locals and the prior record.
def collect (select : Event → Bool) : Trail → List Event
  | .start => []
  | .snoc prev pc e action =>
    match visible pc e action with
    | none => collect select prev
    | some v => if select v then v :: collect select prev else collect select prev

theorem read (p : Event → Bool) (t : Trail) (tail : List Event) :
    (observe t tail).filter p = (collect p t).reverse ++ tail.filter p := by
  induction t generalizing tail with
  | start => rfl
  | snoc prev pc e action ih =>
    rw [observe, collect]
    cases visible pc e action with
    | none => exact ih tail
    | some v =>
      change (observe prev (v :: tail)).filter p =
        (if p v then v :: collect p prev else collect p prev).reverse ++ tail.filter p
      rw [ih, List.filter_cons]
      cases p v
      · rfl
      · rw [ite_eq_left rfl, ite_eq_left rfl, List.reverse_cons, List.append_assoc]
        rfl

def Has (p : Event → Bool) (log : Trail) (seen : List Event) :=
  collect p log = seen.reverse

variable {p : Event → Bool} {l u : Trail} {xs ys : List Event}

theorem Has.more (done : Has p l xs)
    (later : collect p u = ys.reverse ++ collect p l) : Has p u (xs ++ ys) := by
  unfold Has at *
  rw [later, done, List.reverse_append]

theorem Has.endAt {t : Call} (past : Has p t.log xs) :
    t.events.filter p = xs ++ [Event.returned (t.state 0)].filter p := by
  rw [Call.events, read, show collect p t.log = xs.reverse from past, List.reverse_reverse]

-- Record the live-in locals just at loop headers. Restoring those
-- same values lets reduction run the next block on a symbolic store
-- without losing changes to any other local.
abbrev Locals := List (Nat × Value)

def Holds (e : Env) : Locals → Prop
  | [] => True
  | (i, v) :: rest => e i = v ∧ Holds e rest

def restore (e : Env) : Locals → Env
  | [] => e
  | (i, v) :: rest => put (restore e rest) i v

theorem Holds.same {e : Env} {regs : Locals} (valid : Holds e regs) :
    restore e regs = e := by
  induction regs with
  | nil => rfl
  | cons reg _ ih =>
    obtain ⟨i, v⟩ := reg
    rw [restore, ih valid.2]
    funext j
    unfold put
    cases h : j == i with
    | false => rfl
    | true =>
      have eq := eq_of_beq h
      subst j
      exact valid.1.symm

def Head (pc : Nat) (regs : Locals) (ds : List Nat) (p : Event → Bool)
    (seen jobs : List Event) : MirView.State → Prop
  | .next i e rest log =>
    i = pc ∧ rest = ds ∧ Holds e regs ∧ Has WorkerTrace.keep log seen ∧ Has p log jobs
  | _ => False

def Ends (b : MirView.Body) (p : Event → Bool) (s : MirView.State)
    (seen jobs : List Event) :=
  ∃ t : Call, TypedSteps.Steps b s t.exit ∧ t.events.filter WorkerTrace.keep = seen ∧
    t.events.filter p = jobs

theorem Ends.before {b s z} (first : TypedSteps.Steps b s z) (done : Ends b p z xs ys) :
    Ends b p s xs ys := by
  obtain ⟨t, ran, output⟩ := done
  exact ⟨t, first.trans ran, output⟩

theorem stop {b s e v} {log : Trail} (n : Nat)
    (done : TypedSteps.blocks b n s = .returned log e) (result : e 0 = v)
    (ignored : p (.returned v) = false)
    (seen : Has WorkerTrace.keep log xs) (jobs : Has p log ys) :
    Ends b p s (xs ++ [.returned v]) ys := by
  let t : Call := ⟨log, e⟩
  have steps := TypedSteps.count b s n
  rw [done] at steps
  refine ⟨t, steps, ?_, ?_⟩
  · rw [seen.endAt (t := t), show t.state 0 = v from result]
    rfl
  · rw [jobs.endAt (t := t), show t.state 0 = v from result]
    have gone : [Event.returned v].filter p = [] := by
      rw [List.filter_cons, ignored]
      rfl
    rw [gone, List.append_nil]

end MVCC.WorkerLoop
