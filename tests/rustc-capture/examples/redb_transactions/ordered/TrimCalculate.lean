-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimTurnsClient
import WorkerLoop

namespace MVCC.TrimTurns
open Flow MirView TypedCalls TypedSteps WorkerLoop MirEvidenceTrimMir

variable {s : MirView.State} {jobs : List Event} {ds : List Nat} {flag : Bool}
  {small : Bool} {c : Calc}

def entering (flag : Bool) (ds : List Nat) (jobs : List Event) :=
  Head 1 [(1, .input 1), (2, .input 2), (3, .lit (if flag then 1 else 0))] ds calls [] jobs

def counting (flag : Bool) (ds : List Nat) (jobs : List Event) :=
  Head 14 [(1, .input 1), (2, .input 2), (3, .lit (if flag then 1 else 0)),
    (6, .result 1), (15, .result 5), (17, .result 6)] ds calls [] jobs

def applying (flag : Bool) (c : Calc) (ds : List Nat) (jobs : List Event) :=
  Head 27 [(1, .input 1), (2, .input 2), (3, .lit (if flag then 1 else 0)),
    (6, .result 1), (31, c.source)] ds calls [] jobs

def Finish (s : MirView.State) (jobs : List Event) (flag : Bool) :=
  ∃ t : Call, Steps body_shrink s t.exit ∧ t.events.filter calls = jobs ∧
    t.state 0 = result flag

theorem earlier {z} (first : Steps body_shrink s z) (last : Finish z jobs flag) :
    Finish s jobs flag := by
  obtain ⟨t, rest, done⟩ := last
  exact ⟨t, first.trans rest, done⟩

theorem returned {log : Trail} {e} (n : Nat)
    (done : blocks body_shrink n s = .returned log e)
    (value : e 0 = result flag) (events : Has calls log jobs) : Finish s jobs flag := by
  have steps := count body_shrink s n
  rw [done] at steps
  let t : Call := ⟨log, e⟩
  exact ⟨t, steps, (events.endAt (t := t)).trans (List.append_nil _), value⟩

theorem beginAt (ds) : entering false ds [] (blocks body_shrink 1 (entry 0 ds)) :=
  ⟨rfl, rfl, ⟨rfl, rfl, rfl, trivial⟩, rfl, rfl⟩

theorem noFree (head : entering flag [1] jobs s) : Finish s (jobs ++ read) flag := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, _, past⟩ := head
    rw [← regs.same]
    exact returned 9 rfl rfl (past.more rfl)
  | _ => cases head

theorem tooFew (head : entering flag [0, 1, 0] jobs s) : Finish s (jobs ++ read) flag := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, _, past⟩ := head
    rw [← regs.same]
    exact returned 12 rfl rfl (past.more rfl)
  | _ => cases head

theorem checked (head : entering flag (test small c ds) jobs s) :
    counting flag (c.decisions ++ ds) (jobs ++ read) (blocks body_shrink 10 s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    cases small <;>
      exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, seen, past.more rfl⟩
  | _ => cases head

def amount : Calc → Nat
  | .all => 4
  | .part true true => 9
  | .part false true => 8
  | .part true false => 8
  | .part false false => 7

theorem calculated (head : counting flag (c.decisions ++ ds) jobs s) :
    applying flag c ds (jobs ++ compare c) (blocks body_shrink (amount c) s) := by
  cases s with
  | next pc e rest log =>
    obtain ⟨rfl, rfl, regs, seen, past⟩ := head
    rw [← regs.same]
    cases c with
    | all =>
      exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩, seen, past.more rfl⟩
    | part many force =>
      cases many <;> cases force <;>
        exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩, seen, past.more rfl⟩
  | _ => cases head

end MVCC.TrimTurns
