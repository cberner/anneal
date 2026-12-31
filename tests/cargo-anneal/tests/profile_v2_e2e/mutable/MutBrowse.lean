-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutLeaf
import MutPublic

namespace MutCursor
open Spec
open Scan (Data ok absent present flag)

inductive Give : Data → Data → List Event → Prop where
  | empty : Give (ok absent) (ok absent) []
  | fault (e : Error) : Give e.result e.result []
  | row (g : Scan.Guard) :
    Give (ok (present (ref g))) (ok (present (guards g))) [toGuards g]

def action (moving : Bool) (d : Side) : Method :=
  match moving, d with
  | false, .right => .inspectRight
  | false, .left => .inspectLeft
  | true, .right => .moveRight
  | true, .left => .moveLeft

def handler (moving : Bool) (d : Side) : Nat :=
  match moving, d with
  | false, .right => 107
  | false, .left => 108
  | true, .right => 109
  | true, .left => 110

private theorem reads (moving : Bool) (d : Side) :
    Handler (handler moving d) (action moving d) := by
  cases moving <;> cases d <;> constructor

variable {moving : Bool} {d : Side} {root pos next reply out : Data}
variable {first log last : List Event} {s : State}

-- move_next and move_prev flush again inside the loan. Prove that
-- this call finds no run and consumes no further storage events.
theorem inside (h : Body (raw moving d) (clean root pos) [] reply (clean root next) log)
    (give : Give reply out last) :
    Callback (action moving d) (.tag (handler moving d) []) (clean root pos) out
      (clean root next) (log ++ last) := by
  intro rest
  rw [List.append_assoc]
  have skip := no_run root pos true
  cases moving
  · cases give with
    | row g =>
      cases d <;> exact .call (h _) rfl (.call (make_guards g rest) rfl (.done rfl))
    | empty | fault => cases d <;> exact .call (h rest) rfl (.done rfl)
  · cases give with
    | row g =>
      cases d <;> exact .call (skip _) rfl
        (.call (h _) rfl (.call (make_guards g rest) rfl (.done rfl)))
    | empty | fault =>
      cases d <;> exact .call (skip _) rfl (.call (h rest) rfl (.done rfl))

theorem after_settle
    (ready : Inner .settle s [] accepted (clean root pos) first)
    (cb : Callback (action moving d) (.tag (handler moving d) [])
      (clean root pos) out (clean root next) log) :
    Inner (innerRead moving d) s [] out (clean root next) (first ++ log) := by
  have call := restore (reads moving d) cb
  intro rest
  rw [List.append_assoc]
  cases moving <;> cases d <;> exact .call (ready _) rfl (.call (call rest) rfl (.done rfl))

theorem settle_failure (moving : Bool) (d : Side) {e : Error} {t : State}
    (failure : Inner .settle s [] e.result t first) :
    Inner (innerRead moving d) s [] e.result t first := by
  intro rest
  cases moving <;> cases d <;> exact .call (failure rest) rfl (.done rfl)

theorem Seen.inner {a i allow l r v u w}
    (seen : Seen a i allow moving d pos l r v next u w log)
    (ready : Inner .settle s [] accepted (clean i.root pos) first) :
    Inner (innerRead moving d) s [] (ok v) (clean i.root next) (first ++ log) := by
  apply after_settle ready
  cases seen with
  | endTree _ visit =>
    have done := inside (stopped .endTree visit.ran moving) .empty
    rw [List.append_nil] at done
    exact done
  | @row x e u v g _ visit has fits _ _ =>
    have done := inside (read_entry has fits visit.ran moving g) (.row g)
    rw [List.append_assoc] at done
    exact done

theorem visit_failure {a i allow} (moving : Bool) {e : Error}
    (failure : Visit a i allow d pos next e.result log)
    (ready : Inner .settle s [] accepted (clean i.root pos) first) :
    Inner (innerRead moving d) s [] e.result (clean i.root next) (first ++ log) := by
  have done := inside (stopped (.fault e) failure.ran moving) (.fault e)
  rw [List.append_nil] at done
  exact after_settle ready done

theorem Seen.publicRead {a i allow l r v u w}
    (seen : Seen a i allow moving d pos l r v next u w log) :
    Public (browse moving d) (clean i.root pos) [] (ok v) (clean i.root next) false log := by
  have h := seen.inner (settled (clean i.root pos))
  cases moving
  · exact (inspection d _ _ _).1 v h
  · exact ((changeGap false d _ _ _).1 _ log (applied (no_run _ _ true))).1 v h

theorem Visit.publicError {a i allow} (moving : Bool) {e : Error}
    (failure : Visit a i allow d pos next e.result log) :
    Public (browse moving d) (clean i.root pos) [] e.result (clean i.root next) true log := by
  have h := visit_failure moving failure (settled (clean i.root pos))
  cases moving
  · exact (inspection d _ _ _).2 e h
  · exact ((changeGap false d _ _ _).1 _ log (applied (no_run _ _ true))).2 e h

end MutCursor
