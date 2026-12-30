-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeviceCallProof

namespace MVCC.Segments
open MirView ControllerPath MirEval ReplayDevice DeviceCall

-- A cut follows a fixed number of blocks. Compose cuts at loop heads
-- so neither an iterator length nor a total run time has to be fixed.
variable {D : Type}

structure Cursor (D : Type) where
  path : List Nat
  pc : Option Nat
  mem : Tracked D

def step (q : Request D) (pc : Nat) (s : Tracked D) :=
  tick (lift q.device ignoreState ignoreEvent) q.body pc s

def walk (q : Request D) : Nat → Option Nat → Tracked D → Option (Cursor D)
  | 0, pc, s => some ⟨[], pc, s⟩
  | _ + 1, none, _ => none
  | n + 1, some pc, s => do
    let t ← step q pc s
    let u ← walk q n t.target t.state
    some ⟨(fork t.visit.block.edge t.visit.value).toList ++ u.path, u.pc, u.mem⟩

def Returns (q : Request D) (pc : Option Nat) (s : Tracked D) (ds : List Nat) :=
  ∃ n vs y, run (lift q.device ignoreState ignoreEvent) q.body n pc s = some (vs, y) ∧
    decisions vs = ds ∧ q.post y.data

variable {q : Request D} {pc : Option Nat} {s : Tracked D} {ds : List Nat}

theorem join (n) {u : Cursor D} (h : walk q n pc s = some u)
    (finish : Returns q u.pc u.mem ds) : Returns q pc s (u.path ++ ds) := by
  induction n generalizing pc s u with
  | zero =>
    rw [walk, Option.some.injEq] at h
    cases h
    exact finish
  | succ n ih =>
    cases pc with
    | none => rw [walk] at h; cases h
    | some i =>
      rw [walk] at h
      cases a : step q i s with
      | none => rw [a] at h; cases h
      | some t =>
        simp only [a, Option.bind_eq_bind, Option.bind_some] at h
        cases b : walk q n t.target t.state with
        | none => rw [b] at h; cases h
        | some v =>
          rw [b, Option.bind_some, Option.some.injEq] at h
          cases h
          obtain ⟨m, vs, y, ran, path, post⟩ := ih b finish
          refine ⟨m + 1, t.visit :: vs, y, ?_, ?_, post⟩
          · unfold step at a
            rw [MirEval.run, a, Option.bind_eq_bind, Option.bind_some, ran]
            rfl
          · rw [decisions, path, ← List.append_assoc]

-- Keep the reduction of the machine behind projections. Matching
-- directly on the entire cursor in the type of the conjunction
-- expands the executed instruction sequence into every proof term.
-- The first equality excludes failure, including on an empty path.
def Cut (q : Request D) (n) (pc : Option Nat) (s : Tracked D)
    (xs : List Nat) (next : Option Nat) (done : Tracked D → Prop) :=
  let part := walk q n pc s
  part.map Cursor.path = some xs ∧ part.bind Cursor.pc = next ∧
    done (part.getD ⟨[], none, s⟩).mem

theorem before (n) {xs next pred} (cut : Cut q n pc s xs next pred)
    (rest : ∀ t, pred t → Returns q next t ds) : Returns q pc s (xs ++ ds) := by
  unfold Cut at cut
  cases h : walk q n pc s with
  | none => rw [h] at cut; cases cut.1
  | some u =>
    rw [h] at cut
    obtain ⟨path, endAt, p⟩ := cut
    have eq : u.path = xs := Option.some.inj path
    change u.pc = next at endAt
    subst xs next
    exact join n h (rest _ p)

theorem last (n) (cut : Cut q n pc s ds none (fun t => q.post t.data)) :
    Returns q pc s ds := by
  have h := before (ds := []) n cut fun t p => ⟨0, [], t, rfl, rfl, p⟩
  rw [List.append_nil] at h
  exact h

theorem valid {name} (link : Matches q.body name q.projection)
    (h : Returns q (some 0) (start q.initial) q.path) : Valid q := by
  obtain ⟨fuel, vs, y, ran, path, post⟩ := h
  apply DeviceCall.law _ q name link fuel
  unfold Passes DeviceCall.execute
  rw [ran]
  exact ⟨path, post⟩

-- At a switch whose value survives an arbitrary loop, read the
-- scalar from the loop invariant. Check its symbolic origin too.
def switched (a : Input) (arms : List (Nat × Nat)) (other : Nat) : Edge :=
  .switch a arms other

def afterStatements (q : Request D) (i : Nat) (s : Tracked D) (ss : List Statement) :=
  statements (lift q.device ignoreState ignoreEvent) i s ss

theorem branch {i a arms other ss t n}
    (code : fetchBlock q.body i = some ⟨ss, switched a arms other⟩)
    (ran : afterStatements q i s ss = some t)
    (value : q.device.scalar t.data a = some n)
    (origin : Flow.possible (operand t.env a) n = true)
    (edge : q.device.execute i (.edge (switched a arms other)) t.data = some t.data)
    (tail : Returns q (some (Flow.select n other arms)) t ds)
    (matters : fork (switched a arms other) (some n) = some n) :
    Returns q (some i) s (n :: ds) := by
  let op := Instruction.edge (switched a arms other)
  have ok : (lift q.device ignoreState ignoreEvent).scalar t a = some n := by
    change ReplayDevice.scalar q.device t a = _
    simp only [ReplayDevice.scalar, value, Option.bind_eq_bind, Option.bind_some, origin,
      ite_true]
  have unchanged : (lift q.device ignoreState ignoreEvent).execute i op t = some t := by
    have check : response i t.env (event q.device t.data op) ignoreEvent () = some () := by
      unfold response
      cases visible i t.env (event q.device t.data op) <;> rfl
    change q.device.execute i op t.data = _ at edge
    change response i (resolve t.writes .input) (event q.device t.data op) ignoreEvent
        (ignoreState t.data) = some (ignoreState t.data) at check
    simp only [lift, edge, Option.bind_eq_bind, Option.bind_some, check, ite_true]
    rfl
  apply before (xs := [n]) (next := some (Flow.select n other arms))
    (pred := fun x => x = t) (ds := ds) 1
  · have nextStep : MirEval.next (lift q.device ignoreState ignoreEvent) t
        (switched a arms other) = some (some n, some (Flow.select n other arms)) := by
      rw [switched, MirEval.next, ok]
      rfl
    unfold op at unchanged
    unfold afterStatements at ran
    simp only [walk, step, tick, code, ran, Option.bind_eq_bind, Option.bind_some,
      nextStep, unchanged, matters, Cut]
    exact ⟨rfl, trivial, rfl⟩
  · intro x h
    cases h
    exact tail

-- Name the concrete block reached by a switch before computing
-- the next fetch. This keeps division by the block group size on
-- closed numerals even for a symbolic machine state.
def resume (q : Request D) (n : Nat) (pc : Option Nat) (s : Tracked D) :=
  ((walk q n pc s).getD ⟨[], none, s⟩).mem

theorem pause (n) {xs next}
    (cut : Cut q n pc s xs next (fun _ => True))
    (rest : Returns q next (resume q n pc s) ds) : Returns q pc s (xs ++ ds) := by
  unfold resume at rest
  unfold Cut at cut
  cases h : walk q n pc s with
  | none => rw [h] at cut; cases cut.1
  | some u =>
    rw [h] at cut rest
    have eq : u.path = xs := Option.some.inj cut.1
    have endAt : u.pc = next := cut.2.1
    subst xs next
    exact join n h rest

end MVCC.Segments
