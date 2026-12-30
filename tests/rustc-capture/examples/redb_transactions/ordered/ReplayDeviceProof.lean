-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplayDeviceClient
import MirEvalProof
import TypedPathProof

namespace MVCC.ReplayDevice
open ControllerPath MirEval MirView

variable {M S : Type} {d : Device M} {x y : Tracked M}

theorem value {a n} (h : scalar d x a = some n) :
    d.scalar x.data a = some n ∧ Flow.possible (operand x.env a) n = true := by
  simp only [scalar, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨k, read, test⟩ := h
  split at test
  · cases test
    exact ⟨read, by assumption⟩
  · cases test

variable [DecidableEq S] {read : M → S} {act : Service S}

theorem latest {α : Type} (writes : Assignments α) (initial : Nat → α) (i : Nat) (v : α) :
    resolve ((i, v) :: writes) initial =
      fun j => bif j == i then v else resolve writes initial j := by
  funext j
  simp only [resolve, List.lookup]
  cases j == i <;> rfl

def advanceEnv (pc : Nat) (e : Flow.Env) : Instruction → Flow.Env
  | .statement s => update e s
  | .edge t => bindResult e pc t

theorem advanced (pc writes op) :
    advanceEnv pc (resolve writes .input) op = resolve (advance pc writes op) .input := by
  cases op with
  | statement s =>
    cases s with
    | assign p expr =>
      obtain ⟨i, fields⟩ := p
      cases fields
      · exact (latest _ _ _ _).symm
      · rfl
    | _ => rfl
  | edge t =>
    cases t with
    | call => exact (latest _ _ _ _).symm
    | _ => rfl

theorem performed {pc op}
    (h : (lift d read act).machine.perform pc op x y) :
    d.machine.perform pc op x.data y.data ∧
    holds (advanceEnv pc x.env op) y ∧
    response pc x.env (event d x.data op) act (read x.data) = some (read y.data) := by
  cases x
  simp only [Device.machine, lift, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨z, step, test⟩ := h
  split at test
  · cases test
    exact ⟨step, advanced _ _ _, by assumption⟩
  · cases test

theorem model : Models (lift d read act).machine holds := by
  constructor
  · rintro _ x a n k rfl lit read
    have agrees := (value read).2
    rw [lit] at agrees
    exact eq_of_beq agrees
  · rintro _ pc s x y rfl effect
    exact (performed effect).2.1
  · rintro _ pc t x y rfl effect
    exact (performed effect).2.1

theorem successor {t n p}
    (go : Successor (lift d read act).machine x t n p) :
    Successor d.machine x.data t n p ∧ branch d x.data t = n := by
  cases go with
  | jump => exact ⟨.jump, rfl⟩
  | drop => exact ⟨.drop, rfl⟩
  | call => exact ⟨.call, rfl⟩
  | done => exact ⟨.done, rfl⟩
  | check h => exact ⟨.check (value h).1, rfl⟩
  | branch h => exact ⟨.branch (value h).1, (value h).1⟩

theorem eraseList {pc ss} (s : Statements (lift d read act).machine pc x ss y) :
    Statements d.machine pc x.data ss y.data := by
  induction s with
  | nil => exact .nil
  | cons first rest ih => exact .cons (performed first).1 ih

theorem eraseRun {b pc vs} (r : Run b (lift d read act).machine pc x vs y) :
    Run b d.machine pc x.data vs y.data := by
  induction r with
  | endAt => exact .endAt
  | block found body go edge tail ih =>
    exact .block found (eraseList body) (successor go).1 (performed edge).1 ih

theorem frame : Frame (action (lift d read act).machine holds)
    (fun s => read s.data) act := by
  intro pc e v x y applied
  have result : response pc e v act (read x.data) = some (read y.data) := by
    cases v with
    | change s =>
      obtain ⟨start, op⟩ := applied
      rw [show e = x.env from start]
      exact (performed op).2.2
    | transfer t k =>
      obtain ⟨start, op, n, p, go, rfl⟩ := applied
      rw [show e = x.env from start, ← (successor go).2]
      exact (performed op).2.2
  unfold response at result
  cases obs : visible pc e v with
  | none => rw [obs] at result; exact Option.some.inj result
  | some a => rw [obs] at result; exact result

theorem mapFrame {X A B : Type} {op : Primitive X} {f : X → A}
    {left : Service A} {right : Service B} (map : A → B)
    (consistent : ∀ a e a', left a e = some a' → right (map a) e = some (map a'))
    (ok : Frame op f left) : Frame op (fun s => map (f s)) right := by
  intro pc e v x y applied
  have step := ok _ _ _ _ _ applied
  cases obs : visible pc e v with
  | none => rw [obs] at step; exact congrArg map step
  | some a => rw [obs] at step; exact consistent _ _ _ step

theorem law : Law := by
  intro b name p link M S eq d read act x n vs y ran
  have r := (MirEval.sound ran).1
  have raw := eraseRun r
  have adm : TypedPath.Admitted b (actual d read act x vs y) := ⟨model, rfl, r⟩
  exact ⟨raw, fun _ _ w => TypedPath.samePath (deterministic d) w raw,
    frame, (TypedPath.law _ _ _ link _ _ adm).2.1⟩

end MVCC.ReplayDevice
