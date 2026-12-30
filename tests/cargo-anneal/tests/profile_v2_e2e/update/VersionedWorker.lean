-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import VersionedSegment
import StoreFlow
import WrapperStore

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


-- A MIR drop consumes exactly one step at the caller's depth.
-- The interpreter determines whether the drop faults. Only a
-- successful step can have a continuation at its declared target.
private theorem released {z y : σ} {j path}
    (tail : ReturnBlocks.Worker e id b)
    (observed : EditCheck.release e id j z path = true)
    (seg : Segment e a.service (e.depth z) z y path) :
    Here e id j 0 y := by
  unfold EditCheck.release at observed
  split at observed
  · rename_i f active
    split at observed
    · rename_i body plain source
      split at observed
      · rename_i bb pos
        split at observed
        · rename_i p next op
          simp only [Bool.and_eq_true, Nat.beq_eq] at observed
          obtain ⟨⟨nm, atEnd⟩, rfl⟩ := observed
          have direct : ReturnBlocks.Jump (fun _ => none) bb.terminator next := by
            rw [op]
            exact .destroy
          have once : ∀ w, Next e a.service z w →
              e.depth w = e.depth z ∧ Here e id next 0 w := by
            intro w step
            cases step with
            | tick tick =>
              have motion := tail.motion active source pos atEnd direct (by
                rw [op]
                intro eq
                cases eq)
              rw [tick] at motion
              cases motion with
              | resume top same =>
                exact ⟨top.2, _, top.1, same.regular.trans plain,
                  same.caller.trans nm, same.target, same.first⟩
            | external call _ =>
              obtain ⟨_, _, _, _, _, _, start, _, bodyAt, blockAt, _, raw, _⟩ := call
              cases Option.some.inj (active.symm.trans start)
              cases Option.some.inj (source.symm.trans bodyAt)
              cases Option.some.inj (pos.symm.trans blockAt)
              cases op.symm.trans raw
          cases seg with
          | stop step _ => exact (once _ step).2
          | more step deeper _ =>
            exact False.elim ((Nat.ne_of_lt deeper) (once _ step).1.symm)
        · exact WrapperStore.continued (a := a) tail.push tail.pop observed seg
        · cases observed
      · cases observed
    · cases observed
  · cases observed

private theorem location {op : Direct.Transfer} {z y path t j}
    {u ev ds'}
    (tail : ReturnBlocks.Worker e id b)
    (step : Direct.step b.code pc s = some (t, op))
    (take : Take c q.effect t op es ds j u ev ds')
    (lead : Lead e id pc 0 x z)
    (segment : Segment e a.service (e.depth z) z y path)
    (observed : Resume e id j z t path op) : Here e id j 0 y := by
  cases take with
  | jump | check => exact tail.jump step rfl lead observed segment
  | call | finish =>
    exact WrapperStore.continued (a := a) tail.push tail.pop observed segment
  | drop => exact released (a := a) tail observed segment

theorem toWorker (bodies : Header.Ready e a.service fixed q)
    (all : Publications.Complete q)
    (law : Physical.Law fixed c k q d)
    (pub : a.published = charges q pos) (valid : h.Valid db)
    (tail : ReturnBlocks.Worker e id b)
    (localABI : Worker fixed k d e a db h pos c id b init q input) :
    Descent.Worker fixed k d e a db c id b init q input := by
  refine ⟨?_, localABI.close tail⟩
  intro pc s es ds x t op j u _ _ z reached step take lead
  have advance := localABI.advance _ _ _ _ _ _ _ _ _ _ _ _
    reached step take lead
  refine ⟨tail.advance step take lead, ?_⟩
  intro y path segment
  obtain ⟨localRead, atEntry, stable, versions, next⟩ := advance _ _ segment
  obtain ⟨received, moves, matchBytes⟩ :=
    charge bodies law pub valid reached take segment localRead
  obtain ⟨⟨pre, split, consumed⟩, _⟩ := prior bodies all law pub valid localABI reached
  rw [Publications.stepWrites step take, ← List.append_assoc] at split
  rw [← atEntry] at consumed
  obtain ⟨pay, exactOps⟩ := paid pub valid consumed matchBytes split segment moves versions
  refine ⟨received exactOps, stable, pay, ?_⟩
  rcases next with observed | here
  · exact location (a := a) (q := q) tail step take lead segment observed
  · exact here

end Update.Descent.Versioned
