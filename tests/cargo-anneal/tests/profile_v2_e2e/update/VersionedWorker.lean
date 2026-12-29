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


theorem toWorker (all : Publications.Complete q)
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
    charge law pub valid reached take segment localRead
  obtain ⟨⟨pre, split, consumed⟩, _⟩ := prior all law pub valid localABI reached
  rw [Publications.stepWrites step take, ← List.append_assoc] at split
  rw [← atEntry] at consumed
  obtain ⟨pay, exactOps⟩ := paid pub valid consumed matchBytes split segment moves versions
  exact ⟨received exactOps, stable, pay, next⟩

end Update.Descent.Versioned
