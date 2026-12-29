-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableDischarge
import PlanRead

namespace Update.Table
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {db : Direct.Backend τ} {s : Snapshot τ} {f : Feed.Supply}
    {k : Bytes} {v : Option Bytes} {root : Option Child} {n : Nat}
variable {i : ServiceCall σ τ} {out : Out} {q : Schedule}
    {ins del : Direct.Instance}

theorem ServiceCall.finished {id m b init x post start}
    (launch : Launch id m b init db x q post)
    (chosen : Plan.Installed id i.e) (boot : i.e.initial i.input start)
    (boundary : Caller.External i.e i.adapter.service)
    (localABI : Caller.Connected i.e id m b init db x q i.adapter i.pages i.input start)
    (raw : Machine.Run i.e i.adapter.service (.done (.returned out)) start) :
    let held := i.adapter.held out.callerMem
    Direct.Run db m.config x q.requests held ∧
      post held (Memory.result i.pages i.e.program id i.input out) ∧
      Memory.Observes i.e.program id m.fixed i.pages i.input (db.read held) out := by
  have back : Caller.ByService i.e id m b init db x q post := by
    generalize i.e = e at chosen ⊢
    cases chosen with
    | ordinary => exact launch.2.2.2.1
    | tagged => exact launch.2.2.2.2
  exact back _ _ _ _ boot boundary localABI _ raw

-- Build the result from the observed root and actual publication
-- stream. The update law, including the count, holds after every
-- release. A single witness is enough to read the count at return.
theorem completed {owed pending}
    (contract : db.Contract c) (ok : Ready db c s)
    (written : Direct.Run db c s.version q.requests (i.adapter.held out.callerMem))
    (observed : Memory.Observes i.e.program (entry fixed v) fixed i.pages i.input
      (db.read (i.adapter.held out.callerMem)) out)
    (saved : (Memory.result i.pages i.e.program (entry fixed v) i.input out).Reads
      fixed (db.read (i.adapter.held out.callerMem)) (lookup k (rows s.tree)))
    (head : (Memory.result i.pages i.e.program (entry fixed v) i.input out).header =
      some (RemovePath.endRoot n root))
    (debt : Memory.owed i.pages out = some owed)
    (charge : Deferred k (lookup k (rows s.tree)) owed pending)
    (prepared : Reach.Ready c s.directory (db.read s.version)
      (q.requests ++ pending) root)
    (progress : ∃ y, Release db c (i.adapter.held out.callerMem) owed y)
    (closing : GuardDrop fixed c db (i.adapter.held out.callerMem)
      k (lookup k (rows s.tree)) i.pages out owed)
    (effect : ∀ y, Release db c (i.adapter.held out.callerMem) owed y →
      Direct.Run db c (i.adapter.held out.callerMem) pending y ∧
      Output fixed c cmp (db.read s.version) s.height s.tree k v
        (lookup k (rows s.tree)) (db.read y) root n) :
    Outcome fixed c cmp db s k v q i out := by
  have ⟨y, drop⟩ := progress
  have done := (effect y drop).2
  have size := Plan.measured done
  have encoded : RemovePath.endRoot n root =
      Memory.encode (Plan.Trial.headerAt root n) := by cases root <;> rfl
  rw [encoded] at head
  obtain ⟨value, count⟩ := observed.2.1 _ head
  obtain ⟨_, _, _, len, _, _, change⟩ := done
  refine ⟨written, observed.1 _ saved, root, n, owed, value,
    count.trans (congrArg some size), ?_, debt, ⟨progress, closing⟩, ?_⟩
  · rw [← len]
    exact change.length
  intro after release
  obtain ⟨run, post⟩ := effect after release
  exact continued contract ok written prepared charge run post

theorem immediate
    (contract : db.Contract c) (ok : Ready db c s)
    (written : Direct.Run db c s.version q.requests (i.adapter.held out.callerMem))
    (observed : Memory.Observes i.e.program (entry fixed v) fixed i.pages i.input
      (db.read (i.adapter.held out.callerMem)) out)
    (saved : (Memory.result i.pages i.e.program (entry fixed v) i.input out).Reads
      fixed (db.read (i.adapter.held out.callerMem)) (lookup k (rows s.tree)))
    (head : (Memory.result i.pages i.e.program (entry fixed v) i.input out).header =
      some (RemovePath.endRoot n root))
    (debt : Memory.owed i.pages out = some none)
    (prepared : Reach.Ready c s.directory (db.read s.version) q.requests root)
    (effect : Output fixed c cmp (db.read s.version) s.height s.tree k v
      (lookup k (rows s.tree)) (db.read (i.adapter.held out.callerMem)) root n) :
    Outcome fixed c cmp db s k v q i out := by
  refine completed (pending := []) contract ok written observed saved head debt rfl
    ?_ ⟨_, rfl⟩ (quietDrop debt) ?_
  · rw [List.append_nil]
    exact prepared
  · intro after drop
    change after = i.adapter.held out.callerMem at drop
    subst after
    exact ⟨.nil _, effect⟩

end Update.Table
