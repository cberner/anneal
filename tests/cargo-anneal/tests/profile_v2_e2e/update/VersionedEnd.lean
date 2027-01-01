-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ForwardLaunch
import VersionedWorker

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

private theorem initial (bodies : Header.Ready e a.service fixed q)
    (all : Publications.Complete q)
    (law : Physical.Law fixed c k q d) (pub : a.published = charges q pos)
    (valid : h.Valid db)
    (localABI : Worker fixed k d e a db h pos c id b init q input)
    (first : Spent e a c id b init q input 0 init q.events q.drops q.requests x) :
    pos x = 0 := by
  obtain ⟨⟨rs, split, paid⟩, _⟩ :=
    prior bodies all law pub valid localABI (Publications.remaining all first).1
  rw [← all] at split
  -- Only the prefix length matters here. Subtract the length of
  -- the common suffix to keep this proof on natural numbers.
  have eq := congrArg List.length split
  rw [List.length_append] at eq
  have empty : rs.length = 0 :=
    Nat.add_right_cancel (eq.symm.trans (Nat.zero_add _).symm)
  exact paid.size.trans (by rw [empty])

theorem terminal (bodies : Header.Ready e a.service fixed q)
    (all : Publications.Complete q)
    (law : Physical.Law fixed c k q d) (pub : a.published = charges q pos)
    (valid : h.Valid db)
    (localABI : Worker fixed k d e a db h pos c id b init q input)
    (last : Spent e a c id b init q input pc s [] [] [] x) :
    Returned db c q h (a.state x) ∧ pos x = q.requests.length := by
  obtain ⟨⟨rs, split, paid⟩, same⟩ :=
    prior bodies all law pub valid localABI (Publications.remaining all last).1
  rw [List.flatMap_nil, List.append_nil] at split
  subst rs
  have count := paid.size
  rw [Nat.zero_add] at count
  refine ⟨?_, count⟩
  unfold Returned
  rw [← count]
  exact ⟨paid, same⟩

-- Follow the two public continuations using the given sources of
-- machine steps and helper returns. Carry the exact private version
-- and count through the final pop.
theorem exiting {m : Call.Method} {helper : σ → Prop}
    (bodies : Header.Ready e a.service m.fixed q)
    (all : Publications.Complete q)
    (explains : Explains m.fixed m.config k q d)
    (law : Physical.Law m.fixed m.config k q d) (pub : a.published = charges q pos)
    (valid : h.Valid db)
    (plan : Projected m b init q) (ends : ReturnBlocks.Checked e id m b)
    (run : Caller.Route e a.service x id m helper)
    (here : Current e a.service x id 0 x)
    (localABI : Local k d e a db h pos id m b init q x) :
    ∃ z v cell, AtExit e a id x z v cell ∧
      Returned db m.config q h (a.state z) ∧ pos x = 0 ∧ pos z = q.requests.length := by
  obtain ⟨outer, inner, top, mid, work⟩ := localABI
  obtain ⟨stack, calls, v, executed, es, ds⟩ := plan
  have body := Publications.worker all
    (Descent.toWorker explains (Versioned.toWorker bodies all law pub valid ends.worker work))
  have start : beginAt m m.outer
      (active e a x id m m.outer (fun y => y = x)) x := ⟨.first rfl, here⟩
  obtain ⟨z, atEnd, _, zero, result, count⟩ := Machine.retained
    (keep := fun n st => Returned db m.config q h st ∧ n = q.requests.length)
    (pos := pos) (id := id)
    (inner := active e a x m.outer.target m m.inner
      (CalledFrom e a id m m.outer (fun y => y = x)))
    executed es ds start
    (wrap run.steps run.outer (WrapperStore.Kept.complete outer ends.outer)
      (fun _ h => ⟨.first h.1, h.2⟩))
    (wrap run.steps run.inner (inner.complete ends.inner) (fun _ h => ⟨.first h.1, h.2⟩))
    (Caller.work run.steps run.worker body)
    (top.restrict (fun _ _ _ _ live => live.1))
    (mid.restrict (fun _ _ _ _ live => live.1))
    (fun _ live => initial bodies all law pub valid work live.1)
    (fun pc s x t v root z done step lead => by
      obtain ⟨held, final⟩ := terminal bodies all law pub valid work done.1
      have same := (ends.worker.close step lead).2.2
      exact ⟨held, (congrArg pos same.symm).trans final⟩)
  exact ⟨z, _, _, atEnd, result, zero, count⟩

end Update.Descent.Versioned
