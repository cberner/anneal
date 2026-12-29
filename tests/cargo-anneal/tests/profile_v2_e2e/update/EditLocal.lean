-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditWitness
import Init.Data.List.TakeDrop

namespace EditCheck.Witness
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Update.Machine.Caller Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {a : Adapter σ τ} {h : Service σ}
  {id pc i d : Nat} {x y z : σ} {path : List (σ × σ)} {s : Regs}
  {m : Call.Method} {l : Call.Layer} {enter input : σ → Prop} {due : Bool}
  {b : Direct.Instance} {q : Schedule} {db : Direct.Backend τ}
  {c : Config} {init : Regs} {es : List Event} {ds : List Data}
  {rs : List Request} {live : WorkerInv σ}

def WorkerMarked (e : Engine σ) (id : Nat) (live : WorkerInv σ) :=
  ∀ pc s es ds rs x, live pc s es ds rs x → Here e id pc 0 x

theorem leftover {due : List Request} {pending : List Request}
    (full : rs = due ++ pending) : rs.drop due.length = pending := by
  rw [full, List.drop_left]

theorem current (one : Determinate e a.service)
    (ok : Controller e a db c id b q live)
    (initial : ∀ x, input x → live 0 init q.events q.drops q.requests x)
    (p : Spent e a c id b init q input pc s es ds rs x) :
    live pc s es ds rs x := by
  induction p with
  | first start => exact initial _ start
  | step _ op take path segment ih =>
    obtain ⟨_, _, _, _, pre, run, _, pay, next⟩ :=
      ok.advance _ _ _ _ _ _ _ _ _ _ _ _ ih op take
    cases sameEnd pre path
    cases (samePath one run segment).1
    rw [leftover pay.2.2.2]
    exact next

theorem worker (one : Determinate e a.service)
    (ok : Controller e a db c id b q live)
    (initial : ∀ x, input x → live 0 init q.events q.drops q.requests x)
    (marked : WorkerMarked e id live) :
    WorkerABI e a db c id b init q input := by
  constructor
  · intro pc s es ds rs x t op j u tail rest z p step take path
    obtain ⟨_, _, _, _, pre, run, received, paid, next⟩ :=
      ok.advance _ _ _ _ _ _ _ _ _ _ _ _ (current one ok initial p) step take
    cases sameEnd pre path
    refine ⟨stays one run, ?_⟩
    intro y log segment
    obtain ⟨rfl, rfl⟩ := samePath one run segment
    rw [leftover paid.2.2.2]
    exact ⟨received, paid, marked _ _ _ _ _ _ next⟩
  · intro pc s rs x t v root z p step path
    obtain ⟨_, pre, rest⟩ := ok.close _ _ _ _ _ _ _ (current one ok initial p) step
    cases sameEnd pre path
    exact rest

theorem both {outer inner : WrapperInv σ}
    (one : Determinate e a.service)
    (atEntry : beginAt m m.outer outer x)
    (first : Wrapper e a id m m.outer outer (beginAt m m.inner inner))
    (second : Wrapper e a m.outer.target m m.inner inner
      (live 0 init q.events q.drops q.requests))
    (last : Controller e a db m.config m.inner.target b q live)
    (mo : Marked e id outer) (mi : Marked e m.outer.target inner)
    (mw : WorkerMarked e m.inner.target live) :
    Started m init b q e a id db x ∧ Local e a db id m b init q x := by
  have home : ∀ y, y = x → beginAt m m.outer outer y :=
    fun _ eq => eq.symm ▸ atEntry
  have child := enters one first home
  exact ⟨⟨outer, inner, live, atEntry, first, second, last⟩,
    layer one first home mo, layer one second child mi,
    worker one last (enters one second child) mw⟩

end EditCheck.Witness
