-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishRun
namespace MVCC.PublishRun.Client
open TagRun ControllerPath

-- Commit can visit more than eighty blocks. Compute the same switch
-- operands with a tail call so the ordinary kernel limit suffices.
private def order : List Visit → List Nat → List Nat
  | [], ds => ds.reverse
  | v :: vs, ds => match fork v.block.edge v.value with
    | none => order vs ds
    | some n => order vs (n :: ds)

private theorem agrees (vs : List Visit) (ds) :
    order vs ds = ds.reverse ++ decisions vs := by
  induction vs generalizing ds with
  | nil => simp [order, decisions]
  | cons v vs ih =>
    cases h : fork v.block.edge v.value <;>
      simp [order, decisions, h, ih, List.append_assoc]

private def fast (c : Case) :=
  let out := drive (ReplayDevice.lift (device c.request) State.sites contact)
    c.body 112 (some 0) (ReplayDevice.start (start c.request)) []
  out.map (fun x => (order x.1 [], report x.2.data)) = some (c.path, c.expected)

private theorem passes (c : Case) (h : fast c) : c.passes := by
  simp only [fast, agrees, List.reverse_nil, List.nil_append] at h
  exact h

private theorem normal (force two shrunk : Bool) :
    (success (some force) two shrunk).passes := by
  cases force <;> cases two <;> cases shrunk <;> apply passes <;> rfl

theorem successful (cfg : Outcome.Policy) :
    (success cfg.shrink cfg.two cfg.shrunk).passes := by
  obtain ⟨shrink, two, shrunk, valid⟩ := cfg
  cases shrink with
  | some force => exact normal force two shrunk
  | none =>
    cases shrunk
    · change (success none two false).passes
      cases two <;> apply passes <;> rfl
    · cases valid rfl

private theorem ordinary (two : Bool) (e : Publication.Error)
    (step : Reachable ⟨none, two, false, fun h => by cases h⟩ e) :
    (failure ⟨⟨none, two, false, fun h => by cases h⟩, e, step⟩).passes := by
  cases e <;> cases two <;> first
    | (change false = true at step; cases step)
    | (apply passes; rfl)

private def Covers (e : Publication.Error) :=
  ∀ (force two shrunk : Bool) (step : Reachable ⟨some force, two, shrunk, fun _ => rfl⟩ e),
    (failure ⟨⟨some force, two, shrunk, fun _ => rfl⟩, e, step⟩).passes

private theorem before : Covers .check ∧ Covers .shrink ∧ Covers .hold1 ∧ Covers .disk1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro force two shrunk step <;>
    cases force <;> cases two <;> cases shrunk <;> apply passes <;> rfl

private theorem flushed : Covers .flush1 := by
  intro force two shrunk step
  change two = true at step
  subst two
  cases force <;> cases shrunk <;> apply passes <;> rfl

private theorem hold2 : Covers .hold2 := by
  intro force two shrunk step
  cases force <;> cases two <;> cases shrunk <;> apply passes <;> rfl

private theorem disk2 : Covers .disk2 := by
  intro force two shrunk step
  cases force <;> cases two <;> cases shrunk <;> apply passes <;> rfl

private theorem flush2 : Covers .flush2 := by
  intro force two shrunk step
  cases force <;> cases two <;> cases shrunk <;> apply passes <;> rfl

private theorem resized : Covers .resize := by
  intro force two shrunk step
  change shrunk = true at step
  subst shrunk
  cases force <;> cases two <;> apply passes <;> rfl

private theorem attempt (e : Publication.Error) : Covers e := by
  cases e with
  | check => exact before.1
  | shrink => exact before.2.1
  | hold1 => exact before.2.2.1
  | disk1 => exact before.2.2.2
  | flush1 => exact flushed
  | hold2 => exact hold2
  | disk2 => exact disk2
  | flush2 => exact flush2
  | resize => exact resized

theorem failed (f : Fault) : (failure f).passes := by
  obtain ⟨⟨shrink, two, shrunk, valid⟩, e, step⟩ := f
  cases shrink with
  | some force => exact attempt e force two shrunk step
  | none =>
    cases shrunk with
    | false => exact ordinary two e step
    | true => cases valid rfl

-- A requested shrink can return false. Even a failing storage
-- resize reply must then be unobservable.
example : ({ success (some false) true false with
    request := driver (some false) true false (some 101) } : Case).passes := by
  apply passes
  rfl

-- A resize failure after the second flush cannot be replayed as
-- an installation under the same policy and positive shrink result.
def resize : Fault := ⟨⟨some false, true, true, fun _ => rfl⟩, .resize, rfl⟩

theorem late (law : PublishRun.Law) {t} (ran : (failure resize).Seen t) :
    ¬ (success (some false) true true).Seen t := by
  intro good
  have left := ((law.2 resize).1.2.1 t).mpr ran
  have right := ((law.1 ⟨some false, true, true, fun _ => rfl⟩).2.1 t).mpr good
  cases left.2.symm.trans right.2

end MVCC.PublishRun.Client
