-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineResultSpec
import Init.RCases

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog

def Actual (x : Call.Visit) (r : Result) :=
  answer r.decode r.out.ret = some x.outer.value ∧ r.header = x.outer.cell

theorem actualRead {x : Call.Visit} {r : Result} {fixed db old}
    (actual : Actual x r) (reads : Call.Reads fixed db x.outer.value old) :
    r.Reads fixed db old := by
  have ok := actual.1
  cases old with
  | none =>
    change x.outer.value = success absent at reads
    rw [reads] at ok
    unfold answer at ok
    split at ok
    · rename_i eq; exact eq
    · rename_i raw _
      cases val : r.decode raw with
      | none => rw [val] at ok; cases ok
      | some _ => rw [val] at ok; cases ok
    · cases ok
  | some bytes =>
    obtain ⟨g, returned, read, value⟩ := reads
    rw [returned] at ok
    unfold answer at ok
    split at ok
    · cases ok
    · rename_i raw eq
      cases val : r.decode raw with
      | none => rw [val] at ok; cases ok
      | some tag =>
        rw [val] at ok
        have result : tag = g := by cases ok; rfl
        exact ⟨raw, g, eq, val.trans (congrArg some result), read, value⟩
    · cases ok

theorem actualCell {m : Call.Method} {x : Call.Visit} {r : Result}
    {reply ret old cell} (actual : Actual x r) (done : m.returns x reply ret old cell) :
    r.header = some cell := actual.2.trans done.2.2.2.2.2.2.2.1

theorem actualAbsent {m : Call.Method} {x : Call.Visit} {r : Result}
    {reply ret cell} (actual : Actual x r) (done : m.returns x reply ret absent cell)
    (fixed : Bool) (db : Store) : r.Reads fixed db none :=
  actualRead actual done.2.2.2.2.2.2.2.2

-- Recover the two projected walks and the controller execution from
-- checked annotations. ForwardMap also covers raw runs under local
-- block and page-service contracts.
theorem clients {id m b init stack calls publish post} (both : Both id m b)
    (check : ∀ x r events, Actual x r → m.run b init stack calls publish x → post x r events) :
    Clients id m b init stack calls publish post := by
  have lift : ∀ (σ : Type) (e : Engine σ), Bridge e id m b →
      Client e id m b init stack calls publish post := by
    intro σ e ok
    refine ⟨ok.1, ?_⟩
    intro a service r x abi h replies
    obtain ⟨finished, runs⟩ := ok.2 _ _ _ _ _ abi h
    exact ⟨finished, check x (result a r) r.finish finished.2.2
      (runs _ _ _ replies)⟩
  exact ⟨lift _ _ both.1, lift _ _ both.2⟩

end Update.Machine
