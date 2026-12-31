-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutOpenRun

namespace MutCursor
open Spec
open Scan (Data ok absent present flag)

variable {a : Profile} {i : Image} {pos next : Data} {l r : List Entry}
variable {allow : Permit} {desc : Bool} {h : Home} {log : List Event} {e : Error}

theorem OpenedRun.ran (opened : OpenedRun a i allow pos l r desc h log) :
    Body .openRun (clean i.root pos) [direction desc] accepted
      (h.cursor i desc []) log := by
  obtain ⟨anchor, rfl, rfl, _, _, _, front, back, rfl⟩ := opened
  obtain ⟨_, _, _, go, save, rfl⟩ := front.ran
  obtain ⟨_, _, _, prev, keep, rfl⟩ := back.ran
  have same : (h.live desc []).before = h.front := by
    cases desc <;> simp [InsertRun.State.before, Home.front, Home.live]
  unfold Home.cursor running payload
  rw [same]
  exact record_keys go save prev keep (anchor.fill desc)

theorem OpenFault.ran (fail : OpenFault a i allow pos l r e next log) (desc : Bool) :
    Body .openRun (clean i.root pos) [direction desc] e.result
      (clean i.root next) log := by
  cases fail with
  | right visit => exact right_error desc (stopped (.fault e) visit.ran false)
  | left peek visit =>
    obtain ⟨_, _, _, go, save, rfl⟩ := peek.ran
    exact left_error desc go save (stopped (.fault e) visit.ran false)

theorem OpenFault.unreliable (fail : OpenFault a i reliable pos l r e next log) :
    False := by
  cases fail with
  | right visit | left _ visit => exact visit.unreliable

theorem normalize (valid : Valid a i) (path : At a i pos l r) :
    (∃ h log, OpenedRun a i allow pos l r desc h log) ∨
    ∃ next log, OpenFault a i allow pos l r e next log := by
  cases sample (allow := allow) (d := .right) (e := e) valid path with
  | inr fail =>
    obtain ⟨_, _, visit⟩ := fail
    exact .inr ⟨_, _, .right visit⟩
  | inl good =>
    obtain ⟨_, _, front, here⟩ := good
    cases sample (allow := allow) (d := .left) (e := e) valid here with
    | inr fail =>
      obtain ⟨_, _, visit⟩ := fail
      exact .inr ⟨_, _, .left front visit⟩
    | inl good =>
      obtain ⟨_, _, prev, there⟩ := good
      obtain ⟨h, anchor, rfl, left, right⟩ := prev.recover there
      exact .inl ⟨h, _, anchor, left, right, _, _, _, front, prev, rfl⟩

theorem normalizing : Normalizing := by
  intro a i valid pos l r path allow desc e
  cases normalize (allow := allow) (desc := desc) (e := e) valid path with
  | inl yes =>
    obtain ⟨_, _, opened⟩ := yes
    exact .inl ⟨_, _, opened, Run.returns opened.ran⟩
  | inr no =>
    obtain ⟨_, _, fail⟩ := no
    exact .inr ⟨_, _, fail, Run.returns (fail.ran desc)⟩

end MutCursor
