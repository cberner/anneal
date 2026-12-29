-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitDropSlots

namespace Hit.Drop
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Update Update.Machine

private theorem cut :
    (query.bind fun q => EmptyEdit.record destructor onDrop q [64]) =
      EmptyEdit.execute destructor onDrop 3512 [] (atRemove compact) := by
  have firstSteps := reached
  rw [slots] at firstSteps
  unfold advance at firstSteps
  cases got : query with
  | none => rw [got] at firstSteps; cases firstSteps
  | some q =>
    simp only [got, Option.bind_eq_bind, Option.bind_some] at firstSteps
    unfold EmptyEdit.record
    cases start : destructor.boot q with
    | error => rw [start] at firstSteps; cases firstSteps
    | ok s =>
      simp only [start] at firstSteps
      simp only [Option.bind_some, start]
      exact EmptyEdit.after destructor onDrop firstSteps 3512 []

-- Leave the guard storage in place after calling the destructor.
-- Only the bytes of the borrowed page may have changed.
noncomputable def released : Out :=
  let prev := (query.getD ⟨[], ⟨[]⟩⟩).callerMem
  let bs := (Guard.erased c image 1).map fun a =>
    AllocByte.init (UInt8.ofNat a.toNat) none
  ⟨.unit, ⟨prev.allocations.map fun a =>
    if Nat.beq a.allocId 14 then { a with bytes := bs } else a⟩⟩

private theorem allBytes :
    EmptyEdit.execute destructor onDrop 3512 [] (atRemove compact) =
      some released := by
  redb_kernel_refl

theorem recorded :
    (query.bind fun q => EmptyEdit.record destructor onDrop q [64]) =
      some released :=
  cut.trans allBytes

private noncomputable def contents (v : Out) : Option Bytes :=
  match v.ret with
  | .unit => Memory.buffer v.callerMem (EmptyEdit.ptr 14) 64
  | _ => none

-- Read the entire backing allocation after returning past the
-- destructor. Both read methods reuse that same final memory.
theorem closed : release publicReturn = some (Guard.erased c image 1) := by
  change (query.bind fun q =>
    (EmptyEdit.record destructor onDrop q [64]).bind contents) = _
  rw [← Option.bind_assoc query
    (fun q => EmptyEdit.record destructor onDrop q [64]) contents, recorded]
  redb_kernel_refl

end Hit.Drop
