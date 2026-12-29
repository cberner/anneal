-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplaceEnd
import ReplaceTree

namespace Replace
open Trusted.Framework Trusted.MirSemantics Update.Machine Spec
open WriterPage (page)

-- Exercise a returning insert over three rows, independently of
-- the recursive simulation interface. The returned guard owns the
-- old bytes. It needs neither a page service nor a later removal.
def Observed (out : Out) : Prop :=
  out = published ∧
  Memory.value EmptyEdit.closed (fun _ => none) out = some (some (little 8 9)) ∧
  Memory.owed EmptyEdit.closed out = some none ∧
  Memory.root engine.program 7 input out.callerMem = some (some ⟨page, 999, 3⟩) ∧
  Memory.buffer out.callerMem (EmptyEdit.ptr 14) 64 = some result ∧
  Update.Output true Hit.c compareWords Hit.db 0 (some Hit.tree)
    Hit.key (some value) (some (little 8 9)) store (some (page, 999)) 3

private theorem checked : Observed published := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, updated⟩ <;> redb_kernel_refl

-- No successful execution or service trace is assumed. The prefix
-- and suffix meet at the full machine state, including dead storage.
theorem exercise :
    Caller.invoke engine resume input 6040 = some published ∧
    Caller.heights engine resume input 6040 = true ∧
    (∃ n, ∀ k, Caller.invoke engine resume input (n+k) = some published) ∧
    (∀ k v, Caller.invoke engine resume input k = some v → Observed v) ∧
    ∃ x, engine.initial input x ∧
      EmptyEdit.Calls engine resume published (reads ++ writes) x ∧
      Run engine (Caller.serve engine resume) (.done (.returned published)) x ∧
      ∀ v, Run engine (Caller.serve engine resume) (.done (.returned v)) x →
        Observed v := by
  have entry := reached
  unfold before at entry
  cases boot : engine.boot input with
  | error => rw [boot] at entry; cases entry
  | ok x =>
    rw [boot] at entry
    have full := (EmptyEdit.after engine resume entry 3600 writes).trans last
    obtain ⟨trace, halt, levels⟩ := EmptyEdit.inspect full
    unfold Caller.invoke Caller.heights
    rw [boot]
    refine ⟨halt, levels, Caller.finite trace.run, ?_, x, boot, trace, trace.run, ?_⟩
    · intro k v ok
      rw [trace.agrees (Caller.sound ok)]
      exact checked
    · intro v run
      rw [trace.agrees run]
      exact checked

end Replace
