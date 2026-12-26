-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.Concurrency

namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency

/-- A byte key has no symbolic pointer representations inside its slice.
Other bytes of the same allocation may carry provenance. -/
def plain (cm : CallerMemory) (s : PtrVal × UInt64) : Prop :=
  ∀ aid a, s.1.allocId = some aid → findAllocation aid cm.allocations = some a →
    anyByteHasProv ((a.bytes.drop s.1.offsetBytes.toNat).take s.2.toNat) = false

def pair (l r : PtrVal × UInt64) : List Val := [.slicePtr l.1 l.2, .slicePtr r.1 r.2]

/-- One invocation of the safe comparator. The two slices may overlap. -/
def specs : ConcurrentClientSpec where
  minThreads := 1
  harness := fun n _ =>
    { threadEntry := fun _ => 0
      pre := fun cm args => n = 1 ∧ ∃ l r, args = [pair l r] ∧ plain cm l ∧ plain cm r }
  gaps := [.unbridgedSemantics "concurrent_mir_v2"]

def contents (cm : CallerMemory) (s : PtrVal × UInt64) (xs : List UInt8) : Prop :=
  s.2.toNat = xs.length ∧
    ∀ aid a, s.1.allocId = some aid → findAllocation aid cm.allocations = some a →
      (a.bytes.drop s.1.offsetBytes.toNat).take s.2.toNat = xs.map (fun x => .init x none)

noncomputable def result (cm : CallerMemory) (xs ys : List UInt8) : TerminalOut :=
  let ord := match byteListCmp xs ys with
    | .lt => OrderingVal.less
    | .eq => .equal
    | .gt => .greater
  .returned ⟨.ordering ord, cm⟩

def Finishes (p : Program) (s : ConcurrentState) (out : TerminalOut) : Prop :=
  ConcWellFormedFromV2 p s ∧
  (∃ t, ConcReachesV2 p s t ∧ ConcAllFinished t [out]) ∧
  ∀ t outs, ConcReachesV2 p s t → ConcAllFinished t outs → outs = [out]

def exactCompare (p : Program) : Prop :=
  ∃ b, p.bodies = [b] ∧ b.identity = "rust-path-v1::<&[u8] as types::Key>::compare" ∧
    ∀ cm l r, ValidConcurrentEntryArgsV2 p (specs.harness 1 (Nat.le_refl _)) cm [pair l r] →
      plain cm l → plain cm r →
      ∃ xs ys s, contents cm l xs ∧ contents cm r ys ∧
        initConcStateV2 cm [⟨0, b, pair l r⟩] = .ok s ∧
        Finishes p s (result cm xs ys)

end Spec
