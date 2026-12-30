-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EmptyCase
import ForwardClientSpec

namespace EmptyEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow Public

-- This witness uses the caller allocations in EmptyEdit.call. Check
-- each reborrow and decode the helper itself, including its two
-- marker fields and the release-list witness.
private def loansAt : List Val → Bool
  | [.ptr ⟨some 9, 0, .isize⟩, .ptr ⟨some 9, 88, .isize⟩,
     .ptr ⟨some 9, 64, .isize⟩, .ptr ⟨some 9, 128, .isize⟩] => true
  | _ => false

def handle : Val → Bool
  | .tuple [a, b, c, d, .unit, .unit, .tuple [.unit]] => loansAt [a, b, c, d]
  | _ => false

noncomputable def borrowed (cm : CallerMemory) :
    MirTy × Val → Bool
  | (.ref .mut ty, v) => (Memory.load cm ty v).any handle
  | _ => false

noncomputable abbrev byteValue := Memory.encodedValue

variable {σ : Type}

noncomputable def localVal (e : Engine σ) (x : σ) (i : Nat) : Option Val := do
  let f ← e.active x
  Memory.localValue e.program f (e.memory x) i

-- No local decoders. Even the queue and witness arguments,
-- byte conversion and all call results come from live memory.
noncomputable def witnessCase (e : Engine σ) (id : Nat) (fixed : Bool)
    (c : Config) (f : Merge σ) (input : Query) :
    EditCheck.Case σ :=
  ⟨e, id, fixed, c, input, mergeOnly e f, closed, none, [], .installed⟩

end EmptyEdit

namespace EmptyEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow Public

open EditCheck (Case Worker)

variable {σ : Type} {t : Case σ} {b : Direct.Instance}

def bytes : Bytes := [1, 0, 0, 0, 0, 0, 0, 0]

def empty : Schedule := ⟨[], [], [], none, [], []⟩
def still : Payment.History Unit := ⟨fun _ => (), []⟩

noncomputable def idle (t : Case σ) (b : Direct.Instance) : Worker σ :=
  ⟨t, (Call.cut t.fixed t.c absent bytes).inner.target, b, empty, 200, none⟩

noncomputable def check (t : Case σ) (b : Direct.Instance) :=
  (idle t b).check (Call.cut t.fixed t.c absent bytes)
    (Driver.initial t.c bytes true absent)

noncomputable def adapter (t : Case σ) :=
  t.accountWith (fun _ => ()) (Payment.charges empty t.visible)

def ReadyAt (t : Case σ) (b : Direct.Instance) (q : Schedule) :=
  ∃ x, Memory.Start t.e t.id (Call.cut t.fixed t.c absent bytes) b
    (Driver.initial t.c bytes true absent) emptyStore () q (adapter t) t.pages t.q x ∧
    Caller.Aligned t.e t.id (Call.cut t.fixed t.c absent bytes) b
      (Driver.initial t.c bytes true absent) emptyStore () q (adapter t) t.pages t.f t.q

theorem ready {q : Schedule} (rs : q.requests = []) (idleAt : q.Straight [] [])
    (h : check t b = true) : ReadyAt t b q := by
  have same : q = empty := by
    obtain ⟨es, ds, log, effect⟩ := idleAt
    obtain ⟨noSub, noRoot⟩ := List.append_eq_nil_iff.mp rs
    exact Schedule.eq_of_fields es ds log effect noSub noRoot
  rw [same]
  apply (checker.2 σ Unit (idle t b) _ _ emptyStore still _ h).1
  exact ⟨rfl, rfl, rfl, rfl,
    (fun _ _ _ eq => by cases eq), rfl⟩

end EmptyEdit
