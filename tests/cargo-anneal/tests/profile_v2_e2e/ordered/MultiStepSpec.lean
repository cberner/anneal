-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiRangeSpec
import GuardExitSpec

namespace TableProgress
open Dispatch TableApi

-- Some calls mutate the receiver directly as well as returning a value.
-- Check the register that holds self on the same exit, not just a change
-- in an auxiliary counter. The callee behind a borrowed handle has its
-- own separate transition. Aborts and failed assertions have no rule.
inductive Written (m : Method) (v self : Data) (last : State) :
    Nat → Regs → State → Prop where
  | same {pc s r t} (eq : ∀ i, s i = r i) (rest : Written m v self last pc r t) :
      Written m v self last pc s t
  | done {pc s t r} (n : Nat) (ret : part m n pc s t = some (.exit v r last))
      (write : r 1 = some self) : Written m v self last pc s t
  | more {pc s t next r u} (n : Nat) (step : part m n pc s t = some (.pause next r u))
      (rest : Written m v self last next r u) : Written m v self last pc s t
  | yes {pc s t p next other r u} (n : Nat)
      (step : part m n pc s t = some (.test p (some next) other r u))
      (guard : p) (rest : Written m v self last next r u) : Written m v self last pc s t
  | no {pc s t p other next r u} (n : Nat)
      (step : part m n pc s t = some (.test p other (some next) r u))
      (guard : ¬p) (rest : Written m v self last next r u) : Written m v self last pc s t

def Writes (m : Method) (vs : List Data) (es : List TableApi.Event) (v self : Data) :=
  vs.length = Mir.arity m ∧ Written m v self ⟨[], es.reverse⟩ 0 (init vs)
    ⟨es.map TableApi.Event.result, []⟩

-- The self value consumed by the implicit Drop terminator is the
-- returned loan, not a copy of the receiver at function entry.
def DropSite (m : Method) (before : Data) (e : TableApi.Event) (out after : Data) :=
  (Mir.code m)[1]? = some ⟨[.dead 2], .drop ⟨1, []⟩ false 2⟩ ∧
  ∃ frame, part m 1 0 (init [before]) ⟨[e.result], []⟩ =
      some (.pause 1 frame ⟨[], [e]⟩) ∧ frame 0 = some out ∧ frame 1 = some after

end TableProgress

namespace TableProgress.Multi
open Spec Dispatch Point TableApi

-- The opaque page and allocation handles are the same throughout the
-- walk. Removing an entire group can leave pages for deferred freeing.
structure Pool where
  retired : List Data
  list : Data
  tracker : Data
  allocator : Data

def Pool.slot (p : Pool) (x : Data) := if p.retired.isEmpty then absent else present x

def values (p : Pool) (inner : Data) (n : Nat) := Data.fields
  [present inner, .word n, p.slot p.list, p.tracker, .vector p.retired,
    transaction, p.slot p.allocator, unit]

def persistent (x : Data) := Data.fields [x, transaction]

def metadata (v : Data) (n : Nat) :=
  Run .multiLen [v] [] (.word n) ∧ Run .ownedMultiLen [persistent v] [] (.word n) ∧
  Run .multiEmpty [v] [] (.test (n = 0)) ∧
  Run .ownedMultiEmpty [persistent v] [] (.test (n = 0))

def member : Scan.Side → Method
  | .front => .multiNext
  | .back => .multiBack

def keepMember : Scan.Side → Method
  | .front => .ownedMultiNext
  | .back => .ownedMultiBack

def callMember : Scan.Side → Service
  | .front => .multiNext
  | .back => .multiBack

-- Bind the borrowed result to the exact service answer used by the
-- owned wrapper. Only a yielded item takes a transaction reference.
def Both (p : Pool) (inner next : Data) (d : Scan.Side) (n after : Nat)
    (calls : List TableApi.Event) (out lasting : Data) (leases : List TableApi.Event) :=
  let v := values p inner n
  let u := values p next after
  metadata v n ∧ Writes (member d) [v] calls out u ∧
    Writes (keepMember d) [persistent v] (⟨callMember d, [v], .fields [out, u]⟩ :: leases)
      lasting (persistent u)

def yields (p : Pool) (inner next : Data) (d : Scan.Side) (n : Nat)
    (calls : List TableApi.Event) (guard : Data) :=
  Both p inner next d (n + 1) n calls (present (Point.ok guard))
    (present (Point.ok (persistent guard))) [TableApi.retain]

def unchanged (p : Pool) (inner : Data) (d : Scan.Side) (n : Nat)
    (op : Service) (input out : Data) :=
  Both p inner inner d n n [⟨op, [input], out⟩] out out []

end TableProgress.Multi
