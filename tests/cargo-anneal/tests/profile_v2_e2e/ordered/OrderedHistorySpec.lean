-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateLawSpec
import RelocSpec

namespace Ordered.History
open Spec

structure Version where
  store : Store
  height : Nat
  root : Option View

noncomputable def Version.rows (s : Version) := Update.rows s.root

def Version.ready (c : Config) (s : Version) :=
  Update.Valid c s.store s.height s.root ∧ s.rows.length < 2 ^ 64

inductive Operation where
  | edit (key : Bytes) (value prior : Option Bytes)
  | relocate

def Operation.rows (cmp : Compare) (xs : List Entry) : Operation → List Entry
  | .edit k v _ => Spec.edit cmp k v xs
  | .relocate => xs

def Operation.answer (xs : List Entry) : Operation → Prop
  | .edit k _ prior => lookup k xs = prior
  | .relocate => True

-- Edits connect the released header to the next store. A relocation uses
-- its effective page map, including pages skipped below an unmapped parent.
inductive Step (fixed : Bool) (c : Config) (cmp : Compare) :
    Version → Operation → Version → Prop where
  | edit {s t k value prior header count}
      (out : Update.Output fixed c cmp s.store s.height s.root k value prior t.store header count)
      (valid : Update.Valid c t.store t.height t.root)
      (root : t.root.map View.root = header.map Prod.fst) :
    Step fixed c cmp s (.edit k value prior) t
  | relocate {s view plan mem}
      (root : s.root = some view)
      (out : Reloc.Result c s.store plan s.height view mem) :
    Step fixed c cmp s .relocate ⟨Reloc.store mem, s.height,
      some (Spec.relocate (Reloc.address plan mem) view)⟩

inductive Runs (fixed : Bool) (c : Config) (cmp : Compare) :
    Version → List Operation → Version → Prop where
  | done {s} : Runs fixed c cmp s [] s
  | next {s op t ops u} : Step fixed c cmp s op t →
    Runs fixed c cmp t ops u → Runs fixed c cmp s (op :: ops) u

def answers (cmp : Compare) : List Entry → List Operation → Prop
  | _, [] => True
  | rows, op :: ops => op.answer rows ∧ answers cmp (op.rows cmp rows) ops

def replay (cmp : Compare) : List Entry → List Operation → List Entry
  | rows, [] => rows
  | rows, op :: ops => replay cmp (op.rows cmp rows) ops

def Determined (fixed : Bool) (c : Config) (cmp : Compare) :=
  ∀ s ops t, s.ready c → Runs fixed c cmp s ops t →
    t.ready c ∧ answers cmp s.rows ops ∧ t.rows = replay cmp s.rows ops

end Ordered.History
