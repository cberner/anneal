-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StoreFlowSpec

namespace EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Update Update.Machine
open Machine.StoreFlow

variable {σ : Type}

def assigns (s : Regs) (p : Direct.Address) (f : Field) :=
  match f, p.path with
  | .result, [] => Nat.beq p.base 0
  | .root, [.deref] => matchesData (s p.base) Public.slot
  | _, _ => false

def assignsValue (s : Regs) (f : Field) : Direct.Statement → Option Data
  | .bind p rhs =>
    if assigns s p f then Direct.evaluate s rhs else none
  | _ => none

-- Read the new value immediately after its assignment. Scan a
-- block twice only when both observed fields change in it.
def written (e : Engine σ) (l : Layout σ) (f : Field) (y : σ) (v : Data) :
    List Direct.Statement → σ → Regs → Bool
  | [], _, _ => false
  | op :: tail, x, s =>
    match e.tick x with
    | .step z =>
      match assignsValue s f op with
      | some w =>
        matchesData (some w) v && matchesData (observe l z f) v &&
          agreeReads (observe l y f) (observe l z f)
      | none =>
        match Direct.instructions s [op] with
        | some t => written e l f y v tail z t
        | none => false
    | _ => false

def origin (e : Engine σ) (l : Layout σ) (b : Direct.Instance)
    (a next : AtBlock σ) (f : Field) :=
  match next.regs (index f) with
  | none => true
  | some v =>
    if matchesData (a.regs (index f)) v then
      agreeReads (observe l next.state f) (observe l a.state f)
    else
      match b.code[a.pc]? with
      | none => false
      | some block => written e l f next.state v block.code a.state a.regs

noncomputable def Worker.links (w : Worker σ) (a next : AtBlock σ)
    (op : Direct.Transfer) :=
  (!Nat.beq a.pc 0 ||
    (a.regs 0).isNone && agreeReads (w.t.view.abi.cell a.state) (a.regs 1000)) &&
  origin w.t.e w.t.view.abi w.b a next .result &&
  match op with
  | .finish _ dst _ => !Nat.beq 1000 dst
  | _ => origin w.t.e w.t.view.abi w.b a next .root

noncomputable def Worker.emptyExit (w : Worker σ) (a : AtBlock σ) :=
  match w.b.code[a.pc]? with
  | some ⟨[], .return_⟩ =>
    !Nat.beq a.pc 0 && (lead w.t.e w.id a.pc 1 0 a.state).isSome
  | _ => false

end EditCheck
