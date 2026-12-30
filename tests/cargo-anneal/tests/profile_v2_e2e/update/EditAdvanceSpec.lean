-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditSegmentSpec
import HeaderFrameSpec
import PaymentSpec

namespace EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete Update Update.Machine

structure AtBlock (σ : Type) where
  pc : Nat
  regs : Regs
  events : List Event
  drops : List Data
  state : σ

-- Reconstruct the final writes from the deletion variant. These
-- inputs carry no proof. The checker must match the actual reply,
-- arguments, resulting root and both logs on the same call.
inductive RootEdit where
  | empty
  | keep (page : Page) (count : Nat)
  | promote (child : Child) (count : Nat)
  | branch (parts : Parts) (target : Page) (count : Nat)
  | leaf (page : Page) (image : Bytes) (ids : List Nat)
      (single : Bool) (target : Page)

structure Stamp where
  reply : Data
  count : Nat
  root : Data
  writes : List Event

def stampLeaf (a : Cut) (sel : Data) : Stamp :=
  let c := a.c
  let kw := Event.call Site.keyWidth [] (width c.keyWidth)
  let vw := Event.call Site.valueWidth [] (width c.valueWidth)
  let count := Event.call Site.pairCount [a.rd] (.word a.n)
  let del := Event.call Site.removedCount [sel] (.word a.ids.length)
  let n := a.kept
  ⟨pendingLeaf a.page sel, n, present (header a.q 999 n),
    [kw, vw, .call Site.newLeafView
       [.bytes a.page, width c.keyWidth, width c.valueWidth] a.rd,
     count, del, kw, vw, newLeaf c n, Finish.push a sel,
     .call Site.buildLeaf [leafBuilder] (success (writable a.q)),
     count, del, .call Site.builtNumber [writable a.q] (num a.q),
     setRoot a.q 999 n]⟩

-- Indices refer to the original page. Check ordering and bounds
-- before emitting the corresponding selector.
def selected (n : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | lo, i :: is => decide (lo ≤ i) && decide (i < n) && selected n (i + 1) is

def stamp (c : Config) : RootEdit → Option Stamp
  | .empty => some ⟨gone, 0, absent, []⟩
  | .keep p n => some ⟨subtree p, n, present (header p 999 n), [setRoot p 999 n]⟩
  | .promote x n =>
    let sum := x.2.toNat
    some ⟨collapse x.1 sum, n, present (header x.1 sum n), [setRoot x.1 sum n]⟩
  | .branch b p n => some ⟨b.result, n, present (header p 999 n),
      b.construct c p ++ [setRoot p 999 n]⟩
  | .leaf p image ids single q =>
    let a : Cut := ⟨c, p, image, ids, q⟩
    if ids.length ≤ a.n ∧ !ids.isEmpty && selected a.n 0 ids then
      match single, ids with
      | true, [i] => some (stampLeaf a (one i))
      | false, _ => some (stampLeaf a (many ids))
      | _, _ => none
    else none

structure Worker (σ : Type) where
  raw : Case σ
  id : Nat
  b : Direct.Instance
  q : Schedule
  fuel : Nat
  edit : Option RootEdit

namespace Worker

variable {σ : Type}

-- Only the schedule being checked can supply the destination of the
-- new guard. Ignore any writes in a standalone frame test.
def t (w : Worker σ) := { w.raw with writes := w.q.requests }

def planned (w : Worker σ) := w.edit.bind (stamp w.t.c)

-- The finish call commits a header. Compare both the full callback
-- transcript and the shorter store trace with the same raw steps.
noncomputable def commit (w : Worker σ) (z : σ) (t : Regs) (es : List Event)
    (ds xs : List Data) (dst j : Nat) : Option (AtBlock σ × List (σ × σ)) :=
  match w.planned, es, w.t.trail (w.t.e.depth z) w.fuel z with
  | some st, .call label args v :: tail, some (y, path) =>
    if expected Site.finish xs label args &&
        matchesData (some v) (success unit) &&
        argumentsAt w.t.e w.t.view.abi z (invokes w.t.fixed Site.finish) xs &&
        compare xs [helper w.t.c, st.reply, .word st.count] &&
        matchesData (w.t.view.abi.reg y dst) (success unit) &&
        matchesData (w.t.view.abi.cell y) st.root &&
        matchesData w.q.effect st.root &&
        path.all w.t.view.abi.valid &&
        events (path.flatMap w.t.view.abi.replay) w.q.finish &&
        events (path.flatMap w.t.view.abi.write) st.writes &&
        w.t.control (callback w.t.e w.id dst j z path) then
      some (⟨j, Direct.set (Direct.set t 1000 (some st.root)) dst (some (success unit)),
        tail, ds, y⟩, path)
    else none
  | _, _, _ => none

-- A jump or a successful assertion takes a single interpreter step.
-- Both routes check the result after a core operation. The installed
-- route also checks the operand before a conditional jump.
-- Take.check supplies the assertion's proposition.
noncomputable def localStep (w : Worker σ) (z : σ) (t : Regs)
    (es : List Event) (ds : List Data) (j : Nat) :
    Option (AtBlock σ × List (σ × σ)) :=
  match advance w.t.e z with
  | some y =>
    if w.t.control (Caller.workerSwitch w.t.e z t) &&
        Nat.beq (w.t.e.depth y) (w.t.e.depth z) && w.t.core z y t then
      some (⟨j, t, es, ds, y⟩, [(z, y)])
    else none
  | none => none

noncomputable def transfer (w : Worker σ) (z : σ) (t : Regs)
    (es : List Event) (ds : List Data) :
    Direct.Transfer → Option (AtBlock σ × List (σ × σ))
  | .jump j | .check _ j => w.localStep z t es ds j
  | .call id xs dst j =>
    match es, w.t.trail (w.t.e.depth z) w.fuel z with
    | .call label args v :: tail, some (y, path) =>
      if expected id xs label args &&
          argumentsAt w.t.e w.t.view.abi z (invokes w.t.fixed id) xs &&
          matchesData (w.t.view.abi.reg y dst) v &&
          w.t.control (!Nat.beq id Site.newRoot ||
            Header.observed w.t.e w.t.view.abi xs dst y path) &&
          w.t.control (callback w.t.e w.id dst j z path) then
        some (⟨j, Direct.set t dst (some v), tail, ds, y⟩, path)
      else none
    | _, _ => none
  | .drop v j =>
    match ds, w.t.trail (w.t.e.depth z) w.fuel z with
    | d :: rest, some (y, path) =>
      if compare [d] [v] && w.t.discards z v &&
          w.t.control (release w.t.e w.id j z path) then
        some (⟨j, t, es, rest, y⟩, path)
      else none
    | _, _ => none
  | .finish xs dst j => w.commit z t es ds xs dst j
  | .done .. => none

end Worker
end EditCheck
