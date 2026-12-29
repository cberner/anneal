-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PhysicalSpec
import PublishRootSpec
import EditAdvanceSpec

namespace Update.Descent.Finisher
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open PlanDelete
open Direct.Replay (Ended tick)
open Direct (newHeader)

variable {σ τ : Type}

-- The leaf input, reservation and initial header are fixed before
-- checking the return. Neither the root nor the reply is an input.
structure Supply where
  job : RemovePath.Job
  grant : Rebuild.Grant
  before : Data

def Supply.Ready (src : Supply) (fixed : Bool) (c : Config) (q : Schedule) :=
  ∀ arg n, Driver.finish c arg n ∈ q.events →
    Publish.services (!fixed) c n src.job.a.p src.grant.p arg = some q.finish ∧
    Publish.root src.job.xs src.grant.buf q.finish arg = some q.root ∧
    ∃ cell, Ended (!fixed) (tick (!fixed) 0 (Finish.initial c src.before arg n))
      q.finish cell ∧ q.effect = some cell

-- Consume one native block entry at a time. At the header constructor
-- use the captured operands, ignoring the reply field. The last check
-- reads the cell before leaving the finisher and relates it to the
-- registers at that block. It prescribes no particular header.
inductive Local (byte : Bool) (exit : Option Nat) (cell : Option Data) :
    List Nat → Nat → Dispatch.Block → List Event → Prop where
  | jump {pc pcs s j es} : Local byte exit cell pcs j (tick byte j s) es →
    Local byte exit cell (pc :: pcs) pc (some (s, .jump j)) es
  | check {pc pcs s p j es} : p → Local byte exit cell pcs j (tick byte j s) es →
    Local byte exit cell (pc :: pcs) pc (some (s, .assert_ p j)) es
  | yes {pc pcs s p i j es} : p → Local byte exit cell pcs i (tick byte i s) es →
    Local byte exit cell (pc :: pcs) pc (some (s, .choice p i j)) es
  | no {pc pcs s p i j es} : ¬p → Local byte exit cell pcs j (tick byte j s) es →
    Local byte exit cell (pc :: pcs) pc (some (s, .choice p i j)) es
  | call {pc pcs s id args dst j x es} :
    Local byte exit cell pcs j (tick byte j (put s dst
      (if Nat.beq id 44 then newHeader byte args else some x))) es →
    Local byte exit cell (pc :: pcs) pc (some (s, .invoke id args dst j))
      (.call id args x :: es)
  | done {pc s} : exit = some pc → cell = s 1000 →
    Local byte exit cell [pc] pc (some (s, .done (success unit))) []

noncomputable def visits (fixed : Bool) (e : Engine σ) (z : σ)
    (path : List (σ × σ)) :=
  Blocks.blocks (e.depth z + 1) (native fixed 165)
    (path.foldl (fun acc edge => Blocks.log e edge.1 acc) [])

structure Sample where
  start : Nat
  stop : Nat
  replay : List Event
  writes : List Event
  blocks : List Nat
  exit : Option Nat
  initial : Data
  cell : Data

-- Read the root at entry and again on both sides of the pop. Keep
-- the parent destination and require a decode on every edge.
noncomputable def inspect (fixed : Bool) (pos : σ → Nat) (e : Engine σ)
    (a : Layout σ) (z y : σ) (path : List (σ × σ)) (xs : List Data) (dst : Nat) :
    Option Sample :=
  match path.getLast? with
  | none => none
  | some last =>
    match a.cell z, a.cell last.1 with
    | some old, some cell =>
      let id := native fixed 165
      if EditCheck.argumentsAt e a z (Nat.beq id) xs &&
          EditCheck.matchesData (a.reg y dst) (success unit) &&
          Nat.beq (e.depth last.1) (e.depth z + 1) &&
          EditCheck.matchesData (a.cell y) cell &&
          path.all (Payment.ordered pos) && path.all a.valid then
        some ⟨pos z, pos y, path.flatMap a.replay, path.flatMap a.write,
          visits fixed e z path, Blocks.exitPC e id last.1, old, cell⟩
      else none
    | _, _ => none

-- Only the operands carried by the reply. A builder must take its
-- target from the reservation. The source of a pending leaf comes
-- from the original job. Neither is a caller-selected operand.
inductive Reply where
  | empty
  | keep (page : Page) (count : Nat)
  | promote (child : Child) (count : Nat)
  | branch (parts : Parts) (count : Nat)
  | leaf (image : Bytes) (ids : List Nat) (single : Bool)

def Reply.edit (src : Supply) : Reply → EditCheck.RootEdit
  | .empty => .empty
  | .keep p n => .keep p n
  | .promote child n => .promote child n
  | .branch parts n => .branch parts src.grant.p n
  | .leaf image ids single =>
    .leaf src.job.a.p image ids single src.grant.p

-- Decode the three actual inputs. Sample.Valid checks the complete
-- round trip, including the leaf count, checksum, helper and
-- representation of every selector.
def decode : List Data → Option Reply
  | [_, .tagged 1 [], .word 0] => some .empty
  | [_, .tagged 0 [p], .word n] =>
    (Publish.number p).map fun q => .keep q n
  | [_, .tagged 4 [p, .word sum], .word n] =>
    (Publish.number p).map fun q => .promote (q, BitVec.ofNat 128 sum) n
  | [_, .tagged 3 [ns, ks], .word n] =>
    (Publish.group (.tagged 3 [ns, ks])).map fun parts => .branch parts n
  | [_, .tagged 2 [.bytes image, .tagged 0 [.word i]], .word _] =>
    some (.leaf image [i] true)
  | [_, .tagged 2 [.bytes image, .tagged 1 [v]], .word _] =>
    (Publish.positions (.tagged 1 [v])).map fun ids => .leaf image ids false
  | _ => none

def derive (src : Supply) (c : Config) (xs : List Data) : Option EditCheck.Stamp :=
  (decode xs).bind fun reply => EditCheck.stamp c (reply.edit src)

-- Compare the public writer's two event projections with the same
-- inputs and memory. The shorter one describes the stores. The full
-- one includes service calls and cleanup after storing the header.
def Sample.Valid (src : Supply) (fixed : Bool) (c : Config)
    (db : Direct.Backend τ) (h : Payment.History τ) (xs : List Data) (r : Sample) :=
  ∃ st, derive src c xs = some st ∧
    xs = [helper c, st.reply, .word st.count] ∧
    r.writes = st.writes ∧
    Publish.services (!fixed) c st.count src.job.a.p src.grant.p st.reply =
      some r.replay ∧
    (∃ ops, Publish.root src.job.xs src.grant.buf r.replay st.reply = some ops ∧
      Physical.Matches db c h r.start r.stop ops) ∧
    r.initial = src.before ∧
    Local (!fixed) r.exit (some r.cell) r.blocks 0
      (tick (!fixed) 0 (Finish.initial c r.initial st.reply st.count)) r.replay

def Seen (src : Supply) (fixed : Bool) (c : Config)
    (db : Direct.Backend τ) (h : Payment.History τ) (pos : σ → Nat)
    (e : Engine σ) (a : Layout σ) (z y : σ) (path : List (σ × σ))
    (xs : List Data) (dst : Nat) :=
  ∃ r, inspect fixed pos e a z y path xs dst = some r ∧ r.Valid src fixed c db h xs

end Update.Descent.Finisher
