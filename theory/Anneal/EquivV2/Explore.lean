-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Panic
public import Anneal.EquivV2.Alone
public import Anneal.EquivV2.Core
public import Anneal.EquivV2.Ops
public import Anneal.EquivV2.Leave
public import Anneal.EquivV2.Prepare
public import Anneal.EquivV2.Solo
public import Anneal.EquivV2.Together

public section

/-!
# Running two bodies side by side (`Anneal.EquivV2.Explore`)

`explore` follows all pairs of paths through two bodies from two blocks on. It
runs one side alone while memory stays unchanged, and both together when they
change memory in the same way. The original goes first, because what it checks
also holds for the replacement. `explore` returns the block pairs and the calls
at which the paths end, or nothing if the bodies do not match.

A call of a small body without branches is entered on each side alone. Another
call is made together if both sides make the same one. This keeps the number of
paths small, but it forgets what was read from memory, because the callee may
write to it. If the sides make different calls, or if `alone` holds, then small
bodies with branches are entered too.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- What is known when one body is before the block `left` and the other one is
before the block `right`. -/
structure Sync where
  left : BasicBlockId
  right : BasicBlockId
  es : List Entry
  σ₁ : List Loc
  σ₂ : List Loc

/-- Where a pair of paths ends: before two blocks, or with a call of two
bodies. -/
inductive Arrival where
  | sync (s : Sync)
  | callee (left right : DefId)

/-- Two bodies, how their programs panic and which bodies these have, the blocks
at which the paths of the two bodies wait for each other, those that are heads
of loops, and whether each side enters all small bodies alone. -/
structure Both where
  ps₁ : PanicStrategy
  ps₂ : PanicStrategy
  code₁ : List Body
  code₂ : List Body
  a : Body
  b : Body
  stops₁ : List BasicBlockId
  stops₂ : List BasicBlockId
  heads₁ : List BasicBlockId
  heads₂ : List BasicBlockId
  alone : Bool

/-- The arrivals of all cases. -/
@[expose] def allCases {α β : Type} (f : α → Option (List β)) :
    List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, allCases f xs with
    | some ys, some zs => some (ys ++ zs)
    | _, _ => none

/-- A step of both sides together. `go` explores the rest. -/
@[expose] noncomputable def joint (B : Both)
    (go : List Entry → Side → Side → Option (List Arrival)) (es : List Entry)
    (calls₁ : List Alone) (bb₁ : BasicBlock) (r₁ : List StatementKind)
    (σ₁ : List Loc) (calls₂ : List Alone) (bb₂ : BasicBlock)
    (r₂ : List StatementKind) (σ₂ : List Loc) : Option (List Arrival) :=
  match r₁, r₂ with
  | s₁ :: r₁, s₂ :: r₂ =>
    match together (prepStmt (running B.a calls₁).locals es σ₁ s₁)
        (fun es => prepStmt (running B.b calls₂).locals es σ₂ s₂) with
    | some (es', σ₁', σ₂') =>
      go es' ⟨calls₁, .run bb₁ r₁ σ₁'⟩ ⟨calls₂, .run bb₂ r₂ σ₂'⟩
    | none => none
  | [], [] =>
    match bb₁.terminator, bb₂.terminator with
    | .coreCall op₁ ops₁ dst₁ (some t₁) uw,
        .coreCall op₂ ops₂ dst₂ (some t₂) _ =>
      match AutoV2.unwindOk B.ps₁ uw,
          together (prepCore (running B.a calls₁).locals es σ₁ op₁ ops₁ dst₁)
            (fun es =>
              prepCore (running B.b calls₂).locals es σ₂ op₂ ops₂ dst₂) with
      | true, some (es', σ₁', σ₂') =>
        go es' ⟨calls₁, .enter t₁ σ₁'⟩ ⟨calls₂, .enter t₂ σ₂'⟩
      | _, _ => none
    | .call f₁ ops₁ dst₁ (some t₁) uw, .call f₂ ops₂ dst₂ (some t₂) _ =>
      match calls₁, calls₂ with
      | [], [] =>
        match AutoV2.unwindOk B.ps₁ uw, prepCall B.a.locals es σ₁ ops₁ dst₁,
            prepCall B.b.locals es σ₂ ops₂ dst₂ with
        | true, some (as₁, d₁, σ₁'), some (as₂, d₂, σ₂') =>
          match listEq operandEq as₁ as₂ && MirTy.beq d₁ d₂ with
          | false => none
          | true =>
            match go (forget es ++ [⟨d₁, false, none, .none, none⟩])
                ⟨[], .enter t₁ (putAt dst₁.localId (.at es.length) σ₁')⟩
                ⟨[], .enter t₂ (putAt dst₂.localId (.at es.length) σ₂')⟩ with
            | some as => some (.callee f₁ f₂ :: as)
            | none => none
        | _, _, _ => none
      | _, _ => none
    | .return_, .return_ =>
      match calls₁, calls₂ with
      | [], [] =>
        match sameReturn es σ₁ σ₂ with
        | true => some []
        | false => none
      | _, _ => none
    | _, _ => none
  | _, _ => none

/-- Whether both sides are about to call a function of the same name with the
same arguments. -/
@[expose] noncomputable def sameCall (B : Both) (es : List Entry)
    (calls₁ : List Alone) (bb₁ : BasicBlock) (σ₁ : List Loc)
    (calls₂ : List Alone) (bb₂ : BasicBlock) (σ₂ : List Loc) : Bool :=
  match calls₁, calls₂, bb₁.terminator, bb₂.terminator with
  | [], [], .call f₁ ops₁ dst₁ _ _, .call f₂ ops₂ dst₂ _ _ =>
    match nth B.code₁ f₁, nth B.code₂ f₂,
        prepCall B.a.locals es σ₁ ops₁ dst₁,
        prepCall B.b.locals es σ₂ ops₂ dst₂ with
    | some cb₁, some cb₂, some (as₁, _, _), some (as₂, _, _) =>
      stringBeq cb₁.identity cb₂.identity && listEq operandEq as₁ as₂
    | _, _, _, _ => false
  | _, _, _, _ => false

/-- Whether both sides go on together: with a statement, or with a terminator
that neither side can pass alone. -/
@[expose] noncomputable def meets (B : Both) (es : List Entry)
    (calls₁ : List Alone) (bb₁ : BasicBlock) (r₁ : List StatementKind)
    (σ₁ : List Loc) (calls₂ : List Alone) (bb₂ : BasicBlock)
    (r₂ : List StatementKind) (σ₂ : List Loc) : Bool :=
  match r₁, r₂ with
  | [], [] => !B.alone && sameCall B es calls₁ bb₁ σ₁ calls₂ bb₂ σ₂
  | _ :: _, _ :: _ => true
  | _, _ => false

/-- Which side goes on if both wait at a block: the first one (`true`) or the
second one (`false`) if only the other one is at the head of a loop. -/
@[expose] def passes (head₁ head₂ : Bool) : Option Bool :=
  match head₁, head₂ with
  | false, true => some true
  | true, false => some false
  | _, _ => none

/-- What follows when both sides wait. `go moved idle` explores the rest. -/
@[expose] noncomputable def pause (B : Both)
    (go : Bool → Bool → List Entry → Side → Side → Option (List Arrival))
    (moved : Bool) (es : List Entry) (s₁ s₂ : Side) : Option (List Arrival) :=
  match s₁.cur, s₂.cur with
  | .enter t₁ σ₁, .enter t₂ σ₂ =>
    match moved with
    | true =>
      match s₁.calls, s₂.calls with
      | [], [] =>
        match passes (isIn t₁ B.heads₁) (isIn t₂ B.heads₂) with
        | none => some [.sync ⟨t₁, t₂, es, σ₁, σ₂⟩]
        | some true =>
          match nth (running B.a s₁.calls).basicBlocks t₁ with
          | some bb₁ =>
            go true false es (s₁.to (.run bb₁ bb₁.statements σ₁)) s₂
          | none => none
        | some false =>
          match nth (running B.b s₂.calls).basicBlocks t₂ with
          | some bb₂ => go true true es s₁ (s₂.to (.run bb₂ bb₂.statements σ₂))
          | none => none
      | _, _ => none
    | false =>
      match nth (running B.a s₁.calls).basicBlocks t₁,
          nth (running B.b s₂.calls).basicBlocks t₂ with
      | some bb₁, some bb₂ =>
        go false false es (s₁.to (.run bb₁ bb₁.statements σ₁))
          (s₂.to (.run bb₂ bb₂.statements σ₂))
      | _, _ => none
  | .enter t₁ σ₁, .run _ _ _ =>
    match nth (running B.a s₁.calls).basicBlocks t₁ with
    | some bb₁ => go moved false es (s₁.to (.run bb₁ bb₁.statements σ₁)) s₂
    | none => none
  | .run _ _ _, .enter t₂ σ₂ =>
    match nth (running B.b s₂.calls).basicBlocks t₂ with
    | some bb₂ => go moved true es s₁ (s₂.to (.run bb₂ bb₂.statements σ₂))
    | none => none
  | .run bb₁ r₁ σ₁, .run bb₂ r₂ σ₂ =>
    match meets B es s₁.calls bb₁ r₁ σ₁ s₂.calls bb₂ r₂ σ₂ with
    | true => joint B (go true false) es s₁.calls bb₁ r₁ σ₁ s₂.calls bb₂ r₂ σ₂
    | false =>
      match cross B.ps₁ B.code₁ true B.a es s₁ with
      | some (es', s₁') => go true false es' s₁' s₂
      | none =>
        match cross B.ps₂ B.code₂ true B.b es s₂ with
        | some (es', s₂') => go moved true es' s₁ s₂'
        | none =>
          joint B (go true false) es s₁.calls bb₁ r₁ σ₁ s₂.calls bb₂ r₂ σ₂

/-- The blocks at which a side waits. A call that it makes alone has none. -/
@[expose] def stopsIn (stops : List BasicBlockId) :
    List Alone → List BasicBlockId
  | [] => stops
  | _ :: _ => []

/-- Follow all pairs of paths from `s₁` and `s₂`. `moved` tells whether the
first side took a step since the last arrival, and `idle` that it waits for the
second one. -/
@[expose] noncomputable def explore (B : Both) : Nat → Bool → Bool →
    List Entry → Side → Side → Option (List Arrival)
  | 0, _, _, _, _, _ => none
  | fuel + 1, moved, false, es, s₁, s₂ =>
    match solo (running B.a s₁.calls) (stopsIn B.stops₁ s₁.calls) es s₁.cur with
    | .starts bb σ =>
      explore B fuel moved false es (s₁.to (.run bb bb.statements σ)) s₂
    | .next es' c => explore B fuel true false es' (s₁.to c) s₂
    | .split cs σ =>
      allCases (fun c =>
        explore B fuel true false c.1 (s₁.to (.enter c.2 σ)) s₂) cs
    | .check es' n b uw t σ =>
      match AutoV2.unwindOk B.ps₁ uw with
      | true => explore B fuel true false (setFact n (.bool b) es')
          (s₁.to (.enter t σ)) s₂
      | false => none
    | .reads _ op as d k uw t σ =>
      match AutoV2.unwindOk B.ps₁ uw with
      | true =>
        explore B fuel true false
          (es ++ [⟨d, false, none, .none, some (op, as)⟩])
          (s₁.to (.enter t (putAt k (.at es.length) σ))) s₂
      | false => none
    | .panics uw =>
      match AutoV2.unwindOk B.ps₁ uw with
      | true => some []
      | false => none
    | .fails => some []
    | .waits =>
      match cross B.ps₁ B.code₁ false B.a es s₁ with
      | some (es', s₁') => explore B fuel true false es' s₁' s₂
      | none => explore B fuel moved true es s₁ s₂
  | fuel + 1, moved, true, es, s₁, s₂ =>
    match solo (running B.b s₂.calls) (stopsIn B.stops₂ s₂.calls) es s₂.cur with
    | .starts bb σ =>
      explore B fuel moved true es s₁ (s₂.to (.run bb bb.statements σ))
    | .next es' c => explore B fuel moved true es' s₁ (s₂.to c)
    | .split cs σ =>
      allCases (fun c =>
        explore B fuel moved true c.1 s₁ (s₂.to (.enter c.2 σ))) cs
    | .check es' n b _ t σ =>
      match isBool es' n b with
      | true => explore B fuel moved true es' s₁ (s₂.to (.enter t σ))
      | false => pause B (explore B fuel) moved es (s₁.known es) (s₂.known es)
    | .reads calm op as d k _ t σ =>
      match calm with
      | true =>
        explore B fuel moved true
          (es ++ [⟨d, false, none, .none, some (op, as)⟩])
          s₁ (s₂.to (.enter t (putAt k (.at es.length) σ)))
      | false => pause B (explore B fuel) moved es (s₁.known es) (s₂.known es)
    | .fails => some []
    | .panics _ => none
    | .waits =>
      match cross B.ps₂ B.code₂ false B.b es s₂ with
      | some (es', s₂') => explore B fuel moved true es' s₁ s₂'
      | none => pause B (explore B fuel) moved es (s₁.known es) (s₂.known es)

end Anneal.EquivV2
