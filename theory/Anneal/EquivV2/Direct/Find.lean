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
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.EquivV2.Direct.Gen

public section

/-!
# Which locals a reference is taken to (`Anneal.EquivV2.Direct.Find`)

`partsOf` finds the classes of the locals, for every body that a function calls.
Nothing depends on how it does this, because `okProg` checks the result.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- The class of a local that has another class than `same`. -/
@[expose] def lookCls (k : LocalId) : List (LocalId × Cls) → Cls
  | [] => .same
  | (j, c) :: xs => match Nat.beq j k with | true => c | false => lookCls k xs

/-- What follows for local `y` if it gets the reference in local `x`. -/
@[expose] def learnCopy (xs : List (LocalId × Cls)) (y x : LocalId) :
    List (LocalId × Cls) :=
  match lookCls x xs with
  | .ref k => (y, .ref k) :: xs
  | .con u => (y, .con u) :: xs
  | .same | .own | .val => xs

/-- What follows for local `y` if it gets the constant `c`. -/
@[expose] noncomputable def learnLit (xs : List (LocalId × Cls)) (y : LocalId)
    (c : ConstOperand) : List (LocalId × Cls) :=
  match pointee c.ty with
  | none => xs
  | some u =>
    match isCellTy u && okLit u c with
    | true => (y, .con u) :: xs
    | false => xs

/-- What a statement says about the classes of the locals. -/
@[expose] noncomputable def learn (tys : List MirTy)
    (xs : List (LocalId × Cls)) (stmt : StatementKind) :
    List (LocalId × Cls) :=
  match stmt with
  | .assign dst rv =>
    match dst.projection with
    | _ :: _ => xs
    | [] =>
      match rv with
      | .ref _ pl =>
        match pl.projection with
        | [] =>
          match nth tys pl.localId with
          | some t =>
            match isCellTy t with
            | true =>
              (dst.localId, .ref pl.localId) :: (pl.localId, .own) :: xs
            | false => xs
          | none => xs
        | p :: [] =>
          match p with
          | .deref => learnCopy xs dst.localId pl.localId
          | _ => xs
        | _ :: _ :: _ => xs
      | .use op | .useRetag op | .cast _ op _ =>
        match op with
        | .copy pl | .move pl =>
          match pl.projection with
          | [] => learnCopy xs dst.localId pl.localId
          | _ :: _ => xs
        | .constant c => learnLit xs dst.localId c
      | _ => xs
  | _ => xs

/-- What a terminator says about the classes of the locals. -/
@[expose] noncomputable def learnEnd (xs : List (LocalId × Cls))
    (term : TerminatorKind) : List (LocalId × Cls) :=
  match term with
  | .coreCall op ops dst _ _ =>
    match op with
    | .sliceGetUncheckedIndex =>
      match ops with
      | [] => xs
      | a :: _ =>
        match wholeOp a with
        | none => xs
        | some k =>
          match lookCls k xs with
          | .con u =>
            match asIntArray u with
            | some (w, s, _) => (dst.localId, .con (.int w s)) :: xs
            | none => xs
          | .same | .own | .ref _ | .val => xs
    | _ => xs
  | _ => xs

/-- The parameters that are values in the other body, from number `k` on. -/
@[expose] def lentParams : Nat → List Bool → List (LocalId × Cls)
  | _, [] => []
  | k, true :: bs => (k, .val) :: lentParams (k + 1) bs
  | k, false :: bs => lentParams (k + 1) bs

@[expose] def listCls (xs : List (LocalId × Cls)) : Nat → List MirTy → List Cls
  | _, [] => []
  | k, _ :: ts => lookCls k xs :: listCls xs (k + 1) ts

/-- The classes of the locals of a body whose arguments are values where `lent`
says so. -/
@[expose] noncomputable def findCls (b : Body) (lent : List Bool) : List Cls :=
  listCls (b.basicBlocks.foldl (fun xs bb =>
    match bb.cleanup with
    | true => xs
    | false => learnEnd (bb.statements.foldl (learn b.locals) xs)
      bb.terminator) (lentParams 1 lent)) 0 b.locals

/-- Add a part for the body that a block calls. -/
@[expose] noncomputable def addCall (p : Program) (cs : List Cls)
    (T : List Part) (bb : BasicBlock) : List Part :=
  match bb.cleanup with
  | true => T
  | false =>
    match bb.terminator with
    | .call f ops _ _ _ =>
      match findPart cs f ops T 0, nth p.bodies f with
      | none, some b =>
        T ++ [⟨f, findCls b (ops.map (fun op => (lentOf cs op).isSome))⟩]
      | some _, _ | none, none => T
    | _ => T

/-- Add the parts that part `i` and the later ones call. -/
@[expose] noncomputable def addCalls (p : Program) :
    Nat → Nat → List Part → List Part
  | 0, _, T => T
  | fuel + 1, i, T =>
    match nth T i with
    | none => T
    | some q =>
      match nth p.bodies q.id with
      | none => T
      | some b =>
        addCalls p fuel (i + 1) (b.basicBlocks.foldl (addCall p q.cs) T)

/-- The parts of the program that starts with body `i`. -/
@[expose] noncomputable def partsOf (p : Program) (i : DefId) : List Part :=
  match nth p.bodies i with
  | some b => addCalls p 100 0 [⟨i, findCls b []⟩]
  | none => []

end Anneal.EquivV2.Direct
