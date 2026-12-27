-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryNamesSpec
import WordProgram
import ByteProgram

namespace Direct.Calls
open Trusted.MirAst

-- Project the two *captured* bodies to the fragment interpreted by
-- EntryStepSpec. Check every block, including failure and drop paths.
-- Unsupported statements, projections or call targets prevent
-- construction of an instance with nonempty code.
def convert {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, convert f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

def selector : ProjectionElem → Option Selector
  | .deref => some .deref
  | .field i _ => some (.field i)
  | .downcast i => some (.variant i)
  | _ => none

def address (p : Place) : Option Address := do
  some ⟨p.localId, ← convert selector p.projection⟩

def operand : Operand → Option Arg
  | .copy p => do some (.copy (← address p))
  | .move p => do some (.move (← address p))
  | .constant ⟨_, .scalar n⟩ => some (.bits n.toNat)
  | .constant ⟨.unit, .zeroSized⟩ => some .unit
  | _ => none

def value : Rvalue → Option Expression
  | .use x => do some (.use (← operand x) false)
  | .useRetag x => do some (.use (← operand x) true)
  | .ref .shared p => do some (.borrow (← address p) false)
  | .ref .mut p => do some (.borrow (← address p) true)
  | .discriminant p => do some (.variant (← address p))
  | .aggregateTuple xs | .aggregateStruct _ xs =>
    do some (.fields none (← convert operand xs))
  | .aggregateAdtEnum _ i xs =>
    do some (.fields (some i) (← convert operand xs))
  | .binaryOp .addWithOverflow x y =>
    do some (.add (← operand x) (← operand y))
  | .binaryOp .subWithOverflow x y =>
    do some (.sub (← operand x) (← operand y))
  | _ => none

def statement : StatementKind → Option Statement
  | .assign p x => do some (.bind (← address p) (← value x))
  | .storageLive i => some (.live i)
  | .storageDead i => some (.dead i)
  | .nop => some .nop
  | .placeMention p => do some (.mention (← address p))
  | _ => none

def library : CoreCallOp → Option Target
  | .tryBranchResult _ _ => some .branch
  | .fromResidualResult _ _ => some .residual
  | .optionIsNone _ => some .isNone
  | .optionIsSome _ => some .isSome
  | .arcServiceRef => some .tracking
  | .sliceLen => some .len
  | _ => none

def transfer (bytes : Bool) : TerminatorKind → Option End
  | .goto next => some (.jump next)
  | .return_ => some .return_
  | .unreachable => some .dead
  | .drop p next .unreachable => do some (.drop (← address p) next)
  | .switchInt x targets => do
    let arms := targets.branches.map fun a => (a.1.toNat, a.2)
    some (.switch (← operand x) arms targets.otherwise)
  | .assert x ok (.overflow .add) next .unreachable
  | .assert x ok (.overflow .sub) next .unreachable =>
    do some (.check (← operand x) ok next)
  | .coreCall op xs ⟨dst, []⟩ (some next) .unreachable => do
    some (.call (← library op) (← convert operand xs) dst next)
  | .call id xs ⟨dst, []⟩ (some next) .unreachable => do
    let f ← lookup id (links bytes)
    match f with
    | .release =>
      let [.move p] := xs | none
      some (.drop (← address p) next)
    | _ => some (.call f (← convert operand xs) dst next)
  | _ => none

def block (bytes : Bool) (b : BasicBlock) : Option Block := do
  if b.cleanup then none else
    some ⟨← convert statement b.statements, ← transfer bytes b.terminator⟩

def fromBody (bytes : Bool) (b : Body) : Instance :=
  { identity := b.identity
    count := b.argumentCount
    locals := b.locals.length
    code := (convert (block bytes) b.basicBlocks).getD [] }

def insertWord := fromBody false WordProgram.body_184
def deleteWord := fromBody false WordProgram.body_192
def insertBytes := fromBody true ByteProgram.body_184
def deleteBytes := fromBody true ByteProgram.body_192

def insertCode := insertWord.code
def deleteCode := deleteWord.code

-- Use exactly the bodies at the ids named by the two proofs. Check
-- the assumptions on the entire closure, including the recursive
-- components of insert_helper and delete_helper.
def ProgramLink (bytes : Bool) (p : Program) (insert delete : Body) :=
  p.pointerWidthBits = 64 ∧ p.mirProfileVersion = 2 ∧
  p.overflowChecks = true ∧ p.panicStrategy = .abort ∧
  p.bodies[184]? = some insert ∧ p.bodies[192]? = some delete ∧
  insert.isExternal = false ∧ delete.isExternal = false ∧
  Aligned p (links bytes) ∧ External p

end Direct.Calls
